#!/usr/bin/env bash
# The E8.5 gate: ya-lisp and the MM0 layer's unit tests, the tactic unit file, the propositional
# slice of peano.mm1 on the C store and on the reference with identical proofs, each proof replay
# checked and compared with peano.mmu, 14 broken proofs rejected with the expected kind and path,
# 2 runs that diff clean, and --only; forged and refined proofs the checker must reject
# (core-reject.scm). E8.4's store workload stays in ya-elab/store/check.sh
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash ya-elab/core/check.sh
fi

[[ -e third-party/mm0/examples/peano.mm0 && -e tools/bin/mm0-c ]] || bash tools/link.sh
bash tools/pins.sh
lisp=$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab
# mm0-rs on 1 CPU: on more it can hang in a race (DECISIONS.md), and a hang fails after 20 min
rs=(timeout 1200 taskset -c 0 "$(readlink -e tools/bin/mm0-rs)")
c=$(readlink -e tools/bin/mm0-c)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

fail() {
	printf '%s\n' "$@" >&2
	exit 1
}

# run NAME ARG ...: the slice's check, output in NAME.out, seconds in NAME.time
run() {
	local name=$1 start=$SECONDS code=0
	shift
	"$lisp" ya-elab/peano-prop.scm check "$@" >"$scratch/$name.out" 2>&1 || code=$?
	echo $((SECONDS - start)) >"$scratch/$name.time"
	return $code
}

"$lisp" ya-elab/unit.scm

# tactics: 7 theorems, and the 2 errors the file asks for
code=0
"$lisp" ya-elab/core-unit.scm check >"$scratch/unit.out" 2>&1 || code=$?
grep -c 'error\[' "$scratch/unit.out" | grep -qx 2 &&
	grep -q '^ya-elab/core-unit.scm:[0-9]*: error\[tactic\] in inline_bad at 1: ' "$scratch/unit.out" &&
	grep -q '^ya-elab/core-unit.scm:[0-9]*: error\[replay\] in forged: ' "$scratch/unit.out" &&
	grep -q ': 7 theorems elaborated and replay-checked, 2 errors;' "$scratch/unit.out" &&
	[[ $code == 1 ]] || fail "core-unit: exit $code" "$(<"$scratch/unit.out")"
echo "core-unit: 7 theorems, the 2 expected errors"

# rejections: each bad declaration fails with its kind (core/reject.expect), the ok_* ones pass
code=0
# --emit and --out write nothing when a declaration failed, and remove an older file (E8.6 review 7)
echo stale >"$scratch/reject.proofs"
echo stale >"$scratch/reject.mmu"
"$lisp" ya-elab/core-reject.scm check --emit "$scratch/reject.proofs" --out "$scratch/reject.mmu" >"$scratch/reject.out" 2>&1 || code=$?
[[ ! -e $scratch/reject.proofs && ! -e $scratch/reject.mmu ]] && grep -q "^emit: $scratch/reject.proofs not written, [0-9]* errors$" "$scratch/reject.out" &&
	grep -q "^out: $scratch/reject.mmu not written, [0-9]* errors$" "$scratch/reject.out" ||
	fail "core-reject: --emit or --out left a file with failed declarations" "$(<"$scratch/reject.out")"
echo stale >"$scratch/reject.mmb"
! "$lisp" ya-elab/core-reject.scm check --out "$scratch/reject.mmb" >"$scratch/mmb.out" 2>&1 && [[ ! -e $scratch/reject.mmb ]] ||
	fail "core-reject: --out left a .mmb with failed declarations" "$(<"$scratch/mmb.out")"
# a negative control whose good MMU cannot be read writes no output and leaves no older one
echo stale >"$scratch/control.mmu"
"$lisp" ya-elab/core-reject.scm check --negative-control "$scratch/missing.mmu" --out "$scratch/control.mmu" >"$scratch/control.out" 2>&1 || true
[[ ! -e $scratch/control.mmu ]] && grep -q "^out: $scratch/control.mmu not written: $scratch/missing.mmu: cannot read it$" "$scratch/control.out" ||
	fail "core-reject: an unreadable negative control left an output" "$(<"$scratch/control.out")"
# options that are for 1 format only
refused() {
	local message=$1 code=0
	shift
	"$lisp" ya-elab/core-reject.scm check "$@" >"$scratch/refused.out" 2>&1 || code=$?
	[[ $code == 2 && $(<"$scratch/refused.out") == "$message" ]] || fail "$*: exit $code" "$(<"$scratch/refused.out")"
}
refused '--negative-control writes MMU only, not --out FILE.mmb' --negative-control "$scratch/c.mmu" --out "$scratch/control.mmb"
refused '--strip is for --out FILE.mmb' --strip --out "$scratch/control.mmu"
refused '--strip is for --out FILE.mmb' --strip
sed -n 's/^ya-elab\/core-reject.scm:[0-9]*: error\[\([a-z-]*\)\] in \([A-Za-z0-9_]*\).*/\1 \2/p' "$scratch/reject.out" >"$scratch/reject.got"
[[ $code == 1 ]] && diff ya-elab/core/reject.expect "$scratch/reject.got" >&2 &&
	[[ $(grep -c . "$scratch/reject.got") == $(grep -c ': error\[' "$scratch/reject.out") ]] ||
	fail "core-reject: exit $code" "$(<"$scratch/reject.out")"
# an error's line is its declaration form's, not that of a define naming the declaration
line=$(grep -n '^(theorem P dv_refine ' ya-elab/core-reject.scm | cut -d: -f1)
grep -q "^ya-elab/core-reject.scm:$line: error\[dv\] in dv_refine " "$scratch/reject.out" || fail "core-reject: dv_refine not at line $line" "$(<"$scratch/reject.out")"
# the prefix of the .mm0 a file proves ends at its first failed theorem (E8.6 review 8)
grep -q '; proves the first 12 of 14 declarations of core/reject.mm0;' "$scratch/reject.out" ||
	fail "core-reject: the proved prefix counts a failed theorem" "$(tail -1 "$scratch/reject.out")"
# only defs and theorems can be local: a proof file cannot add a declaration around the forms
ln -s "$PWD/ya-elab/core" "$PWD/ya-elab/mm0" "$PWD/ya-elab/out" "$scratch"
printf '%s\n' '(import (core file) (core main))' '(define P (proof-file "x.mm0"))' \
	"(define P (add-decl P 'axiom 'falso 'local \"axiom falso (a: wff): \$ a \$;\" #f))" '(define main (proof-main P))' >"$scratch/local.scm"
code=0
"$lisp" "$scratch/local.scm" check >"$scratch/local.out" 2>&1 || code=$?
[[ $code == 1 ]] && grep -q "What is 'add-decl'" "$scratch/local.out" || fail "add-decl: exit $code" "$(<"$scratch/local.out")"
echo "core-reject: $(grep -c . ya-elab/core/reject.expect) declarations rejected with the expected kinds; $(sed -n 's/.*: \([0-9]*\) theorems elaborated.*/\1/p' "$scratch/reject.out") accepted"

summary='ya-elab/peano-prop.scm: 320 theorems elaborated and replay-checked, 0 errors; proves the first 16 of 200 declarations of ../third-party/mm0/examples/peano.mm0; 7319 unification steps'
run c --store c --emit "$scratch/c.proofs" --out "$scratch/c.mmu" --mmu third-party/mm0/examples/peano.mmu || fail "slice on the C store:" "$(<"$scratch/c.out")"
grep -qxF "$summary" "$scratch/c.out" || fail "slice on the C store:" "$(<"$scratch/c.out")"
# the verdict: mm0-c accepts the MMU against peano.mm0 up to sort nat (mm0-rs converts it to MMB)
sed '/^sort nat;/,$d' third-party/mm0/examples/peano.mm0 >"$scratch/cut.mm0"
"${rs[@]}" compile -q "$scratch/c.mmu" "$scratch/c.mmb" >"$scratch/mmb.out" 2>&1 && "$c" "$scratch/c.mmb" <"$scratch/cut.mm0" >>"$scratch/mmb.out" 2>&1 ||
	fail "slice: mm0-c does not accept the output" "$(<"$scratch/mmb.out")"
echo "slice: accepted by mm0-c against peano.mm0 up to sort nat"
# 314 of the 320 are in peano.mmu with the same proofs; it predates ifpeq2a and ifptreq as they are
grep -qx 'mmu: 320 theorems: 314 equal to third-party/mm0/examples/peano.mmu with conversions dropped and sharing expanded, 314 of them with the same conversions, 2 differ, 4 not there' "$scratch/c.out" ||
	fail "mmu comparison:" "$(<"$scratch/c.out")"
run ref --store ref --emit "$scratch/ref.proofs" || fail "slice on the reference:" "$(<"$scratch/ref.out")"
[[ $(<"$scratch/ref.out") == "$summary" ]] || fail "slice on the reference:" "$(<"$scratch/ref.out")"
cmp "$scratch/c.proofs" "$scratch/ref.proofs" || fail "the C store and the reference give different proofs"
echo "slice: 320 theorems on both stores, identical proofs; $(grep -m1 '^mmu: ' "$scratch/c.out")"
echo "slice: C store $(<"$scratch/c.time") s with the peano.mmu comparison, reference $(<"$scratch/ref.time") s"

# broken proofs: kind and path, twice with every field, for the determinism diff
run broken --variants ya-elab/core/broken.sexp --errors sexp || fail "broken proofs:" "$(<"$scratch/broken.out")"
grep -qx 'variants: 14 broken proofs, 0 not rejected as expected' "$scratch/broken.out" || fail "broken proofs:" "$(<"$scratch/broken.out")"
grep '^variant ' "$scratch/broken.out"

# determinism: a second run of each diffs clean
run c2 --store c --emit "$scratch/c2.proofs" || true
run broken2 --variants ya-elab/core/broken.sexp --errors sexp || true
cmp "$scratch/c.proofs" "$scratch/c2.proofs" && cmp "$scratch/broken.out" "$scratch/broken2.out" &&
	[[ $(head -1 "$scratch/c2.out") == "$summary" ]] || fail "2 runs differ"
echo "determinism: 2 runs of the slice and of the broken proofs are identical"

# the fast loop: 1 theorem in its context gives the proof of the whole run
run only --only bitrd --emit "$scratch/only.proofs" || fail "--only:" "$(<"$scratch/only.out")"
grep -q ': 1 theorems elaborated and replay-checked, 0 errors;' "$scratch/only.out" &&
	[[ $(<"$scratch/only.proofs") == "$(grep '^(local theorem bitrd ' "$scratch/c.proofs")" ]] || fail "--only:" "$(<"$scratch/only.out")"
echo "only: bitrd alone in $(<"$scratch/only.time") s, the same proof"
echo OK
