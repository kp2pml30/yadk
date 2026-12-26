#!/usr/bin/env bash
# The E8.6 gate, of ya-elab's MMU whatever YA_MMB says: it is judged by mm0-c, after mm0-rs converts
# it to MMB with exit 0 (mm0-rs checks the proofs while converting, and may write an MMB even when it
# fails).
# - the frozen libraries remade identical to frozen.lock (freeze.sh)
# - the propositional slice of peano.mm1 written as MMU, accepted against peano.mm0 cut before
#   sort nat, and token for token the MMU mm0-rs writes for the same lines
# - that MMU with a broken proof step, a wrong statement and 2 bad unfoldings: rejected by mm0-rs, which
#   checks every proof while converting; the slice against a changed .mm0 statement: rejected by mm0-c
# - peano.mmu read and written back, accepted; twice gives the same file. The ring closure: a
#   printer and parser consistency check (its interface is printed from its own MMU), not a statement match
# - a proof file on a frozen library (frozen-demo.scm), accepted; with a .mm0 that differs from the
#   library, rejected by the reader
# - the MMB written from the proofs in memory is the one made of the MMU (direct-mmb.sh)
# - that slice as a lib (link/bundle.scm), and files that are no libs
# - the gates' shared functions (test-*-gate.sh), with each YA_MMB
# - proofs given as MMU, with :let of their own and malformed, and writes that fail (test-frozen-proof.sh)
# - MMU read from chunks split anywhere and written in chunks, a proof over 16 MiB (mmu-unit.scm)
# - times and memory of reading and writing
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash elab/out/check.sh
fi

[[ -e third-party/mm0/examples/peano.mm0 && -e tools/bin/mm0-c ]] || bash tools/link.sh
bash tools/pins.sh
lisp=$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab
# mm0-rs on 1 CPU: on more it can hang in a race (DECISIONS.md), and a hang fails after 20 min
rs=(timeout 1200 taskset -c 0 "$(readlink -e tools/bin/mm0-rs)")
c=$(readlink -e tools/bin/mm0-c)
time=${TIME:-/run/current-system/sw/bin/time}
export RUST_MIN_STACK=67108864
peano=third-party/mm0/examples
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT

fail() {
	printf '%s\n' "$@" >&2
	exit 1
}

bash elab/out/test-stripped-gate.sh
bash elab/out/test-negative-gate.sh
LISP=$lisp MM0_RS=${rs[-1]} MM0_C=$c bash elab/out/test-mode-gate.sh
LISP=$lisp MM0_RS=${rs[-1]} MM0_C=$c bash elab/out/test-frozen-proof.sh
YA_LISP="$lisp" MM0_RS="${rs[-1]}" timeout 1200 taskset -c 0 python3 -B elab/out/mmb-proof-tests/check.py
YA_LISP="$lisp" python3 -B elab/out/mmu-chunk-tests/check.py
LISP="$lisp" bash elab/out/mmb-format-tests/run.sh

# direct MMU MM0 PROOF-FILE
direct() { LISP=$lisp MM0_RS=${rs[-1]} MM0_C=$c bash elab/out/direct-mmb.sh "$@" || fail "$3: the direct MMB"; }

# timed LABEL COMMAND ...: seconds and peak memory of COMMAND appended to $s/times
timed() {
	local label=$1
	shift
	"$time" -a -o "$s/times" -f "$label: %e s, %M KiB" "$@"
}

# judge MMU MM0: 0 when mm0-c accepts the MMB mm0-rs makes of MMU, 1 when mm0-c rejects it, 2 when
# mm0-rs cannot convert it
judge() {
	local base=${1%.mmu}
	rm -f -- "$base.mmb"
	timed "mm0-rs $(basename "$1")" "${rs[@]}" compile -q "$1" "$base.mmb" >"$base.rs.log" 2>&1 || return 2
	timed "mm0-c $(basename "$1")" "$c" "$base.mmb" <"$2" >"$base.c.log" 2>&1 || return 1
}

# mutate NAME FROM TO IN OUT: the first FROM in the text of declaration NAME becomes TO
mutate() {
	awk -v name="$1" -v from="$2" -v to="$3" '
		/^\((local )?(sort|term|def|axiom|theorem) / { split($0, w, " "); cur = (w[1] == "(local" ? w[3] : w[2]) }
		!done && cur == name && (i = index($0, from)) { $0 = substr($0, 1, i - 1) to substr($0, i + length(from)); done = 1 }
		{ print }
		END { exit !done }' "$4" >"$5" || fail "mutate: no $2 in $1"
}

size() { stat -c %s "$1"; }

# MMU in chunks: every split of the input, the writer's chunk edges, a proof over 16 MiB
"$lisp" elab/mmu-unit.scm "$s"

# mm0-c and mm0-rs are pinned: a lock naming another mm0-c build fails
sed 's|^mm0-c [0-9a-z]\{32\}|mm0-c 00000000000000000000000000000000|' tools/pins.lock >"$s/pins.lock"
! cmp -s tools/pins.lock "$s/pins.lock" || fail "pins: mm0-c not found in tools/pins.lock"
! bash tools/pins.sh --lock "$s/pins.lock" 2>"$s/pins.log" || fail "pins: a lock with another mm0-c passes"
grep -q '^-mm0-c 0\{32\}-' "$s/pins.log" && grep -qF "pins: the flake builds other tools than $s/pins.lock pins" "$s/pins.log" ||
	fail "pins: a lock with another mm0-c fails for another reason" "$(<"$s/pins.log")"
# a gate running at once never sees a link replaced: right links stay the same inode (a stale one
# is not made here, that would race those gates)
links() { stat -c '%i %N' tools/bin/mm0-c tools/bin/mm0-rs; }
before=$(links)
bash tools/pins.sh
[[ $(links) == "$before" ]] || fail "pins: right links were replaced"
echo "pins: mm0-c and mm0-rs as tools/pins.lock pins them; a lock with another mm0-c fails; right links are left alone"

bash elab/out/freeze.sh

# The slice, and mm0-rs's MMU of the same lines of peano.mm1
sed '/^sort nat;/,$d' $peano/peano.mm0 >"$s/cut.mm0"
# without the doc comment of sort nat, which mm0-rs wants followed by a declaration
awk '/^sort nat;/ { exit } /^--\|/ { doc = doc $0 "\n"; next } { printf "%s", doc; doc = ""; print }' $peano/peano.mm1 >"$s/slice-rs.mm1"
timed "slice, elaborated" "$lisp" elab/peano-prop.scm check >"$s/slice0.out" 2>&1 || fail "slice:" "$(<"$s/slice0.out")"
timed "slice, elaborated and written" "$lisp" elab/peano-prop.scm check --out "$s/slice.mmu" >"$s/slice.out" 2>&1 ||
	fail "slice:" "$(<"$s/slice.out")"
judge "$s/slice.mmu" "$s/cut.mm0" || fail "slice: mm0-c does not accept the output ($?)" "$(cat "$s"/slice.*.log)"
"${rs[@]}" compile -q "$s/slice-rs.mm1" "$s/slice-rs.mmu" >/dev/null
tr -s ' \n' ' ' <"$s/slice.mmu" >"$s/slice.tokens"
tr -s ' \n' ' ' <"$s/slice-rs.mmu" >"$s/slice-rs.tokens"
cmp -s "$s/slice.tokens" "$s/slice-rs.tokens" || fail "slice: the MMU differs from mm0-rs's beyond whitespace"
echo "slice: $(grep -o '[0-9]* declarations, [0-9]* bytes, [0-9]* shared subproofs' "$s/slice.out"), accepted by mm0-c against peano.mm0 up to sort nat"
echo "slice: the same tokens as mm0-rs's MMU of those lines, $(size "$s/slice-rs.mmu") bytes, $(grep -c ':let' "$s/slice-rs.mmu") :let"
direct "$s/slice.mmu" "$s/cut.mm0" elab/peano-prop.scm
bash link/tests/bundle.sh "$lisp" "$c" "$s/slice.mmb" "$s/cut.mm0" frontend/lisp/lower/runtime.yair

# Negative controls. mm0-rs checks every proof while it converts MMU to MMB, so a broken proof never
# reaches mm0-c; a statement that differs from the .mm0 does, and mm0-c rejects it
mutate a1i '(ax_1 (b a))' '(ax_1 (a b))' "$s/slice.mmu" "$s/step.mmu"
mutate a1i '  (im a b)' '  (im b a)' "$s/slice.mmu" "$s/statement.mmu"
mutate orl '(:unfold or (a b) () (im (not a) b))' '(:unfold or (a b) () (im (not b) a))' "$s/slice.mmu" "$s/unfold-body.mmu"
mutate orl '(:unfold or (a b) () (im (not a) b))' '(:unfold an (a b) () (im (not a) b))' "$s/slice.mmu" "$s/unfold-def.mmu"
for bad in step statement unfold-body unfold-def; do
	code=0
	judge "$s/$bad.mmu" "$s/cut.mm0" || code=$?
	[[ $code == 2 ]] && grep -q 'failed to prove what it should\|Conv proved the wrong thing\|proved one thing but the signature claims' "$s/$bad.rs.log" ||
		fail "negative $bad: expected mm0-rs to reject the proof, got $code" "$(cat "$s/$bad".*.log 2>/dev/null)"
	echo "negative $bad: rejected by mm0-rs's proof check: $(grep -m1 -o 'while adding .*' "$s/$bad.rs.log" | sed 's/\x1b\[[0-9;]*m//g')"
done
sed 's/^theorem ifppos (p a b: wff): \$ p -> (ifp p a b <-> a) \$;/theorem ifppos (p a b: wff): $ p -> (ifp p a b <-> b) $;/' "$s/cut.mm0" >"$s/cut-bad.mm0"
cmp -s "$s/cut.mm0" "$s/cut-bad.mm0" && fail "negative mm0: ifppos was not changed"
code=0
judge "$s/slice.mmu" "$s/cut-bad.mm0" || code=$?
[[ $code == 1 ]] || fail "negative mm0: expected mm0-c to reject the output against a .mm0 with ifppos changed, got $code"
echo "negative mm0: the slice against peano.mm0 with ifppos changed: rejected by mm0-c"

# peano.mmu read and written back, twice
timed "peano.mmu, read" "$lisp" elab/mmu-tool.scm $peano/peano.mmu --check $peano/peano.mm0 >"$s/peano.out" || fail "peano.mmu:" "$(<"$s/peano.out")"
timed "peano.mmu, read and written" "$lisp" elab/mmu-tool.scm $peano/peano.mmu --check $peano/peano.mm0 --out "$s/peano.mmu" >/dev/null
judge "$s/peano.mmu" $peano/peano.mm0 || fail "peano.mmu: mm0-c does not accept the output ($?)" "$(cat "$s"/peano.*.log)"
"$lisp" elab/mmu-tool.scm "$s/peano.mmu" --out "$s/peano2.mmu" >/dev/null
cmp -s "$s/peano.mmu" "$s/peano2.mmu" || fail "peano.mmu: written back twice, the files differ"
echo "$(head -1 "$s/peano.out")"
echo "peano.mmu: written back as $(size "$s/peano.mmu") bytes, accepted by mm0-c against peano.mm0; again, the same file"

# The closure of logic/nat/peano/transport/ring, its interface printed from the MMU itself. This checks the printer and the
# reader against each other and the round trip, not the statements
ring=elab/out/frozen/r111-ring.mmu
"$lisp" elab/mmu-tool.scm $ring --mm0 "$s/ring.mm0" >/dev/null
# judged from a copy: judge writes next to the MMU, and the frozen directory is shared by runs
cp $ring "$s/ring-rs.mmu"
judge "$s/ring-rs.mmu" "$s/ring.mm0" || fail "ring: mm0-c does not accept mm0-rs's own MMU against the interface ($?)" "$(cat "$s"/ring-rs.*.log)"
timed "ring.mmu, read" "$lisp" elab/mmu-tool.scm $ring --check "$s/ring.mm0" >"$s/ring.out" || fail "ring:" "$(<"$s/ring.out")"
timed "ring.mmu, read and written" "$lisp" elab/mmu-tool.scm $ring --check "$s/ring.mm0" --out "$s/ring.mmu" >/dev/null
judge "$s/ring.mmu" "$s/ring.mm0" || fail "ring: mm0-c does not accept the output ($?)" "$(cat "$s"/ring.*.log)"
echo "$(head -1 "$s/ring.out")"
echo "ring: written back as $(size "$s/ring.mmu") bytes, accepted by mm0-c against the $(size "$s/ring.mm0")-byte interface printed from it (consistency, not a statement match)"

# An unnamed hypothesis gets a fresh name, which mm0-rs reads (E8.6 review 3)
"$lisp" elab/unnamed-hyp.scm check --out "$s/unnamed.mmu" >"$s/unnamed.out" 2>&1 || fail "unnamed-hyp:" "$(<"$s/unnamed.out")"
grep -q '^  ((hyp2 a) (hyp1 b))$' "$s/unnamed.mmu" || fail "unnamed-hyp: not named hyp2" "$(<"$s/unnamed.mmu")"
judge "$s/unnamed.mmu" elab/out/demo/unnamed.mm0 || fail "unnamed-hyp: judged $?" "$(cat "$s"/unnamed.*.log)"
echo "unnamed-hyp: the unnamed hypothesis written as hyp2, accepted by mm0-rs and mm0-c"
direct "$s/unnamed.mmu" elab/out/demo/unnamed.mm0 elab/unnamed-hyp.scm

# A proof file on a frozen library
timed "frozen-demo" "$lisp" elab/frozen-demo.scm check --out "$s/demo.mmu" >"$s/demo.out" 2>&1 || fail "frozen-demo:" "$(<"$s/demo.out")"
"$lisp" elab/mm0-join.scm "$PWD/elab/out/demo/demo.mm0" "$s/demo.mm0" || fail "frozen-demo: the .mm0 join failed"
judge "$s/demo.mmu" "$s/demo.mm0" || fail "frozen-demo: mm0-c does not accept the output ($?)" "$(cat "$s"/demo.*.log)"
echo "frozen-demo: $(sed -n 's/^out: .*: \([0-9]*\) declarations.*/\1/p' "$s/demo.out") declarations, the frozen library and 4 theorems on it, accepted by mm0-c"
direct "$s/demo.mmu" "$s/demo.mm0" elab/frozen-demo.scm
sed 's/^theorem id (a: wff): \$ a -> a \$;/theorem id (a: wff): $ a -> a -> a $;/' elab/out/demo/lib.mm0 >"$s/bad-lib.mm0"
cmp -s elab/out/demo/lib.mm0 "$s/bad-lib.mm0" && fail "frozen-demo: the .mm0 was not changed"
code=0
"$lisp" elab/mmu-tool.scm elab/out/frozen/lib.mmu --check "$s/bad-lib.mm0" >"$s/bad-lib.out" || code=$?
[[ $code == 1 ]] && grep -q 'theorem id differs from the .mm0' "$s/bad-lib.out" || fail "bad lib.mm0: $code" "$(<"$s/bad-lib.out")"
mkdir "$s/bad"
ln -s "$PWD/elab/core" "$PWD/elab/mm0" "$PWD/elab/out" "$s/bad"
cp "$s/bad-lib.mm0" "$s/bad/bad-lib.mm0"
sed 's|"out/demo/lib.mm0"|"bad-lib.mm0"|' elab/frozen-demo.scm >"$s/bad/demo.scm"
code=0
"$lisp" "$s/bad/demo.scm" check --out "$s/bad.mmu" >"$s/bad.out" 2>&1 || code=$?
[[ $code == 1 && ! -e $s/bad.mmu ]] && grep -q 'error\[statement\] in out/frozen/lib.mmu: .*theorem id differs from the .mm0' "$s/bad.out" ||
	fail "frozen-demo on a wrong .mm0: $code" "$(<"$s/bad.out")"
echo "frozen-demo: a lib.mm0 with id changed is rejected by the reader, alone and in the proof file"

# A malformed MMU is a message of the reader, alone and in the proof file
mkdir "$s/broken"
ln -s "$PWD/elab/core" "$PWD/elab/mm0" "$PWD/elab/out" "$s/broken"
printf '(sort wff)\n\n(theorem t () () (x)\n()\n(x\n' >"$s/broken/lib.mmu"
code=0
"$lisp" elab/mmu-tool.scm "$s/broken/lib.mmu" >"$s/broken.out" 2>&1 || code=$?
[[ $code == 1 ]] && grep -q 'lib.mmu: byte 39: a declaration is not closed$' "$s/broken.out" || fail "broken MMU: $code" "$(<"$s/broken.out")"
sed 's|"out/frozen/lib.mmu" "out/demo/lib.mm0"|"lib.mmu"|' elab/frozen-demo.scm >"$s/broken/demo.scm"
code=0
"$lisp" "$s/broken/demo.scm" check >"$s/broken.out" 2>&1 || code=$?
[[ $code == 1 ]] && grep -q 'error\[syntax\] in lib.mmu: .*lib.mmu: byte 39: a declaration is not closed' "$s/broken.out" ||
	fail "frozen-demo on a broken MMU: $code" "$(<"$s/broken.out")"
echo "broken MMU: a declaration not closed is reported at its byte, alone and in the proof file"

timed "lib.mmu, read: compiling the tool and its libraries" "$lisp" elab/mmu-tool.scm elab/out/frozen/lib.mmu >/dev/null
grep -v '^Command exited' "$s/times" | sed 's/^/time: /'
echo OK
