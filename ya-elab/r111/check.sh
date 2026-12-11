#!/usr/bin/env bash
# Default: ya-prove. With --test, the E8.8 gate on R1.1.1's committed ya-lisp sources (work/R1.1.1, its source since its switch;
# the corpus gate pins its MMU and checked its statements against mm0-rs's once, at the switch):
# ya-elab proves every declaration from the axioms up, on work/'s committed R0.2b and R0.2c; mm0-c
# judges the output against R1.1.1's own model.mm0, joined by ya-elab/mm0-join.scm.
# - ya-elab proves every declaration (r111-model.scm --out) on the result cache (ya-elab/cache.sh,
#   none with --cold), and on the reference store with no cache, the same MMU byte for byte; its
#   count is that of expect.txt
# - a cache entry changed without its sum is made again; one changed with its sum is rejected by
#   the verdict; a run's entries are published once its MMU passed the verdict
# - the verdict .mm0 (model.mm0 joined) as pinned in verdict.sha256; its primitives those of
#   hello/primitives.allow; R1.1.1's audit.py passes on it
# - mm0-rs (exit 0) and mm0-c (exit 0) accept the MMU against the joined model.mm0 (with YA_MMB=ours
#   our MMB writer, ya-elab/mmu-mmb.scm, in mm0-rs's place)
# - negative controls: a source proof broken by hand; a frozen MMU proof (core mm1's frozen-proof)
#   broken by hand, passed on by ya-elab, rejected by mm0-rs, its cache entry not published;
#   R1.1.1's false Boolean law (audit.py) against our MMB
set -euo pipefail
cd "$(dirname "$0")/../.."
source ya-elab/proof-gate.sh
proof_options "$@"
((${#rest[@]} == 0)) || { echo 'usage: r111/check.sh [--test] [--cold]' >&2; exit 2; }
if [[ -z $test_mode ]]; then
	prove=$(proof_command)
	exec "$prove" ya-elab/r111-model.scm work/R1.1.1/model.mm0 --allow ya-elab/hello/primitives.allow "${cold[@]}"
fi
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash ya-elab/r111/check.sh "$@"
fi

[[ -e third-party/mm0/examples/set.mm0 && -e tools/bin/mm0-c ]] || bash tools/link.sh
bash tools/pins.sh
lisp=$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab
# mm0-rs on 1 CPU: on more it can hang in a race (DECISIONS.md), and a hang fails after 20 min
rs=(timeout 1200 taskset -c 0 "$(readlink -e tools/bin/mm0-rs)")
c=$(readlink -e tools/bin/mm0-c)
time=${TIME:-/run/current-system/sw/bin/time}
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
r=ya-elab/r111
w=work/R1.1.1
# --cold: no result cache
CACHE=${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}
((${#cold[@]} == 0)) || CACHE=
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT
start=$SECONDS
# r111-model.scm reads ../work/R1.1.1/model.mm0
ln -s "$PWD/work" "$s/work"

fail() {
	printf '%s\n' "$@" >&2
	exit 1
}

# timed LABEL COMMAND ...: seconds and peak memory of COMMAND appended to $s/times
timed() {
	local label=$1
	shift
	"$time" -a -o "$s/times" -f "$label: %e s, %M KiB" "$@"
}

# judge MMU MM0: 0 when mm0-rs (or ours, mmb_command) converts MMU (exit 0) and mm0-c accepts the
# MMB, 2 when the conversion fails (its MMB is not used), 1 when mm0-c rejects
judge() {
	local base=${1%.mmu} pre=() mmb
	[[ -z ${TL:-} ]] || pre=(timed "$TL")
	rm -f -- "$base.mmb"
	mmb_command "$1" "$base.mmb"
	"${pre[@]}" "${mmb[@]}" >"$base.rs.log" 2>&1 || { judge_status=$?; return 2; }
	"$c" "$base.mmb" <"$2" >"$base.c.log" 2>&1 || return 1
}

# tree OUT: r111-model.scm in OUT, next to ya-elab's libraries and the committed ones R1.1.1's model
# reaches, copied as cache.sh prepare rewrites the files of a tree; their directories in OUT/dirs
tree() {
	mkdir -p "$1"
	ln -s "$PWD/ya-elab/core" "$PWD/ya-elab/mm0" "$PWD/ya-elab/out" "$1/"
	cp ya-elab/r111-model.scm "$1/"
	bash ya-elab/libraries.sh work "$1" --root R1.1.1/model >"$1/dirs" || fail "the committed libraries R1.1.1/model reaches"
}

# elaborate DIR NAME [ARG ...]: DIR's proof file with --out DIR/NAME.mmu, its output in DIR/NAME.out;
# on the result cache $CACHE (as cache.sh prepare left it in DIR/NAME.cache) unless it is empty.
# The cache rewrites the tree: a tree is elaborated once. publish DIR NAME publishes the entries
# the run wrote, once its MMU passed the verdict
elaborate() {
	local code=0 pre=() dir=$1 name=$2 opts=() dirs
	[[ -z ${TL:-} ]] || pre=(timed "$TL")
	shift 2
	if [[ -n ${CACHE:-} ]]; then
		mapfile -t dirs <"$dir/dirs"
		bash ya-elab/cache.sh prepare "$lisp" "$dir" "$CACHE" "$dir/new.$name" "${dirs[@]}" -- "$@" >"$dir/$name.cache"
		opts=(--cache "$dir/new.$name")
	fi
	"${pre[@]}" "$lisp" "$dir/r111-model.scm" check --out "$dir/$name.mmu" "${opts[@]}" "$@" >"$dir/$name.out" 2>&1 || code=$?
	return $code
}

publish() { [[ -z ${CACHE:-} ]] || bash ya-elab/cache.sh publish "$lisp" "$1/new.$2" "$CACHE"; }

# entry DIR NAME ID: the cache key of the unit ID (its path from DIR), as the prepare of elaborate
# DIR NAME wrote it
entry() { awk -v id="$3" '$1 == id { print $2 }' "$1/new.$2/keys"; }

PATH="${lisp%/*}:$PATH" python3 -IB "$r/prove-tree-test.py"
prove=$(proof_command)
bash "$r/prove-cli.sh" "$prove" "$s/cli"

# Elaboration: every declaration proved, every public one the .mm0's
tree "$s/main"
mapfile -t dirs <"$s/main/dirs"
echo "libraries: $(cd "$s/main" && find "${dirs[@]}" -name '*.scm' | wc -l) committed files of ${dirs[*]}"
TL="ya-elab: r111-model.scm --out${CACHE:+ on the cache}" elaborate "$s/main" main || fail "elaboration:" "$(tail -5 "$s/main/main.out")"
grep "theorems elaborated" "$s/main/main.out" | sed "s|^$s/main/||" | cut -c1-200
[[ -z $CACHE ]] || cat "$s/main/main.cache"
# the reference store, in plain ya-lisp and with no cache, gives the same MMU byte for byte
tree "$s/cold"
TL="ya-elab: r111-model.scm --out --store ref, no cache" CACHE='' elaborate "$s/cold" ref --store ref || fail "elaboration on the reference store:" "$(tail -5 "$s/cold/ref.out")"
summary=$(grep "theorems elaborated" "$s/cold/ref.out" | sed "s|^$s/cold/||")
cmp "$s/main/main.mmu" "$s/cold/ref.mmu" || fail "the MMU on the reference store with no cache differs from the C store's${CACHE:+ on the cache}"
echo "reference store, no cache: the same MMU, $(stat -c %s "$s/cold/ref.mmu") bytes"

# The verdict .mm0: pinned, its primitives allowed, R1.1.1's own audit
"$lisp" ya-elab/mm0-join.scm "$PWD/$w/model.mm0" "$s/model.flat.mm0" || fail "verdict: the .mm0 join failed"
(cd "$s" && sha256sum --quiet -c "$OLDPWD/$r/verdict.sha256") || fail "verdict: model.flat.mm0 differs from $r/verdict.sha256"
"$lisp" ya-elab/hello-audit.scm "$s/model.flat.mm0" >"$s/model.prims" || fail "audit:" "$(tail -3 "$s/model.prims")"
diff -u ya-elab/hello/primitives.allow "$s/model.prims" >&2 || fail "audit: model.mm0 trusts other primitives"
mkdir "$s/build"
cp "$s/model.flat.mm0" "$s/build/"
(cd $w && python3 -I -B audit.py "$s/build") || fail "audit.py rejects the joined model.mm0"
echo "verdict: model.mm0 joined as pinned; $(grep -c '^axiom' "$s/model.prims") axioms and the primitives of set.mm0 without ax_ac; audit.py passes"

code=0
TL="${YA_MMB:-mm0-rs}: our MMU to MMB" judge "$s/main/main.mmu" "$s/model.flat.mm0" || code=$?
((code == 0)) || fail "verdict: judged $code" "$(tail -5 "$s/main/main.rs.log" "$s/main/main.c.log")"
compare_stripped_mmb "$s/main/main.mmu" || fail 'verdict: stripped MMB differs or conversion failed'
publish "$s/main" main
echo "verdict: ${YA_MMB:-mm0-rs} converts our MMU (exit 0), mm0-c accepts it against the joined model.mm0 (exit 0)"

# Exercise the migration while the legacy MM1 source still exists
transpiler=$(nix build --no-link --print-out-paths .#mm1-transpile)/bin/mm1-transpile
remake() {
	local out=$1
	shift
	"$transpiler" --root "$w/model.mm1" --own work --out "$out" --in-place a6fb92bbe262 \
		--committed work/R0.2b R0.2b --committed work/R0.2c R0.2c "$@" >"$out.report"
}
remake "$s/remade" --names "$s/names"
# Pin the committed sources at migration, not the author's subsequent proof edits
(cd "$s/remade" && find R1.1.1 -name '*.scm' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum) >"$s/sources.sha256"
(cd "$s" && sha256sum --quiet -c "$OLDPWD/$r/migration.sha256") || fail 'the transpiler did not reproduce the R1.1.1 migration'
"${rs[@]}" compile -q "$w/model.mm1" "$s/mm1.mmu"
"$lisp" ya-elab/mmu-compare.scm "$s/main/main.mmu" "$s/mm1.mmu" "$s/names" >"$s/compared" || fail "MM1 statements:" "$(tail -5 "$s/compared")"
grep -P '^statements total ([1-9]\d*) of \1 equal as mm0-c compares, \1 with the same names and dummy order too$' "$s/compared" ||
	fail 'MM1 names or dummy order differ, or no statements compared' "$(tail -1 "$s/compared")"
printf '*\n' >"$s/all"
for kind in explicit frozen-proof; do
	dir=$s/$kind
	tree "$dir"
	remake "$dir" "--$kind" "$s/all"
	grep -Eq "^total .*theorems ([1-9][0-9]*) .* $kind \\1( |$)" "$dir.report" || fail "not every R1.1.1 theorem was transpiled as $kind"
	elaborate "$dir" all || fail "$kind:" "$(tail -5 "$dir/all.out")"
	judge "$dir/all.mmu" "$s/model.flat.mm0" || fail "$kind: rejected" "$(tail -5 "$dir"/all.*.log)"
	echo "all R1.1.1 theorems as $kind: accepted"
done

# The count against the committed expectation
echo "$summary" | sed 's/; [0-9]* unification steps$//' >"$s/expect.txt"
diff -u $r/expect.txt "$s/expect.txt" >&2 || fail "counts differ from $r/expect.txt"
echo "counts: as $r/expect.txt"

# Negative controls. A source proof broken by hand: sumSafe's hypothesis replaced
bad=$s/bad-source
tree "$bad"
sed -i "s/'(sumSafe word_sumLaws hne))/'(sumSafe word_sumLaws word_sumLaws))/" "$bad/R1.1.1/model.scm"
! cmp -s "$bad/R1.1.1/model.scm" $w/model.scm || fail "bad-source: the proof was not changed"
code=0
elaborate "$bad" bad || code=$?
[[ $code == 1 && ! -e $bad/bad.mmu ]] && grep -q 'error\[[a-z]*\] in word_sumSafe' "$bad/bad.out" ||
	fail "bad-source: $code" "$(tail -3 "$bad/bad.out")"
echo "negative source proof: ya-elab rejects word_sumSafe: $(grep -o 'error\[[a-z]*\] in word_sumSafe[^;]*' "$bad/bad.out" | head -1 | cut -c1-120)"
# a frozen MMU proof written by hand, broken: word_sumSafe's proof applies sumNonvac. ya-elab passes
# a frozen proof on as it is; mm0-rs rejects it, and its cache entry is not published
bad=$s/bad-frozen-proof
tree "$bad"
sed -i "s/'(sumSafe word_sumLaws hne))/(frozen-proof '() '(sumNonvac ((word_V) asum aret) (word_sumLaws ()) hne)))/" "$bad/R1.1.1/model.scm"
grep -q "(frozen-proof '() '(sumNonvac" "$bad/R1.1.1/model.scm" || fail "bad-frozen-proof: the proof was not changed"
code=0
elaborate "$bad" bad || code=$?
((code == 0)) || fail "bad-frozen-proof: ya-elab takes a frozen proof as it is, exit $code" "$(tail -3 "$bad/bad.out")"
code=0
judge "$bad/bad.mmu" "$s/model.flat.mm0" || code=$?
sum_arity_rejected() {
	((code == 2)) && mmb_rejected "$bad/bad.rs.log" "$judge_status" 'word_sumSafe: not a proof: (sumNonvac' 'incorrect number of term arguments'
}
sum_arity_rejected || fail "bad-frozen-proof: expected sumNonvac arity rejection, judged $code" "$(tail -5 "$bad/bad.rs.log")"
[[ -z $CACHE || ! -e $CACHE/$(entry "$bad" bad R1.1.1/model.scm).sum ]] || fail "bad-frozen-proof: its cache entry was published"
echo "negative frozen proof: ya-elab passes it on, ${YA_MMB:-mm0-rs} rejects it, its cache entry is not published: $(grep -m1 'error' "$bad/bad.rs.log" | cut -c1-100)"
# a statement changed: R1.1.1's false Boolean law (audit.py) against our MMB
code=0
"$c" "$s/main/main.mmb" <"$s/build/false-bool.mm0" >"$s/false-bool.log" 2>&1 || code=$?
((code == 255)) || fail "false Boolean law: mm0-c exit $code, not 255"
echo "negative statement: R1.1.1's false Boolean law against our MMB: mm0-c exit 255"

# The result cache, on a copy holding the main run's entries: an entry not matching its sum is
# made again, the same MMU; one changed with its sum is used and the verdict rejects the output
if [[ -n $CACHE ]]; then
	key=$(entry "$s/main" main R1.1.1/model.scm)
	[[ -e $CACHE/$key.sum ]] || fail "cache: no entry of R1.1.1/model.scm"
	for kind in sum consistent; do
		bad=$s/cache-$kind
		mkdir -p "$bad/cache"
		while read -r _ k; do
			[[ ! -e $CACHE/$k.sum ]] || cp "$CACHE/$k".{mmu,fasl,sum} "$bad/cache/"
		done <"$s/main/new.main/keys"
		awk '/^\(theorem word_sumSafe / { hit = 1 } hit && sub(/\(sumSafe \(/, "(sumNonvac (") { hit = 0 } { print }' \
			"$CACHE/$key.mmu" >"$bad/cache/$key.mmu"
		! cmp -s "$bad/cache/$key.mmu" "$CACHE/$key.mmu" || fail "cache-$kind: the entry was not changed"
		[[ $kind == sum ]] || bash ya-elab/cache.sh sum "$lisp" "$bad/cache" "$key"
		tree "$bad"
		code=0
		CACHE=$bad/cache elaborate "$bad" bad || code=$?
		((code == 0)) || fail "cache-$kind: elaboration exit $code" "$(tail -3 "$bad/bad.out")"
		code=0
		judge "$bad/bad.mmu" "$s/model.flat.mm0" || code=$?
		if [[ $kind == sum ]]; then
			((code == 0)) || fail "cache-sum: repaired proof rejected, judge $code"
			grep -q '^cache: .* 1 entries that did not match their sum made again$' "$bad/bad.cache" && cmp -s "$bad/bad.mmu" "$s/main/main.mmu" ||
				fail "cache-sum: $(<"$bad/bad.cache")"
			echo "cache control: an entry changed without its sum is made again, the same MMU"
		else
			sum_arity_rejected || fail "cache-consistent: expected sumNonvac arity rejection, judged $code" "$(tail -5 "$bad/bad.rs.log")"
			echo "cache control: an entry changed with its sum is used, ${YA_MMB:-mm0-rs} rejects the output: $(grep -m1 'error' "$bad/bad.rs.log" | cut -c1-80)"
		fi
	done
fi

grep -v '^Command exited' "$s/times" | sed 's/^/time: /'
echo "time: $((SECONDS - start)) s"
echo OK
