#!/usr/bin/env bash
# Default: ya-prove. With --test, the E8.8 gate on the committed ya-lisp sources of example/sum (its source since its switch;
# the corpus gate pins its MMB and checked its statements against mm0-rs's once, at the switch):
# ya-elab proves every declaration from the axioms up, on the committed libraries of logic/; mm0-c
# judges the output against its own model.mm0, joined by elab/mm0-join.scm.
# - ya-elab proves every declaration (r111-model.scm --out) on the result cache (none with --cold), and on the reference store with no cache, the same output byte for byte; its
#   count is that of expect.txt. The output is MMB, with YA_MMB=ours or mm0-rs MMU (proof-gate.sh)
# - altered cache entries, of MMB objects and of MMU, are rebuilt
# - the verdict .mm0 (model.mm0 joined) as pinned in verdict.sha256; its primitives those of
#   hello/primitives.allow; its audit.py passes on it
# - mm0-c (exit 0) accepts the MMB against the joined model.mm0, and the converter (exit 0) the MMU
#   when the output is one
# - the MMB ya-elab writes itself is the one made of its MMU (out/direct-mmb.sh), which is the judged
#   one's up to the index
# - negative controls: a source proof broken by hand; a frozen MMU proof (core mm1's frozen-proof)
#   broken by hand, passed on to MMU by ya-elab and rejected by the converter, and rejected by
#   ya-elab's own MMB writer;
#   the false Boolean law (audit.py) against our MMB
set -euo pipefail
cd "$(dirname "$0")/../.."
source elab/proof-gate.sh
proof_options "$@"
((${#rest[@]} == 0)) || { echo 'usage: r111/check.sh [--test] [--cold]' >&2; exit 2; }
if [[ -z $test_mode ]]; then
	prove=$(proof_command)
	exec "$prove" elab/r111-model.scm example/sum/model.mm0 --allow elab/hello/primitives.allow "${cold[@]}"
fi
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash elab/r111/check.sh "$@"
fi

[[ -e third-party/mm0/examples/set.mm0 && -e tools/bin/mm0-c ]] || bash tools/link.sh
bash tools/pins.sh
lisp=$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab
# mm0-rs on 1 CPU: on more it can hang in a race (DECISIONS.md), and a hang fails after 20 min
rs=(timeout 1200 taskset -c 0 "$(readlink -e tools/bin/mm0-rs)")
c=$(readlink -e tools/bin/mm0-c)
time=${TIME:-/run/current-system/sw/bin/time}
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
r=elab/r111
w=example/sum
# --cold: no result cache
CACHE=${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}
((${#cold[@]} == 0)) || CACHE=
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT
start=$SECONDS
# r111-model.scm reads ../example/sum/model.mm0
link_sources "$PWD" "$s"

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

# tree OUT: r111-model.scm in OUT, next to ya-elab's libraries and the committed ones example/sum/model
# reaches; negative controls edit private copies
tree() {
	mkdir -p "$1"
	ln -s "$PWD/elab/core" "$PWD/elab/mm0" "$PWD/elab/out" "$1/"
	cp elab/r111-model.scm "$1/"
	bash elab/libraries.sh . "$1" --root example/sum/model >"$1/dirs" || fail "the committed libraries example/sum/model reaches"
}

# elaborate DIR NAME [ARG ...]: DIR's proof file with --out DIR/NAME.$out_format, its output in
# DIR/NAME.out; on the result cache $CACHE unless empty
elaborate() {
	local code=0 pre=() dir=$1 name=$2 opts=() dirs
	[[ -z ${TL:-} ]] || pre=(timed "$TL")
	shift 2
	[[ -z ${CACHE:-} ]] || opts=(--cache "$CACHE" --cache-trace)
	"${pre[@]}" "$lisp" "$dir/r111-model.scm" check --out "$dir/$name.$out_format" "${opts[@]}" "$@" >"$dir/$name.out" 2>&1 || code=$?
	return $code
}

entry() { awk '$1 == "cache-unit" && $2 == "example/sum/model" { print $3 }' "$1"; }

bash "$r/unit-cache.sh" "$lisp" "$s/unit-cache"
bash "$r/unit-mmb.sh" "$lisp" "$s/unit-mmb"
bash "$r/unit-edits.sh" "$lisp" "$s/unit-edits"
PATH="${lisp%/*}:$PATH" python3 -IB "$r/prove-tree-test.py"
prove=$(proof_command)
bash "$r/prove-cli.sh" "$prove" "$s/cli"

# Elaboration: every declaration proved, every public one the .mm0's
tree "$s/main"
mapfile -t dirs <"$s/main/dirs"
echo "libraries: $(cd "$s/main" && find "${dirs[@]}" -name '*.scm' | wc -l) committed files of ${dirs[*]}"
TL="ya-elab: r111-model.scm --out${CACHE:+ on the cache}" elaborate "$s/main" main || fail "elaboration:" "$(tail -5 "$s/main/main.out")"
grep "theorems elaborated" "$s/main/main.out" | sed "s|^$s/main/||" | cut -c1-200
if [[ -n $CACHE ]]; then
	grep '^cache:' "$s/main/main.out"
	elaborate "$s/main" warm && cmp "$s/main/main.$out_format" "$s/main/warm.$out_format" || fail "warm ${out_format^^} differs"
fi
# the reference store, in plain ya-lisp and with no cache, gives the same output byte for byte
tree "$s/cold"
TL="ya-elab: r111-model.scm --out --store ref, no cache" CACHE='' elaborate "$s/cold" ref --store ref || fail "elaboration on the reference store:" "$(tail -5 "$s/cold/ref.out")"
summary=$(grep "theorems elaborated" "$s/cold/ref.out" | sed "s|^$s/cold/||")
cmp "$s/main/main.$out_format" "$s/cold/ref.$out_format" || fail "the ${out_format^^} on the reference store with no cache differs from the C store's${CACHE:+ on the cache}"
echo "reference store, no cache: the same ${out_format^^}, $(stat -c %s "$s/cold/ref.$out_format") bytes"

# The verdict .mm0: pinned, its primitives allowed, its own audit
"$lisp" elab/mm0-join.scm "$PWD/$w/model.mm0" "$s/model.flat.mm0" || fail "verdict: the .mm0 join failed"
(cd "$s" && sha256sum --quiet -c "$OLDPWD/$r/verdict.sha256") || fail "verdict: model.flat.mm0 differs from $r/verdict.sha256"
"$lisp" elab/hello-audit.scm "$s/model.flat.mm0" >"$s/model.prims" || fail "audit:" "$(tail -3 "$s/model.prims")"
diff -u elab/hello/primitives.allow "$s/model.prims" >&2 || fail "audit: model.mm0 trusts other primitives"
mkdir "$s/build"
cp "$s/model.flat.mm0" "$s/build/"
(cd $w && python3 -I -B audit.py "$s/build") || fail "audit.py rejects the joined model.mm0"
echo "verdict: model.mm0 joined as pinned; $(grep -c '^axiom' "$s/model.prims") axioms and the primitives of set.mm0 without ax_ac; audit.py passes"

code=0
TL="$YA_MMB: our MMU to MMB" judge "$s/main/main" "$s/model.flat.mm0" || code=$?
((code == 0)) || fail "verdict: judged $code" "$(tail -5 "$s/main/main.rs.log" "$s/main/main.c.log")"
echo "verdict: mm0-c accepts our MMB, $mmb_origin, against the joined model.mm0 (exit 0)"
# the MMU of the same proofs
mmu=$s/main/main
if [[ $out_format == mmb ]]; then
	mmu=$s/main/mmu
	out_format=mmu elaborate "$s/main" mmu || fail "elaboration to MMU:" "$(tail -5 "$mmu.out")"
fi
strip_mmb "$s/main/main" || fail 'verdict: our MMB cannot be stripped'
compare_stripped_mmb "$mmu.mmu" && compare_stripped_mmb "$mmu.mmu" "$s/main/main.stripped.mmb" ||
	fail 'verdict: stripped MMB differs or conversion failed'
LISP=$lisp MM0_RS=${rs[-1]} MM0_C=$c bash elab/out/direct-mmb.sh "$mmu.mmu" "$s/model.flat.mm0" "$s/main/r111-model.scm" ||
	fail 'verdict: the direct MMB'

# The count against the committed expectation
echo "$summary" | sed 's/; [0-9]* unification steps$//' >"$s/expect.txt"
diff -u $r/expect.txt "$s/expect.txt" >&2 || fail "counts differ from $r/expect.txt"
echo "counts: as $r/expect.txt"

lap
# Negative controls. A source proof broken by hand: sumSafe's hypothesis replaced
bad=$s/bad-source
tree "$bad"
sed -i "s/'(sumSafe word_sumLaws hne))/'(sumSafe word_sumLaws word_sumLaws))/" "$bad/example/sum/model.scm"
! cmp -s "$bad/example/sum/model.scm" $w/model.scm || fail "bad-source: the proof was not changed"
code=0
elaborate "$bad" bad || code=$?
[[ $code == 1 && ! -e $bad/bad.$out_format ]] && grep -q 'error\[[a-z]*\] in word_sumSafe' "$bad/bad.out" ||
	fail "bad-source: $code" "$(tail -3 "$bad/bad.out")"
echo "negative source proof: ya-elab rejects word_sumSafe: $(grep -o 'error\[[a-z]*\] in word_sumSafe[^;]*' "$bad/bad.out" | head -1 | cut -c1-120)"
lap source "$bad/bad.out"
# a frozen MMU proof written by hand, broken: word_sumSafe's proof applies sumNonvac. ya-elab passes
# a frozen proof on to MMU as it is; the converter rejects it even though the unit is cached
bad=$s/bad-frozen-proof
tree "$bad"
sed -i "s/'(sumSafe word_sumLaws hne))/(frozen-proof '() '(sumNonvac ((word_V) asum aret) (word_sumLaws ()) hne)))/" "$bad/example/sum/model.scm"
grep -q "(frozen-proof '() '(sumNonvac" "$bad/example/sum/model.scm" || fail "bad-frozen-proof: the proof was not changed"
code=0
out_format=mmu elaborate "$bad" bad || code=$?
((code == 0)) || fail "bad-frozen-proof: ya-elab takes a frozen proof as it is, exit $code" "$(tail -3 "$bad/bad.out")"
code=0
out_format=mmu judge "$bad/bad" "$s/model.flat.mm0" || code=$?
sum_arity_rejected() {
	((code == 2)) && mmb_rejected "$bad/bad.rs.log" "$judge_status" 'word_sumSafe: not a proof: (sumNonvac' 'incorrect number of term arguments'
}
sum_arity_rejected || fail "bad-frozen-proof: expected sumNonvac arity rejection, judged $code" "$(tail -5 "$bad/bad.rs.log")"
[[ -z $CACHE || -f $CACHE/$(entry "$bad/bad.out") ]] || fail 'bad-frozen-proof: expected an untrusted cache entry'
echo "negative frozen proof: ya-elab passes it on to MMU, ${YA_MMB/direct/mm0-rs} rejects it"
# ya-elab's own MMB writer does not write it
code=0
out_format=mmb elaborate "$bad" direct || code=$?
[[ $code == 1 && ! -e $bad/direct.mmb ]] &&
	grep -Fq 'direct.mmb not written: word_sumSafe: not a proof: (sumNonvac' "$bad/direct.out" ||
	fail "bad-frozen-proof: ya-elab --out direct.mmb: exit $code" "$(tail -3 "$bad/direct.out")"
echo "negative frozen proof: ya-elab writes no MMB of it"
lap "frozen proof" "$bad/bad.out"
# a statement changed: the false Boolean law (audit.py) against our MMB
code=0
"$c" "$s/main/main.mmb" <"$s/build/false-bool.mm0" >"$s/false-bool.log" 2>&1 || code=$?
((code == 255)) && grep -q '^at wLawBool: unify failure' "$s/false-bool.log" ||
	fail "false Boolean law: mm0-c exit $code, not 255 at wLawBool" "$(head -20 "$s/false-bool.log")"
echo "negative statement: the false Boolean law against our MMB: mm0-c rejects wLawBool"
lap "negative statement"

# The result cache, on a copy holding a run's entries: an entry not matching its sum is made again,
# the same output, whether it is cut, a proof in it changed or, in MMU, only a space
if [[ -n $CACHE ]]; then
	for control in mmb/malformed mmb/consistent mmu/malformed mmu/whitespace mmu/consistent; do
		format=${control%/*} kind=${control#*/}
		good=$s/main/main
		if [[ $format != "$out_format" ]]; then
			[[ $format == mmu ]] || continue
			good=$mmu
		fi
		key=$(entry "$good.out")
		[[ -f $CACHE/$key ]] || fail 'cache: no entry of example/sum/model'
		bad=$s/cache-$format-$kind
		mkdir -p "$bad/cache"
		while read -r k; do
			install -D "$CACHE/$k" "$bad/cache/$k"
		done < <(awk '$1 == "cache-unit" {print $3}' "$good.out")
		if [[ $kind == malformed ]]; then
			truncate -s 1 "$bad/cache/$key"
		elif [[ $kind == whitespace ]]; then
			perl -0777 -pe 's/\(sumSafe \(/(sumSafe\t(/ or die "no sumSafe proof"' "$CACHE/$key" >"$bad/cache/$key"
		elif [[ $format == mmb ]]; then
			perl -0777 -pe 's/\bsumSafe\b/badSafe/ or die "no citation of sumSafe"' "$CACHE/$key" >"$bad/cache/$key"
		else
			perl -0777 -pe 's/\(sumSafe \(/(badSafe (/ or die "no sumSafe proof"' "$CACHE/$key" >"$bad/cache/$key"
		fi
		tree "$bad"
		code=0
		out_format=$format CACHE=$bad/cache elaborate "$bad" bad || code=$?
		((code == 0)) || fail "cache-$format-$kind: elaboration exit $code" "$(tail -3 "$bad/bad.out")"
		code=0
		out_format=$format judge "$bad/bad" "$s/model.flat.mm0" || code=$?
		((code == 0)) && grep -Fxq 'cache: 64 hits, 1 misses' "$bad/bad.out" && cmp -s "$bad/bad.$format" "$good.$format" ||
			fail "cache-$format-$kind: altered entry did not rebuild to the same, accepted ${format^^}"
		echo "cache control: $kind blob rebuilt, same ${format^^}"
		lap "altered entry" "$bad/bad.out"
	done
fi

grep -v '^Command exited' "$s/times" | sed 's/^/time: /'
laps controls
laps_total
echo "time: $((SECONDS - start)) s"
echo OK
