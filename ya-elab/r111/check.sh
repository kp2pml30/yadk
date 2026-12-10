#!/usr/bin/env bash
# The E8.8 gate, no frozen library since E8.9: R1.1.1's .mm1 files and those of R0.2b and R0.2c it
# imports transpiled by tools/mm1-transpile (ELABORATOR.md E12) and proved by ya-elab from the
# axioms up; mm0-c judges the output against R1.1.1's own model.mm0, joined by mm0-rs, as
# work/R1.1.1/check.sh judges mm0-rs's.
# - tags.mm1 and widths.mm1 are their generators' output (work/R1.1.1/tags.py, widths.py)
# - the transpiler, built by the flake, remakes ya-elab/r111 byte for byte from the fallback lists
#   explicit.txt and frozen-proof.txt, and ya-elab/base (base/transpile.sh); its counts are those
#   of expect.txt and base/expect.txt
# - ya-elab proves every declaration (r111-model.scm --out), on the C store and the reference with
#   the same MMU; the statements equal mm0-rs's
# - the verdict .mm0 (model.mm0 joined) as pinned in verdict.sha256; its primitives those of
#   hello/primitives.allow; R1.1.1's audit.py passes on it
# - mm0-rs (exit 0) and mm0-c (exit 0) accept the MMU against the joined model.mm0
# - every theorem as the explicit term mm0-rs found, and as its frozen MMU proof: judged the same
# - negative controls: a source proof, an explicit term and a frozen proof broken by hand; R1.1.1's
#   false Boolean law (audit.py) against our MMB
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash ya-elab/r111/check.sh
fi

[[ -e third-party/mm0/examples/set.mm0 && -e tools/bin/mm0-c ]] || bash tools/link.sh
bash tools/pins.sh
lisp=$(nix build --no-link --print-out-paths .#ya-lisp)/bin/ya-lisp
transpile=$(nix build --no-link --print-out-paths .#mm1-transpile)/bin/mm1-transpile
rs=$(readlink -e tools/bin/mm0-rs)
c=$(readlink -e tools/bin/mm0-c)
time=${TIME:-/run/current-system/sw/bin/time}
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
r=ya-elab/r111
w=work/R1.1.1
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT
start=$SECONDS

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

# judge MMU MM0: 0 when mm0-rs converts MMU (exit 0) and mm0-c accepts the MMB, 2 when mm0-rs
# fails (its MMB is not used), 1 when mm0-c rejects
judge() {
	local base=${1%.mmu} pre=()
	[[ -z ${TL:-} ]] || pre=(timed "$TL")
	rm -f -- "$base.mmb"
	"${pre[@]}" "$rs" compile -q "$1" "$base.mmb" >"$base.rs.log" 2>&1 || return 2
	"$c" "$base.mmb" <"$2" >"$base.c.log" 2>&1 || return 1
}

# transpile OUT [ARG ...]: R1.1.1 into OUT/r111, a proof file tree next to ya-elab's libraries, on
# the base transpiled into OUT/base (judge, transpile and elaborate are timed as $TL when it is set)
transpile() {
	local out=$1 pre=()
	[[ -z ${TL:-} ]] || pre=(timed "$TL")
	shift
	mkdir -p "$out"
	ln -sfn "$PWD/ya-elab/core" "$PWD/ya-elab/mm0" "$PWD/ya-elab/out" "$out/"
	ln -sfn "$PWD/work" "$s/work"
	cp ya-elab/r111-model.scm "$out/"
	bash ya-elab/base/transpile.sh "$transpile" "$out/base" --report "$out/base.report"
	"${pre[@]}" "$transpile" --root $w/model.mm1 --own $w --out "$out/r111" --name r111 \
		--extern work/R0.2b "base R0.2b" --extern work/R0.2c "base R0.2c" "$@"
}

# elaborate DIR NAME [ARG ...]: DIR's proof file with --out DIR/NAME.mmu, its output in DIR/NAME.out
elaborate() {
	local code=0 pre=() dir=$1 name=$2
	[[ -z ${TL:-} ]] || pre=(timed "$TL")
	shift 2
	"${pre[@]}" "$lisp" "$dir/r111-model.scm" check --out "$dir/$name.mmu" "$@" >"$dir/$name.out" 2>&1 || code=$?
	return $code
}

# The generators' output is what the transpiler reads
python3 -I -B -c 'import sys; sys.path.insert(0, sys.argv[1]); import tags; print(tags.generate(), end="")' $w >"$s/tags.mm1"
python3 -I -B -c 'import sys; sys.path.insert(0, sys.argv[1]); import widths; print(widths.emit(), end="")' $w >"$s/widths.mm1"
cmp $w/tags.mm1 "$s/tags.mm1" || fail "tags.mm1 is not tags.py's output"
cmp $w/widths.mm1 "$s/widths.mm1" || fail "widths.mm1 is not widths.py's output"
echo "generators: tags.mm1 and widths.mm1 are tags.py's and widths.py's output"

# The transpiled files: remade byte for byte, with the committed counts
TL="transpiler (elaboration by mm0-rs included)" transpile "$s/main" --explicit $r/explicit.txt --frozen-proof $r/frozen-proof.txt \
	--report "$s/report.txt" --names "$s/names.txt"
diff -r -x check.sh -x '*.txt' -x verdict.sha256 $r "$s/main/r111" >&2 || fail "the transpiled files differ from $r: regenerate them"
diff -r -x '*.txt' -x '*.sh' ya-elab/base "$s/main/base" >&2 || fail "the transpiled base differs from ya-elab/base: regenerate it"
diff -u ya-elab/base/expect.txt "$s/main/base.report" >&2 || fail "the base's counts differ from ya-elab/base/expect.txt"
echo "transpiler: $(grep -c "^file " "$s/report.txt") files the same as $r, $(grep -c "^file " "$s/main/base.report") the same as ya-elab/base; $(grep -c . "$s/names.txt") declarations in the closure"

# Elaboration: every declaration proved, every public one the .mm0's
TL="ya-elab: r111-model.scm --out" elaborate "$s/main" main || fail "elaboration:" "$(tail -5 "$s/main/main.out")"
summary=$(grep "theorems elaborated" "$s/main/main.out" | sed "s|^$s/main/||")
echo "$summary" | cut -c1-200
# the reference store, in plain ya-lisp, gives the same MMU byte for byte
TL="ya-elab: r111-model.scm --out --store ref" elaborate "$s/main" ref --store ref || fail "elaboration on the reference store:" "$(tail -5 "$s/main/ref.out")"
cmp "$s/main/main.mmu" "$s/main/ref.mmu" || fail "the reference store's MMU differs from the C store's"
echo "reference store: the same MMU, $(stat -c %s "$s/main/ref.mmu") bytes"

# The verdict .mm0: pinned, its primitives allowed, R1.1.1's own audit
(cd $w && "$rs" join model.mm0 "$s/model.flat.mm0")
(cd "$s" && sha256sum --quiet -c "$OLDPWD/$r/verdict.sha256") || fail "verdict: model.flat.mm0 differs from $r/verdict.sha256"
"$lisp" ya-elab/hello-audit.scm "$s/model.flat.mm0" >"$s/model.prims" || fail "audit:" "$(tail -3 "$s/model.prims")"
diff -u ya-elab/hello/primitives.allow "$s/model.prims" >&2 || fail "audit: model.mm0 trusts other primitives"
mkdir "$s/build"
cp "$s/model.flat.mm0" "$s/build/"
(cd $w && python3 -I -B audit.py "$s/build") || fail "audit.py rejects the joined model.mm0"
echo "verdict: model.mm0 joined as pinned; $(grep -c '^axiom' "$s/model.prims") axioms and the primitives of set.mm0 without ax_ac; audit.py passes"

code=0
TL="mm0-rs: our MMU to MMB" judge "$s/main/main.mmu" "$s/model.flat.mm0" || code=$?
((code == 0)) || fail "verdict: judged $code" "$(tail -5 "$s/main/main.rs.log" "$s/main/main.c.log")"
echo "verdict: mm0-rs converts our MMU (exit 0), mm0-c accepts it against the joined model.mm0 (exit 0)"

# Statements against mm0-rs's own elaboration of the same files
timed "mm0-rs: compile model.mm1 to MMU" "$rs" compile -q $w/model.mm1 "$s/rs.mmu" >/dev/null
"$lisp" ya-elab/mmu-compare.scm "$s/main/main.mmu" "$s/rs.mmu" "$s/names.txt" >"$s/compare.txt" ||
	fail "statements differ from mm0-rs's:" "$(grep differs "$s/compare.txt" | head -5)"
tail -1 "$s/compare.txt"

# Counts against the committed expectation
{
	cat "$s/report.txt"
	echo "$summary" | sed 's/; [0-9]* unification steps$//'
	grep '^statements ' "$s/compare.txt"
} >"$s/expect.txt"
diff -u $r/expect.txt "$s/expect.txt" >&2 || fail "counts differ from $r/expect.txt"
echo "counts: as $r/expect.txt: $(grep '^total' "$s/report.txt")"

# The fallbacks, for every theorem: the explicit term mm0-rs found, and its MMU proof as it is
echo '*' >"$s/all.txt"
for kind in explicit frozen-proof; do
	transpile "$s/$kind" --$kind "$s/all.txt" >/dev/null
	TL="ya-elab: every theorem as $kind" elaborate "$s/$kind" all || fail "$kind:" "$(tail -5 "$s/$kind/all.out")"
	code=0
	judge "$s/$kind/all.mmu" "$s/model.flat.mm0" || code=$?
	((code == 0)) || fail "$kind: judged $code" "$(tail -5 "$s/$kind"/all.*.log)"
	echo "fallback $kind: $(grep -o '[0-9]* theorems elaborated' "$s/$kind/all.out"), accepted by mm0-rs and mm0-c"
done

# Negative controls. A transpiled proof broken by hand: sumSafe's hypothesis replaced
bad=$s/bad-source
transpile "$bad" --explicit $r/explicit.txt --frozen-proof $r/frozen-proof.txt >/dev/null
sed -i "s/'(sumSafe word_sumLaws hne))/'(sumSafe word_sumLaws word_sumLaws))/" "$bad/r111/model.scm"
! cmp -s "$bad/r111/model.scm" $r/model.scm || fail "bad-source: the proof was not changed"
code=0
elaborate "$bad" bad || code=$?
[[ $code == 1 && ! -e $bad/bad.mmu ]] && grep -q 'error\[[a-z]*\] in word_sumSafe' "$bad/bad.out" ||
	fail "bad-source: $code" "$(tail -3 "$bad/bad.out")"
echo "negative source proof: ya-elab rejects word_sumSafe: $(grep -o 'error\[[a-z]*\] in word_sumSafe[^;]*' "$bad/bad.out" | head -1 | cut -c1-120)"
# an explicit term and a frozen MMU proof broken: word_sumSafe's proof applies sumNonvac
for kind in explicit frozen-proof; do
	cp -r "$s/$kind" "$s/bad-$kind"
	ln -sfn "$PWD/ya-elab/core" "$PWD/ya-elab/mm0" "$PWD/ya-elab/out" "$s/bad-$kind/"
	awk '/theorem F pub word_sumSafe/ { hit = 1 } hit && sub(/\(sumSafe \(/, "(sumNonvac (") { hit = 0 } { print }' \
		"$s/$kind/r111/model.scm" >"$s/bad-$kind/r111/model.scm"
	! cmp -s "$s/bad-$kind/r111/model.scm" "$s/$kind/r111/model.scm" || fail "bad-$kind: the proof was not changed"
	code=0
	elaborate "$s/bad-$kind" bad || code=$?
	if [[ $kind == explicit ]]; then
		[[ $code == 1 ]] && grep -q 'error\[replay\] in word_sumSafe' "$s/bad-$kind/bad.out" ||
			fail "bad-explicit: $code" "$(tail -3 "$s/bad-$kind/bad.out")"
		echo "negative explicit term: ya-elab's replay checker rejects word_sumSafe"
	else
		((code == 0)) || fail "bad-frozen-proof: ya-elab takes a frozen proof as it is, exit $code" "$(tail -3 "$s/bad-$kind/bad.out")"
		code=0
		judge "$s/bad-$kind/bad.mmu" "$s/model.flat.mm0" || code=$?
		((code == 2)) || fail "bad-frozen-proof: judged $code, not rejected by mm0-rs"
		echo "negative frozen proof: ya-elab passes it on, mm0-rs rejects it: $(grep -m1 'error' "$s/bad-$kind/bad.rs.log" | cut -c1-100)"
	fi
done
# a statement changed: R1.1.1's false Boolean law (audit.py) against our MMB
code=0
"$c" "$s/main/main.mmb" <"$s/build/false-bool.mm0" >"$s/false-bool.log" 2>&1 || code=$?
((code == 255)) || fail "false Boolean law: mm0-c exit $code, not 255"
echo "negative statement: R1.1.1's false Boolean law against our MMB: mm0-c exit 255"

grep -v '^Command exited' "$s/times" | sed 's/^/time: /'
echo "time: $((SECONDS - start)) s"
echo OK
