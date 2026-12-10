#!/usr/bin/env bash
# The E8.7 gate, no frozen library since E8.9: the hello compiler's theorems (M-hello.1's images)
# made by a ya-lisp generator and elaborated by ya-elab on M-hello.1's library, whose .mm1 files are
# transpiled by tools/mm1-transpile and elaborated from the axioms up; mm0-c judges the output
# against M-hello.1's own images.mm0, joined by mm0-rs, and mm0-rs's conversion must succeed too.
# - M-hello.1's tree staged (hello/stage.sh) into a directory of this run; its R0.2b and R0.2c files
#   are work/'s, the generated .mm1 files their generators' output
# - the transpiler, built by the flake, remakes ya-elab/base and the transpiled tree under
#   ya-elab/hello byte for byte; its counts are those of hello/expect.txt and base/expect.txt
# - mm0-rs's MMU export fails with an error, not a panic or a hang, on hello/repro
# - the generator and the elaboration of the whole closure: hello-images.scm --out, on the result
#   cache (ya-elab/cache.sh; none with --cold), the MMU pinned in hello/mmu.sha256 either way; the
#   statements equal mm0-rs's
# - the primitives of the joined images.mm0: those of hello/primitives.allow (set.mm0 without ax_ac)
# - mm0-rs (exit 0) and mm0-c (exit 0) accept the MMU against the joined images.mm0
# - the ELFs read back from the joined .mm0 and from our MMU equal work/M-hello.0/out; they run
# - negative controls: 3 mutated generators, M-hello.1's altered payloads, stale endpoint and
#   statement controls, the byte gate's stale and other-AST cases
# - sizes and times against M-hello.1's gen_images.py and mm0-rs compile of images.mm1
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash ya-elab/hello/check.sh "$@"
fi

[[ -e third-party/mm0/examples/set.mm0 && -e tools/bin/mm0-c ]] || bash tools/link.sh
bash tools/pins.sh
package=$(nix build --no-link --print-out-paths .#ya-lisp)
lisp=$package/bin/ya-lisp
transpile=$(nix build --no-link --print-out-paths .#mm1-transpile)/bin/mm1-transpile
rs=$(readlink -e tools/bin/mm0-rs)
c=$(readlink -e tools/bin/mm0-c)
time=${TIME:-/run/current-system/sw/bin/time}
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
out0=work/M-hello.0/out
# --cold: no result cache
CACHE=${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}
[[ ${1:-} != --cold ]] || CACHE=
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT
stage=$s/stage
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
# fails (it may still write an MMB, which is not used), 1 when mm0-c rejects
judge() {
	local base=${1%.mmu}
	rm -f -- "$base.mmb"
	"$rs" compile -q "$1" "$base.mmb" >"$base.rs.log" 2>&1 || return 2
	"$c" "$base.mmb" <"$2" >"$base.c.log" 2>&1 || return 1
}

# alter LINE-PREFIX FROM TO IN OUT [last]: on the 1 line of IN starting with LINE-PREFIX, the 1
# occurrence of FROM (or the last 1, with last) becomes TO
alter() {
	awk -v pre="$1" -v from="$2" -v to="$3" -v last="${6:-}" '
		index($0, pre) == 1 {
			lines++
			n = 0; rest = $0; at = 0; pos = 0
			while ((i = index(rest, from)) > 0) { n++; pos = at + i; at += i; rest = substr(rest, i + 1) }
			if (n == 0 || (n > 1 && last == "")) { bad = 1 }
			else { $0 = substr($0, 1, pos - 1) to substr($0, pos + length(from)) }
		}
		{ print }
		END { exit (lines != 1 || bad) }' "$4" >"$5" || fail "alter: not 1 line $1 with $2"
}

# the numeral of n as the .mm0 writes it
num() { if (($1 == 0)); then printf mz; else printf '(Tb%d %s)' $(($1 % 2)) "$(num $(($1 / 2)))"; fi; }

hello_ast='mz lit_data quote_helloLets quote_helloBody quote_helloExit'
two_ast='mz quote_swapData quote_swapLets quote_swapBody quote_swapExit'

# M-hello.1's tree, staged for this run: its R0.2b and R0.2c files are work/'s, which ya-elab/base
# is transpiled from, and the generated .mm1 files are their generators' output
bash ya-elab/hello/stage.sh "$stage" >/dev/null
for f in $(cd "$stage" && find R0.2b R0.2c -name '*.mm1' | sort); do
	cmp -s "$stage/$f" "work/$f" || fail "stage: $f is not work/$f"
done
gen() { python3 -I -B -c 'import sys; sys.path.insert(0, sys.argv[1]); import importlib; print(getattr(importlib.import_module(sys.argv[2]), sys.argv[3])(), end="")' "$@"; }
gen work/R2.5.1/quote numbers generate >"$s/numbers.mm1"
cmp -s "$s/numbers.mm1" "$stage/R2.5.1/quote/numbers.mm1" || fail "stage: R2.5.1/quote/numbers.mm1 is not numbers.py's output"
cp "$stage/R3.3.1/writer/image.mm1" "$s/image.mm1"
(cd work/R3.3.1/writer && python3 -I -B gen_image.py "$s/image.mm1")
cmp -s "$s/image.mm1" "$stage/R3.3.1/writer/image.mm1" || fail "stage: R3.3.1/writer/image.mm1 is not gen_image.py's output"
gen work/R1.1.1 widths emit >"$s/widths.mm1"
cmp -s "$s/widths.mm1" "$stage/R1.1.1/widths.mm1" || fail "stage: R1.1.1/widths.mm1 is not widths.py's output"
# generators printing to stdout, run in their own directories
for x in "R2.1.1/fixture/fixture.mm1 generate.py" "R2.4.1/host/ground.mm1 ground.py" "R1.2.1/literals/sample.mm1 emit.py"; do
	read -r f py <<<"$x"
	(cd "work/$(dirname "$f")" && python3 -I -B "$py") >"$s/gen.mm1"
	cmp -s "$s/gen.mm1" "$stage/$f" || fail "stage: $f is not $py's output"
done
# tags.mm1 is staged with its imports rewritten by R2.3.2-hello's stage.py rule (canonical)
gen work/R1.1.1 tags generate >"$s/tags.mm1"
cmp -s <(grep -v '^import ' "$s/tags.mm1") <(grep -v '^import ' "$stage/R1.1.1/tags.mm1") || fail "stage: R1.1.1/tags.mm1 is not tags.py's output"
python3 -I -B -c '
import os, re, sys
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
spec = spec_from_file_location("stage", "work/R2.3.2-hello/stage.py")
stage = module_from_spec(spec)
spec.loader.exec_module(stage)
imports = lambda f, rule: [rule(stage.normalized(Path("R1.1.1") / i)) for i in re.findall(r"(?m)^import \"([^\"]+)\";", Path(f).read_text())]
gen, staged = imports(sys.argv[1], stage.canonical), imports(sys.argv[2], lambda p: p)
sys.exit(gen != staged or not gen)' "$s/tags.mm1" "$stage/R1.1.1/tags.mm1" || fail "stage: R1.1.1/tags.mm1 imports other files than tags.py's, as stage.py maps them"
echo "stage: $(find "$stage" -name '*.mm1' | wc -l) .mm1 files; R0.2b and R0.2c as in work/; numbers.mm1, image.mm1, widths.mm1, fixture.mm1, ground.mm1, sample.mm1 and tags.mm1 (imports as stage.py maps them) their generators' output"

# The transpiled files: remade byte for byte, with the committed counts
mkdir "$s/main"
ln -s "$PWD/ya-elab/core" "$PWD/ya-elab/mm0" "$PWD/ya-elab/out" "$s/main/"
ln -s "$stage" "$s/main/stage"
cp ya-elab/hello-images.scm "$s/main/"
timed "transpiler: the base" bash ya-elab/base/transpile.sh "$transpile" "$s/main/base" --report "$s/base.report"
diff -r -x '*.txt' -x '*.sh' ya-elab/base "$s/main/base" >&2 || fail "the transpiled base differs from ya-elab/base: regenerate it"
diff -u ya-elab/base/expect.txt "$s/base.report" >&2 || fail "the base's counts differ from ya-elab/base/expect.txt"
timed "transpiler: M-hello.1's tree (elaboration by mm0-rs included)" "$transpile" --root "$stage/M-hello.1/compose/twoVals.mm1" \
	--own "$stage" --out "$s/main/hello" --name hello --extern "$stage/R0.2b" "base R0.2b" --extern "$stage/R0.2c" "base R0.2c" \
	--report "$s/report.txt" --names "$s/names.txt"
cp ya-elab/hello/gen.scm "$s/main/hello/"
for d in "$s"/main/hello/*/; do
	diff -r "ya-elab/hello/$(basename "$d")" "$d" >&2 || fail "the transpiled files differ from ya-elab/hello: regenerate them"
done
[[ $(cd ya-elab/hello && find . -name '*.scm' ! -name gen.scm | sort) == $(cd "$s/main/hello" && find . -name '*.scm' ! -name gen.scm | sort) ]] ||
	fail "ya-elab/hello has transpiled files the tree does not"
echo "transpiler: $(grep -c '^file ' "$s/report.txt") files the same as ya-elab/hello, $(grep -c '^file ' "$s/base.report") the same as ya-elab/base; $(grep -c . "$s/names.txt") declarations in the closure"

# The exporter fix: an environment whose proof unfolds another def of the same name
code=0
timeout 60 "$rs" compile -q ya-elab/hello/repro/root.mm1 "$s/repro.mmu" >"$s/repro.log" 2>&1 || code=$?
[[ $code == 1 ]] && grep -q 'an unfolding of d does not match its definition' "$s/repro.log" ||
	fail "repro: mm0-rs exit $code, not the export error" "$(tail -3 "$s/repro.log")"
echo "repro: mm0-rs refuses the MMU export of a mismatched unfolding: exit 1, no panic or hang"

# images ARG ...: hello-images.scm run next to the staged tree, timed as $TL when it is set
# on a copy of the transpiled tree, prepared for the result cache unless $CACHE is empty
runs=0
images() {
	local pre=() d=$s/run$((++runs)) code=0 opts=()
	[[ -z ${TL:-} ]] || pre=(timed "$TL")
	cp -a "$s/main" "$d"
	if [[ -n $CACHE ]]; then
		bash ya-elab/cache.sh prepare "$lisp" "$d" "$CACHE" "$d/new" base hello -- "$@" >"$d/cache.out"
		opts=(--cache "$d/new")
	fi
	(cd "$d" && "${pre[@]}" "$lisp" hello-images.scm check "${opts[@]}" "$@") || code=$?
	return $code
}

# The generator and the elaboration of the whole closure
TL="ya-elab: the closure, the generator and its theorems, hello-images.scm --out${CACHE:+ on the cache}" images --out "$s/images.mmu" >"$s/images.out" ||
	fail "hello-images.scm:" "$(tail -5 "$s/images.out")"
grep "theorems elaborated" "$s/images.out" | cut -c1-200
[[ -z $CACHE ]] || cat "$s/run1/cache.out"
# the counts of a run with no cache: theorems from the cache count as elaborated
summary=$(grep "theorems elaborated" "$s/images.out" |
	perl -pe 's/: (\d+) theorems elaborated and replay-checked, (\d+) errors, (\d+) theorems from the cache/": " . ($1 + $3) . " theorems elaborated and replay-checked, $2 errors"/e')
# the same MMU with the cache and without (hello/mmu.sha256, made by a run with --cold)
(cd "$s" && sha256sum --quiet -c "$OLDPWD/ya-elab/hello/mmu.sha256") || fail "images.mmu differs from ya-elab/hello/mmu.sha256: $(cd "$s" && sha256sum images.mmu)"
echo "images.mmu: as ya-elab/hello/mmu.sha256 pins it"

# The verdict .mm0: M-hello.1's images.mm0 joined, its primitives the allowed ones
# joined in the run directory: mm0-rs join names each file by its path from there
(cd "$s" && "$rs" join stage/M-hello.1/compose/images.mm0 joined.mm0)
# pinned: the .mm0 files of the verdict as staged and the joined result (hello/verdict.sha256)
cp "$stage"/M-hello.1/compose/{images,helloVals,twoVals}.mm0 "$s/"
(cd "$s" && sha256sum --quiet -c "$OLDPWD/ya-elab/hello/verdict.sha256") || fail "verdict: the .mm0 files differ from ya-elab/hello/verdict.sha256"
echo "verdict: images.mm0, helloVals.mm0, twoVals.mm0 and the joined .mm0 as pinned"
"$lisp" ya-elab/hello-audit.scm "$s/joined.mm0" >"$s/joined.prims" || fail "audit:" "$(tail -3 "$s/joined.prims")"
diff -u ya-elab/hello/primitives.allow "$s/joined.prims" >&2 || fail "audit: the joined images.mm0 trusts other primitives"
"$lisp" ya-elab/hello-audit.scm third-party/mm0/examples/set.mm0 --without ax_ac >"$s/set.prims"
cmp -s ya-elab/hello/primitives.allow "$s/set.prims" || fail "audit: primitives.allow is not set.mm0's without ax_ac"
echo "audit: the joined images.mm0 trusts $(grep -c '^axiom' "$s/joined.prims") axioms and the sorts, terms and axiom defs of set.mm0 without ax_ac, no sorry"
# an axiom's text is unchanged when a def it is stated with is redefined: the defs are audited too
sed -e 's/^def wa (ph ps: wff): wff = \$ ~(ph -> ~ps) \$;$/def wa (ph ps: wff): wff = $ ~(ph -> ph) $;/' "$s/joined.mm0" >"$s/evil.mm0"
! cmp -s "$s/joined.mm0" "$s/evil.mm0" || fail "audit control: wa not found in the joined .mm0"
"$lisp" ya-elab/hello-audit.scm "$s/evil.mm0" >"$s/evil.prims" || fail "audit control:" "$(tail -3 "$s/evil.prims")"
! cmp -s ya-elab/hello/primitives.allow "$s/evil.prims" || fail "audit control: a redefined wa passes the audit"
echo "audit control: a .mm0 redefining wa is rejected by the audit"

code=0
judge "$s/images.mmu" "$s/joined.mm0" || code=$?
((code == 0)) || fail "images: judged $code" "$(tail -5 "$s/images.rs.log" "$s/images.c.log")"
# the entries of the main run, once its MMU passed the verdict
[[ -z $CACHE ]] || bash ya-elab/cache.sh publish "$s/run1/new" "$CACHE"
echo "images: mm0-rs converts our MMU (exit 0), mm0-c accepts it against the joined images.mm0 (exit 0)"

# The octets read back, compared and run
for x in "hello cp_helloCompile $hello_ast 68656c6c6f20776f726c640a 0" "two-writes cp_twoCompile $two_ast 68656164207461696c0a 1"; do
	read -r name thm a1 a2 a3 a4 a5 hex status <<<"$x"
	ast="$a1 $a2 $a3 $a4 $a5"
	"$lisp" ya-elab/hello-extract.scm "$s/joined.mm0" "$thm" "$ast" "$s/$name" >/dev/null || fail "extract $thm from the joined .mm0"
	cmp "$s/$name" "$out0/$name" || fail "$name: not $out0/$name"
	"$lisp" ya-elab/hello-extract.scm "$s/images.mmu" "$thm" "$ast" "$s/$name.ours" >/dev/null || fail "extract $thm from our MMU"
	cmp "$s/$name.ours" "$out0/$name" || fail "$name: our MMU's ELF is not $out0/$name"
	chmod +x "$s/$name"
	code=0
	"$s/$name" >"$s/$name.stdout" 2>"$s/$name.stderr" || code=$?
	[[ $code == "$status" && ! -s $s/$name.stderr && $(od -An -v -tx1 "$s/$name.stdout" | tr -d ' \n') == "$hex" ]] ||
		fail "$name: exit $code, stdout $(od -An -tx1 "$s/$name.stdout")"
	echo "$thm: $(stat -c %s "$s/$name") octets, read back from the joined .mm0 and from our MMU, = $out0/$name; it prints $hex and exits $status"
done

# Negative controls. A mutated generator: ya-elab rejects it; --negative-control still writes its
# output, failed theorems with the honest proofs, for mm0-rs and mm0-c to judge
for m in octet table swap; do
	code=0
	images --param $m --negative-control "$s/images.mmu" --out "$s/neg-$m.mmu" >"$s/neg-$m.out" || code=$?
	[[ $code == 1 && -s $s/neg-$m.mmu ]] || fail "mutation $m: ya-elab exit $code" "$(tail -3 "$s/neg-$m.out")"
	code=0
	judge "$s/neg-$m.mmu" "$s/joined.mm0" || code=$?
	case $code in
	2) echo "mutation $m: ya-elab rejects $(grep -c ': error' "$s/neg-$m.out") declarations; mm0-rs rejects: $(sed 's/\x1b\[[0-9;]*m//g' "$s/neg-$m.rs.log" | grep -m1 '^error' | cut -c1-110)" ;;
	1) echo "mutation $m: ya-elab rejects it; mm0-rs converts it, mm0-c rejects it" ;;
	*) fail "mutation $m: accepted by mm0-rs and mm0-c" ;;
	esac
done

# M-hello.1's controls on the joined .mm0, judged by mm0-c with our accepted MMB (alter.py, controls.json)
mkdir "$s/negative"
alter 'def cp_helloElf:' "(bytes_one $(num 10))" "(bytes_one $(num 11))" "$s/joined.mm0" "$s/negative/payload-hello.mm0" last
alter 'def cp_twoElf:' "(bytes_one $(num 32))" "(bytes_one $(num 33))" "$s/joined.mm0" "$s/negative/payload-two.mm0" last
alter 'theorem cp_helloCompile:' 'cp_ok cp_helloElf' 'cp_ok cp_twoElf' "$s/joined.mm0" "$s/negative/stale-endpoint.mm0"
alter 'theorem cp_helloCompile:' '= cp_ok cp_helloElf' '= cp_error' "$s/joined.mm0" "$s/negative/hello-compile-error.mm0"
alter 'theorem cp_helloImage:' '= cp_helloElf' '= cp_twoElf' "$s/joined.mm0" "$s/negative/hello-image-two.mm0"
alter 'theorem cp_twoCompile:' '= cp_ok cp_twoElf' '= cp_ok cp_helloElf' "$s/joined.mm0" "$s/negative/two-compile-hello.mm0"
for f in "$s"/negative/*.mm0; do
	code=0
	"$c" "$s/images.mmb" <"$f" >"${f%.mm0}.log" 2>&1 || code=$?
	[[ $code == 255 ]] || fail "$(basename "$f"): mm0-c exit $code"
	echo "control $(basename "$f" .mm0): rejected by mm0-c (exit 255)"
done

# The byte gate: the checked endpoint against a stale or altered file, or another AST
gate() { "$lisp" ya-elab/hello-extract.scm "$1" "$2" "$3" "$s/gate.bin" >/dev/null 2>&1 && cmp -s "$s/gate.bin" "$4"; }
expect_fail() {
	local label=$1
	shift
	if "$@"; then fail "not rejected: $label"; fi
	echo "byte gate: rejected: $label"
}
gate "$s/joined.mm0" cp_helloCompile "$hello_ast" "$out0/hello" || fail "byte gate: the checked endpoint"
cp "$s/hello" "$s/hello.flipped"
printf '\x00' | dd of="$s/hello.flipped" bs=1 seek=190 conv=notrunc status=none
expect_fail 'hello with a changed payload octet' gate "$s/joined.mm0" cp_helloCompile "$hello_ast" "$s/hello.flipped"
expect_fail 'two-writes against the hello endpoint' gate "$s/joined.mm0" cp_helloCompile "$hello_ast" "$out0/two-writes"
expect_fail 'the endpoint for another AST' gate "$s/joined.mm0" cp_helloCompile "$two_ast" "$out0/hello"
expect_fail 'altered cp_helloElf payload' gate "$s/negative/payload-hello.mm0" cp_helloCompile "$hello_ast" "$out0/hello"
expect_fail 'stale endpoint: cp_helloCompile naming cp_twoElf' gate "$s/negative/stale-endpoint.mm0" cp_helloCompile "$hello_ast" "$out0/hello"

# M-hello.1 for comparison: gen_images.py and mm0-rs compile of images.mm1 on the same staged tree
timed "M-hello.1: gen_images.py" python3 -I work/M-hello.1/gen_images.py "$s/images.py.mm1"
cmp -s "$s/images.py.mm1" "$stage/M-hello.1/compose/images.mm1" || fail "gen_images.py: not compose/images.mm1"
timed "M-hello.1: mm0-rs compile images.mm1 to MMU" "$rs" compile -q "$stage/M-hello.1/compose/images.mm1" "$s/rs.mmu" >/dev/null
timed "M-hello.1: mm0-rs compile images.mm1 to MMB" "$rs" compile -q "$stage/M-hello.1/compose/images.mm1" "$s/rs.mmb" >/dev/null
"$c" "$s/rs.mmb" <"$s/joined.mm0" || fail "mm0-c rejects mm0-rs's own MMB"
timed "ours: mm0-rs MMU to MMB" "$rs" compile -q "$s/images.mmu" "$s/images2.mmb" >/dev/null
timed "ours: mm0-c" "$c" "$s/images.mmb" <"$s/joined.mm0"
same=differs
cmp -s <(tr -s ' \n' '  ' <"$s/images.mmu") <(tr -s ' \n' '  ' <"$s/rs.mmu") && same="the same tokens as"
echo "sizes: our MMU $(stat -c %s "$s/images.mmu") B ($same mm0-rs's $(stat -c %s "$s/rs.mmu") B), our MMB $(stat -c %s "$s/images.mmb") B, mm0-rs's $(stat -c %s "$s/rs.mmb") B"

# Statements against mm0-rs's own elaboration of the same tree; counts against the expectation
"$lisp" ya-elab/mmu-compare.scm "$s/images.mmu" "$s/rs.mmu" "$s/names.txt" >"$s/compare.txt" ||
	fail "statements differ from mm0-rs's:" "$(grep differs "$s/compare.txt" | head -5)"
tail -1 "$s/compare.txt"
{
	cat "$s/report.txt"
	echo "$summary" | sed 's/; [0-9]* unification steps$//'
	grep '^statements ' "$s/compare.txt"
} >"$s/expect.txt"
diff -u ya-elab/hello/expect.txt "$s/expect.txt" >&2 || fail "counts differ from ya-elab/hello/expect.txt"
echo "counts: as ya-elab/hello/expect.txt: $(grep '^total' "$s/report.txt")"
cat "$s/times"
echo "time: $((SECONDS - start)) s"
echo OK
