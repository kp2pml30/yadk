#!/usr/bin/env bash
# Default: ya-prove. With --test, the E8.7 gate: the hello compiler's theorems (M-hello.1's images)
# made by a ya-lisp generator (work/M-hello.1/compose/images.scm) and elaborated by ya-elab on
# work/'s committed libraries from the axioms up; mm0-c judges the output against M-hello.1's own
# images.mm0, joined by ya-elab/mm0-join.scm.
# - the libraries: ya-elab's and the committed ones images reaches, in 1 tree
# - mm0-rs's MMU export fails with an error, not a panic or a hang, on hello/repro
# - the generator and the elaboration of the whole closure: hello-images.scm --out, on the result
#   cache (none with --cold), the MMB pinned in hello/mmb.sha256 either way, without its index and
#   with it (not with YA_MMB=mm0-rs, whose index is another); the
#   count of ya-elab as hello/expect.txt
# - the primitives of the joined images.mm0: those of hello/primitives.allow (set.mm0 without ax_ac)
# - mm0-c (exit 0) accepts the MMB against the joined images.mm0; it is written by ya-elab, or with
#   YA_MMB=ours or mm0-rs converted (exit 0) from its MMU (proof-gate.sh)
# - the MMU, which the ELFs and the mutations below need: made besides when the MMB is written
#   directly, and then mm0-rs's stripped MMB of it is the pinned one
# - the ELFs read back from the joined .mm0 and from our MMU equal work/M-hello.0/out; they run
# - negative controls: 3 mutated generators, M-hello.1's altered payloads, stale endpoint and
#   statement controls, the byte gate's stale and other-AST cases
# - sizes and times
set -euo pipefail
cd "$(dirname "$0")/../.."
source ya-elab/proof-gate.sh
proof_options "$@"
((${#rest[@]} == 0)) || { echo 'usage: hello/check.sh [--test] [--cold]' >&2; exit 2; }
if [[ -z $test_mode ]]; then
	prove=$(proof_command)
	exec "$prove" work/M-hello.1/compose/images.scm work/M-hello.1/compose/images.mm0 --allow ya-elab/hello/primitives.allow "${cold[@]}"
fi
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash ya-elab/hello/check.sh "$@"
fi

[[ -e third-party/mm0/examples/set.mm0 && -e tools/bin/mm0-c ]] || bash tools/link.sh
bash tools/pins.sh
lisp=$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab
# mm0-rs on 1 CPU: on more it can hang in a race (DECISIONS.md), and a hang fails after 20 min
rs=(timeout 1200 taskset -c 0 "$(readlink -e tools/bin/mm0-rs)")
c=$(readlink -e tools/bin/mm0-c)
time=${TIME:-/run/current-system/sw/bin/time}
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
out0=work/M-hello.0/out
# --cold: no result cache
CACHE=${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}
((${#cold[@]} == 0)) || CACHE=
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

# Run against the tracked proof and model files
mkdir -p "$s/main" "$s/tree"
git ls-files -z work | tar --null -T - -cf - | tar -C "$s/tree" -xf -
ln -s "$PWD/ya-elab/core" "$PWD/ya-elab/mm0" "$PWD/ya-elab/out" "$s/main/"
ln -s "$s/tree/work" "$s/work"
cp ya-elab/hello-images.scm "$s/main/"
bash ya-elab/libraries.sh "$s/tree/work" "$s/main" --root "M-hello.1 compose images" >"$s/dirs" ||
	fail "the committed libraries images reaches"
mapfile -t dirs <"$s/dirs"
echo "libraries: $(cd "$s/main" && find "${dirs[@]}" -name '*.scm' | wc -l) committed files of ${dirs[*]}"

# The exporter fix: an environment whose proof unfolds another def of the same name
code=0
timeout 60 "${rs[@]}" compile -q ya-elab/hello/repro/root.mm1 "$s/repro.mmu" >"$s/repro.log" 2>&1 || code=$?
[[ $code == 1 ]] && grep -q 'an unfolding of d does not match its definition' "$s/repro.log" ||
	fail "repro: mm0-rs exit $code, not the export error" "$(tail -3 "$s/repro.log")"
echo "repro: mm0-rs refuses the MMU export of a mismatched unfolding: exit 1, no panic or hang"

images() {
	local pre=() opts=()
	[[ -z ${TL:-} ]] || pre=(timed "$TL")
	[[ -z $CACHE ]] || opts=(--cache "$CACHE")
	(cd "$s/main" && "${pre[@]}" "$lisp" hello-images.scm check "${opts[@]}" "$@")
}

# The generator and the elaboration of the whole closure
TL="ya-elab: the closure, the generator and its theorems, hello-images.scm --out${CACHE:+ on the cache}" images --out "$s/images.$out_format" >"$s/images.out" ||
	fail "hello-images.scm:" "$(tail -5 "$s/images.out")"
grep "theorems elaborated" "$s/images.out" | cut -c1-200
if [[ -n $CACHE ]]; then
	grep '^cache:' "$s/images.out"
fi
# the counts of a run with no cache: theorems from the cache count as elaborated
summary=$(grep "theorems elaborated" "$s/images.out" |
	perl -pe 's/: (\d+) theorems elaborated and replay-checked, (\d+) errors, (\d+) theorems from the cache/": " . ($1 + $3) . " theorems elaborated and replay-checked, $2 errors"/e')

# The verdict .mm0: M-hello.1's images.mm0 joined, its primitives the allowed ones
# joined from its directory, each file named by its path from there
"$lisp" ya-elab/mm0-join.scm "$s/tree/work/M-hello.1/compose/images.mm0" "$s/joined.mm0" || fail "verdict: the .mm0 join failed"
# pinned: the .mm0 files of the verdict as committed and the joined result (hello/verdict.sha256)
cp "$s/tree/work"/M-hello.1/compose/{images,helloVals,twoVals}.mm0 "$s/"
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
TL="ours: $YA_MMB MMU to MMB" judge "$s/images" "$s/joined.mm0" || code=$?
((code == 0)) || fail "images: judged $code" "$(tail -5 "$s/images.rs.log" "$s/images.c.log")"
echo "images: mm0-c accepts our MMB, $mmb_origin, against the joined images.mm0 (exit 0)"

strip_mmb "$s/images" || fail 'images: our MMB cannot be stripped'
[[ -z $CACHE ]] || same_again "$s/images" images || fail "the warm ${out_format^^} differs"
pinned "$s" ya-elab/hello/mmb.sha256 images.stripped.mmb images.mmb || fail 'images: our MMB is not as pinned'
echo "images: our MMB as ya-elab/hello/mmb.sha256 pins it"
if [[ $out_format == mmb ]]; then
	images --out "$s/images.mmu" >"$s/mmu.out" || fail "hello-images.scm, to MMU:" "$(tail -5 "$s/mmu.out")"
	compare_stripped_mmb "$s/images.mmu" "$s/images.stripped.mmb" || fail "images: our MMU is not the judged MMB's"
	echo "images: mm0-rs makes the same stripped MMB of our MMU"
fi
[[ $YA_MMB != ours ]] || compare_stripped_mmb "$s/images.mmu" || fail "images: our stripped MMB is not mm0-rs's"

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

lap
# Negative controls. A mutated generator: ya-elab rejects it; --negative-control still writes its
# output, failed theorems with the honest proofs, for mm0-rs and mm0-c to judge
for m in octet table swap; do
	code=0
	images --param $m --negative-control "$s/images.mmu" --out "$s/neg-$m.mmu" >"$s/neg-$m.out" || code=$?
	[[ $code == 1 && -s $s/neg-$m.mmu ]] || fail "mutation $m: ya-elab exit $code" "$(tail -3 "$s/neg-$m.out")"
	code=0
	out_format=mmu judge "$s/neg-$m" "$s/joined.mm0" || code=$?
	case ${YA_MMB/direct/mm0-rs}:$m in
	ours:octet) expected='cp_helloImage: wrong unfolding of cp_helloElf' ;;
	ours:swap) expected='at cp_helloCompile: unify failure at term' ;;
	ours:table) expected='wrHello_cpGencpHMov0: not a theorem: wrHello_lt5_184' ;;
	mm0-rs:octet) expected='while adding cp_helloImage: at cp_helloElf: Subproof None failed to prove what it should' ;;
	mm0-rs:swap) expected='while adding cp_helloCompile: Theorem proved one thing but the signature claims something else' ;;
	mm0-rs:table) expected='expecting theorem' ;;
	esac
	if [[ $YA_MMB == ours && $m == swap ]]; then
		log=$s/neg-$m.c.log
		[[ $code == 1 && $judge_status == 255 ]] && grep -Fq -- "$expected" "$log" || fail "mutation $m: expected mm0-c rejection: $expected (judge $code)"
	else
		log=$s/neg-$m.rs.log
		[[ $code == 2 && $judge_status == 1 ]] && grep -Fq -- "$expected" "$log" || fail "mutation $m: expected converter rejection: $expected (judge $code)" "$(tail -5 "$log")"
	fi
	echo "mutation $m: rejected: $expected"
	lap "negative proof" "$s/neg-$m.out"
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

lap "negative statement"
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

lap "byte gate"
# Sizes and times of the checkers; the count against the expectation
timed "ours: mm0-c" "$c" "$s/images.mmb" <"$s/joined.mm0"
echo "sizes: our MMU $(stat -c %s "$s/images.mmu") B, our MMB $(stat -c %s "$s/images.mmb") B"
echo "$summary" | sed 's/; [0-9]* unification steps$//' >"$s/expect.txt"
diff -u ya-elab/hello/expect.txt "$s/expect.txt" >&2 || fail "counts differ from ya-elab/hello/expect.txt"
echo "counts: as ya-elab/hello/expect.txt"
cat "$s/times"
laps controls
laps_total
echo "time: $((SECONDS - start)) s"
echo OK
