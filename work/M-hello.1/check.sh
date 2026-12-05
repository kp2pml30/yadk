#!/usr/bin/env bash
# Fresh replay of M-hello.1: stage, regenerate, compile, join, audit, stock mm0-c, controls, materialize, run
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
T=$(realpath ../../tools/bin)
mkdir -p build
b=$(realpath "$(mktemp -d build/replay.XXXXXX)")
printf 'Fresh replay: %s\n' "$b"
python3 -I stage.py "$b/work"
shopt -s globstar nullglob
libs=("$b"/work/R0.2b/**/*.mm{0,1}); ((${#libs[@]} > 0))
for src in "${libs[@]}"; do cmp "$src" "../R0.2b/${src#"$b/work/R0.2b/"}"; done
printf '%s R0.2b files byte-identical to the single library copy\n' "${#libs[@]}"
if grep -nwE 'sorry|axiom' compose/*.mm1; then echo 'Unfinished proof or extra axiom'; exit 1; fi

# Generated and public files reproduce from their sources
python3 -I gen_images.py "$b/images.mm1"
cmp compose/images.mm1 "$b/images.mm1"
for f in compose/*.mm1; do
  python3 -I ../R2.3/mkmm0.py "$f" "$b/gen.mm0"
  sed -i '/^import "\.\.\/\.\.\/R3\.3\.1\/hello\/lemmas\.mm0";$/d' "$b/gen.mm0"
  cmp "${f%.mm1}.mm0" "$b/gen.mm0"
done
echo 'images.mm1 and the public .mm0 interfaces match their sources'

w=$b/work/M-hello.1
mkdir -p "$w/compose"
cp compose/*.mm1 compose/*.mm0 "$w/compose/"
for flavor in normal stripped; do
  opts=(-W); [[ $flavor == normal ]] || opts+=(-s)
  /run/current-system/sw/bin/time -f "compile $flavor: %e s, %M KiB" \
    "$T/mm0-rs" compile "${opts[@]}" "$w/compose/m1.mm1" "$b/$flavor.mmb" > "$b/$flavor.compile.log" 2>&1 ||
    { printf 'Compile failed: %s\n' "$b/$flavor.compile.log"; grep -v '^elab' "$b/$flavor.compile.log" | tail -20; exit 1; }
  grep -v '^elab' "$b/$flavor.compile.log" | tail -1
done
"$T/mm0-rs" join "$w/compose/m1.mm0" "$b/joined.mm0"
python3 -I ../R3.2.1/audit.py "$b"
for flavor in normal stripped; do
  /run/current-system/sw/bin/time -f "mm0-c $flavor: %e s, %M KiB" "$T/mm0-c" "$b/$flavor.mmb" < "$b/joined.mm0"
done

# Altered payloads: one octet of each literal ELF def changed
python3 -I alter.py "$b/joined.mm0" "$b/negative"
for f in "$b"/negative/*.mm0; do
  for flavor in normal stripped; do
    rc=0; "$T/mm0-c" "$b/$flavor.mmb" < "$f" > "${f%.mm0}.$flavor.log" 2>&1 || rc=$?
    [[ $rc == 255 ]] || { printf 'Unexpected checker exit %s: %s (%s)\n' "$rc" "$f" "$flavor"; exit 1; }
  done
  printf 'Rejected %s (exit 255, both flavors)\n' "${f##*/}"
done

# Materialize the named octets from the checked joined spec, compare with M-hello.0, run
x=$b/run; mkdir "$x"
python3 -I extract.py "$b/joined.mm0" --def img_hello "$x/img_hello"
[[ $(od -An -v -tx1 "$x/img_hello" | tr -d ' \n') == 68656c6c6f20776f726c640a ]]
echo 'img_hello (cp_helloRuns, cp_helloFull) is 68 65 6c 6c 6f 20 77 6f 72 6c 64 0a'
run() { # name theorem ast expected-stdout-hex expected-exit
  local n=$1 e=$x/$1
  python3 -I extract.py "$b/joined.mm0" "$2" "$3" "$e"
  cmp "$e" "../M-hello.0/out/$n"
  chmod +x "$e"
  local rc=0; "$e" > "$e.stdout" 2> "$e.stderr" || rc=$?
  [[ $rc == "$5" && ! -s $e.stderr ]] || { printf '%s: exit %s, stderr %s\n' "$n" "$rc" "$(wc -c < "$e.stderr")"; exit 1; }
  printf '%s' "$4" | xxd -r -p > "$e.expected"
  cmp "$e.stdout" "$e.expected"
  printf '%s: %s octets = M-hello.0/out/%s, stdout %s, exit %s\n' "$2" "$(wc -c < "$e")" "$n" "$4" "$rc"
}
run hello cp_helloCompile 'mz lit_data quote_helloLets quote_helloBody quote_helloExit' 68656c6c6f20776f726c640a 0
run two-writes cp_twoCompile 'mz quote_swapData quote_swapLets quote_swapBody quote_swapExit' 68656164207461696c0a 1

# The byte gate rejects a stale or altered endpoint
H='mz lit_data quote_helloLets quote_helloBody quote_helloExit'
S='mz quote_swapData quote_swapLets quote_swapBody quote_swapExit'
gate() { python3 -I extract.py "$1" "$2" "$3" "$x/gate.bin" && cmp "$x/gate.bin" "$4"; }
expect_fail() { local label=$1; shift; if "$@" > /dev/null 2>&1; then echo "Not rejected: $label"; exit 1; fi; echo "Rejected: $label"; }
gate "$b/joined.mm0" cp_helloCompile "$H" ../M-hello.0/out/hello > /dev/null
cp "$x/hello" "$x/hello.flipped"; printf '\x00' | dd of="$x/hello.flipped" bs=1 seek=190 conv=notrunc status=none
expect_fail 'hello with a changed payload octet vs the checked endpoint' gate "$b/joined.mm0" cp_helloCompile "$H" "$x/hello.flipped"
expect_fail 'two-writes file vs the hello endpoint' gate "$b/joined.mm0" cp_helloCompile "$H" ../M-hello.0/out/two-writes
expect_fail 'altered cp_helloElf payload (byte gate)' gate "$b/negative/payload-hello.mm0" cp_helloCompile "$H" ../M-hello.0/out/hello
expect_fail 'altered cp_twoElf payload (byte gate)' gate "$b/negative/payload-two.mm0" cp_twoCompile "$S" ../M-hello.0/out/two-writes
expect_fail 'stale endpoint: cp_helloCompile naming cp_twoElf' gate "$b/negative/stale-endpoint.mm0" cp_helloCompile "$H" ../M-hello.0/out/hello
expect_fail 'endpoint for another AST' gate "$b/joined.mm0" cp_helloCompile "$S" ../M-hello.0/out/hello
wc -c "$b"/{normal.mmb,stripped.mmb,joined.mm0}
echo OK
