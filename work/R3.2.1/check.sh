#!/usr/bin/env bash
# Fresh replay of R3.2.1: stage producers, regenerate interfaces, compile, join, audit, stock mm0-c, controls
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
if grep -nwE 'sorry|axiom' lower/*.mm1 r321.mm1; then echo 'Unfinished proof or extra axiom'; exit 1; fi
mkdir -p "$b/work/R3.2.1/lower"
cp lower/*.mm1 lower/*.mm0 "$b/work/R3.2.1/lower/"; cp r321.mm1 r321.mm0 "$b/work/R3.2.1/"
for f in lower/*.mm1; do
  python3 -I ../R2.3/mkmm0.py "$f" "$b/gen.mm0"
  cmp "${f%.mm1}.mm0" "$b/gen.mm0"
done
echo 'Public .mm0 interfaces match their .mm1 sources'
w=$b/work/R3.2.1
for flavor in normal stripped; do
  opts=(-W); [[ $flavor == normal ]] || opts+=(-s)
  "$T/mm0-rs" compile "${opts[@]}" "$w/r321.mm1" "$b/$flavor.mmb" > "$b/$flavor.compile.log" 2>&1 ||
    { printf 'Compile failed: %s\n' "$b/$flavor.compile.log"; grep -v '^elab' "$b/$flavor.compile.log" | tail -20; exit 1; }
done
"$T/mm0-rs" join "$w/r321.mm0" "$b/joined.mm0"
python3 audit.py "$b"
for flavor in normal stripped; do
  /run/current-system/sw/bin/time -f "mm0-c $flavor: %e s, %M KiB" "$T/mm0-c" "$b/$flavor.mmb" < "$b/joined.mm0"
done
for f in "$b"/negative/*.mm0; do
  for flavor in normal stripped; do
    rc=0; "$T/mm0-c" "$b/$flavor.mmb" < "$f" > "${f%.mm0}.$flavor.log" 2>&1 || rc=$?
    [[ $rc == 255 ]] || { printf 'Unexpected checker exit %s: %s (%s)\n' "$rc" "$f" "$flavor"; exit 1; }
  done
  printf 'Rejected %s (exit 255, both flavors)\n' "${f##*/}"
done
wc -c "$b"/{normal.mmb,stripped.mmb,joined.mm0}
echo OK
