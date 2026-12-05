#!/usr/bin/env bash
# Replay R2.2-zf.1a from scratch; prints OK last
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
T=../../tools/bin
mkdir -p build
b=$(mktemp -d "$PWD/build/replay.XXXXXX")
trap 'rm -rf -- "$b"' EXIT
echo "Fresh output directory: $b"
python3 words/numbers.py > "$b/numbers.mm1"
cmp words/numbers.mm1 "$b/numbers.mm1"
mods=(seq/core seq/basic seq/ops seq/all2 words/numbers words/arith words/le words/mem zf1a)
for m in "${mods[@]}"; do
  python3 ../R2.3/mkmm0.py "$m.mm1" "$b/${m//\//_}.mm0"
  cmp "$m.mm0" "$b/${m//\//_}.mm0"
done
echo "Interfaces: ${#mods[@]} .mm0 files equal their regenerated .mm1 interface"
for mode in normal stripped; do
  opts=(-W); [[ $mode == normal ]] || opts+=(-s)
  start=$EPOCHREALTIME
  "$T/mm0-rs" compile "${opts[@]}" zf1a.mm1 "$b/$mode.mmb" > "$b/$mode.log" 2>&1
  end=$EPOCHREALTIME
  if grep -E 'warning|error' "$b/$mode.log"; then exit 1; fi
  awk -v m="$mode" -v n="$(stat -c %s "$b/$mode.mmb")" -v s="$start" -v e="$end" 'BEGIN { printf "%s: %d bytes, compile %.3f s\n", m, n, e - s }'
done
"$T/mm0-rs" join zf1a.mm0 "$b/joined.mm0"
for mode in normal stripped; do "$T/mm0-c" "$b/$mode.mmb" < "$b/joined.mm0"; done
echo "Stock mm0-c: normal and stripped accepted; joined $(wc -l < "$b/joined.mm0") lines / $(stat -c %s "$b/joined.mm0") bytes"
python3 gate.py "$b"
cp "$b"/{joined.mm0,normal.mmb,stripped.mmb} build/
echo 'Certificates: build/{joined.mm0,normal.mmb,stripped.mmb}'
echo OK
