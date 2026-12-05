#!/usr/bin/env bash
# Replay R3.1.1 from scratch; prints OK last
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
T=../../tools/bin
mkdir -p build
b=$(mktemp -d "$PWD/build/replay.XXXXXX")
trap 'rm -rf -- "$b"' EXIT
echo "Fresh output directory: $b"
# One staged tree: producer bytes pinned, R0.2b byte-identical, imports rewritten to one copy of each producer
rm -rf stage
python3 -B stage.py stage
# Template bodies equal their named SSA forms
python3 -B asm.py fe/defs.mm1
echo "Templates: fe/defs.mm1 bodies equal asm.py output"
if grep -rnw -e sorry -e axiom --include='*.mm1' fe r311.mm1 | grep -v 'Stub.mm1:'; then exit 1; fi
mods=(defs sim xprog vocab accept valid xcompile xblocks xworld kit runKit runA runB runC runD run xfacts xsim)
for m in "${mods[@]}"; do
  python3 ../R2.3/mkmm0.py "fe/$m.mm1" "$b/$m.mm0"
  cmp "fe/$m.mm0" "$b/$m.mm0"
done
python3 ../R2.3/mkmm0.py r311.mm1 "$b/r311.mm0"
cmp r311.mm0 "$b/r311.mm0"
echo "Interfaces: $((${#mods[@]} + 1)) .mm0 files equal their regenerated .mm1 interface"
for mode in normal stripped; do
  opts=(-W); [[ $mode == normal ]] || opts+=(-s)
  start=$EPOCHREALTIME
  "$T/mm0-rs" compile "${opts[@]}" r311.mm1 "$b/$mode.mmb" > "$b/$mode.log" 2>&1
  end=$EPOCHREALTIME
  if grep -E 'warning|error' "$b/$mode.log"; then exit 1; fi
  awk -v m="$mode" -v n="$(stat -c %s "$b/$mode.mmb")" -v s="$start" -v e="$end" 'BEGIN { printf "%s: %d bytes, compile %.3f s\n", m, n, e - s }'
done
"$T/mm0-rs" join r311.mm0 "$b/joined.mm0"
for mode in normal stripped; do
  start=$EPOCHREALTIME
  "$T/mm0-c" "$b/$mode.mmb" < "$b/joined.mm0"
  end=$EPOCHREALTIME
  awk -v m="$mode" -v s="$start" -v e="$end" 'BEGIN { printf "mm0-c %s: %.1f ms\n", m, (e - s) * 1000 }'
done
echo "Stock mm0-c: normal and stripped accepted; joined $(wc -l < "$b/joined.mm0") lines / $(stat -c %s "$b/joined.mm0") bytes"
python3 -B gate.py "$b"
cp "$b"/{joined.mm0,normal.mmb,stripped.mmb} build/
echo 'Certificates: build/{joined.mm0,normal.mmb,stripped.mmb}'
echo OK
