#!/usr/bin/env bash
# Replay R2.2-zf.3 (zf.2a semantics plus sound/: preservation, progress, type safety) from scratch; prints OK last
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
T=../../tools/bin
mkdir -p build
b=$(mktemp -d "$PWD/build/replay.XXXXXX")
trap 'rm -rf -- "$b"' EXIT
echo "Fresh output directory: $b"
sha256sum -c --quiet source.sha256
echo "Imported sources: $(wc -l < source.sha256) files equal their pinned sha256"
python3 tests/numbers.py > "$b/numbers.mm1"
cmp tests/numbers.mm1 "$b/numbers.mm1"
mods=(core/pair core/list core/cong core/syntax data/data control/ctrl run/step path/path run/host run/bridge example/program
  example/states example/trace tests/numbers tests/tests tests/control validation/validation validation/example validation/dead
  run/milestone grow/tests grow/program grow/trace grow/valid cycle/laps cycle/program cycle/trace cycle/valid multi/unit
  multi/program multi/trace multi/valid zf2a sound/defs sound/vals sound/nat sound/code sound/ctx sound/help sound/arith
  sound/calls sound/branch sound/blocks sound/safety zf3)
for m in "${mods[@]}"; do
  python3 mkmm0.py "$m.mm1" "$b/${m//\//_}.mm0"
  cmp "$m.mm0" "$b/${m//\//_}.mm0"
done
echo "Interfaces: ${#mods[@]} .mm0 files equal their regenerated .mm1 interface"
for mode in normal stripped; do
  opts=(-W); [[ $mode == normal ]] || opts+=(-s)
  start=$EPOCHREALTIME
  # One CPU, so a one-thread pool: parallel import merges in mm0-rs race (panic "not frozen" or a hang)
  timeout 300 taskset -c 0 "$T/mm0-rs" compile "${opts[@]}" zf3.mm1 "$b/$mode.mmb" > "$b/$mode.log" 2>&1
  end=$EPOCHREALTIME
  if grep -E 'warning|error|sorry|panicked' "$b/$mode.log"; then exit 1; fi
  awk -v m="$mode" -v n="$(stat -c %s "$b/$mode.mmb")" -v s="$start" -v e="$end" 'BEGIN { printf "%s: %d bytes, compile %.3f s\n", m, n, e - s }'
done
"$T/mm0-rs" join zf3.mm0 "$b/joined.mm0"
for mode in normal stripped; do
  start=$EPOCHREALTIME
  "$T/mm0-c" "$b/$mode.mmb" < "$b/joined.mm0"
  end=$EPOCHREALTIME
  awk -v m="$mode" -v s="$start" -v e="$end" 'BEGIN { printf "mm0-c %s: %.1f ms\n", m, (e - s) * 1000 }'
done
echo "Stock mm0-c: normal and stripped accepted; joined $(wc -l < "$b/joined.mm0") lines / $(stat -c %s "$b/joined.mm0") bytes"
python3 gate.py "$b"
cp "$b"/{joined.mm0,normal.mmb,stripped.mmb} build/
echo 'Certificates: build/{joined.mm0,normal.mmb,stripped.mmb}'
echo OK
