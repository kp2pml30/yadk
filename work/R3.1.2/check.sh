#!/usr/bin/env bash
# Replay R3.1.2 from scratch; prints OK last (or FAIL naming the temporary axioms that remain)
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
# Own modules of the final graph and of r311.mm1 (`f(1)` milestone on an explicit instance world); sorry is never
# allowed, axioms are listed and fail the replay at the end
mapfile -t own < <({ python3 -B gate.py --closure r312.mm1; python3 -B gate.py --closure r311.mm1; } | sort -u)
if grep -nw sorry "${own[@]}"; then exit 1; fi
tmp=$(grep -nw '^axiom' "${own[@]}" || true)
[[ -z $tmp ]] || { echo "Temporary axioms in the graph:"; echo "$tmp"; }
# Interfaces: every own .mm0 is the regenerated public interface of its .mm1
changed=0
for f in "${own[@]}"; do
  m=${f%.mm1}.mm0
  python3 -B gate.py --iface "$f" "$b/iface.mm0"
  if ! cmp -s "$m" "$b/iface.mm0" 2>/dev/null; then cp "$b/iface.mm0" "$m"; changed=$((changed + 1)); echo "regenerated $m"; fi
done
echo "Interfaces: ${#own[@]} .mm0 files equal their .mm1 interface ($changed regenerated now)"
for mode in normal stripped; do
  opts=(-W); [[ $mode == normal ]] || opts+=(-s)
  start=$EPOCHREALTIME
  taskset -c "${MC_CPU:-0}" "$T/mm0-rs" compile "${opts[@]}" r312.mm1 "$b/$mode.mmb" > "$b/$mode.log" 2>&1
  end=$EPOCHREALTIME
  if grep -E 'warning|error|panicked' "$b/$mode.log"; then exit 1; fi
  awk -v m="$mode" -v n="$(stat -c %s "$b/$mode.mmb")" -v s="$start" -v e="$end" 'BEGIN { printf "%s: %d bytes, compile %.3f s\n", m, n, e - s }'
done
start=$EPOCHREALTIME
taskset -c "${MC_CPU:-0}" "$T/mm0-rs" compile -W r311.mm1 "$b/r311.mmb" > "$b/r311.log" 2>&1
end=$EPOCHREALTIME
if grep -E 'warning|error|panicked' "$b/r311.log"; then exit 1; fi
awk -v s="$start" -v e="$end" 'BEGIN { printf "r311.mm1 (f(1) milestone, instance world): compile %.3f s\n", e - s }'
"$T/mm0-rs" join r312.mm0 "$b/joined.mm0"
for mode in normal stripped; do
  start=$EPOCHREALTIME
  "$T/mm0-c" "$b/$mode.mmb" < "$b/joined.mm0"
  end=$EPOCHREALTIME
  awk -v m="$mode" -v s="$start" -v e="$end" 'BEGIN { printf "mm0-c %s: %.1f ms\n", m, (e - s) * 1000 }'
done
echo "Stock mm0-c: normal and stripped accepted; joined $(wc -l < "$b/joined.mm0") lines / $(stat -c %s "$b/joined.mm0") bytes"
# Semantic control: R3.1.1's `eq` / `eqz` template (64-bit boolean 1) breaks the template lemma of the general proof
mkdir -p "$b/rev"
cp -r fe fg stage "$b/rev/"
python3 -B - "$b/rev/fe/defs.mm1" <<'EOF'
import sys
p = sys.argv[1]; s = open(p).read()
for t in ('fe_tEq', 'fe_tEqz'):
    old = f'ws_tE64) ({t} u100000000' if t == 'fe_tEq' else f'ws_tZ64) ({t} u100000000'
    assert s.count(old) == 1, old
    s = s.replace(old, old.replace('u100000000', 'c1'))
open(p, 'w').write(s)
EOF
if taskset -c "${MC_CPU:-0}" "$T/mm0-rs" compile -W "$b/rev/fg/run2.mm1" "$b/rev.mmb" > "$b/rev.log" 2>&1 &&
  ! grep -q 'error' "$b/rev.log"; then
  echo 'control eq64_reverted: NOT rejected'; exit 1
fi
echo "control eq64_reverted: fg/run2.mm1 fails to compile with R3.1.1's eq/eqz templates" \
  "($(sed 's/\x1b\[[0-9;]*m//g' "$b/rev.log" | grep -c '^error') errors)"
rc=0; python3 -B gate.py "$b" || rc=$?
cp "$b"/{joined.mm0,normal.mmb,stripped.mmb} build/
echo 'Certificates: build/{joined.mm0,normal.mmb,stripped.mmb}'
if [[ -n $tmp || $rc != 0 ]]; then echo "FAIL: temporary axioms remain (see above)"; exit 1; fi
echo OK
