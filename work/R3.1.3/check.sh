#!/usr/bin/env bash
# Replay R3.1.3-P1 from scratch; prints OK last
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
T=../../tools/bin
CPU=${MC_CPU:-6}
rm -rf build && mkdir -p build
# The R2.3.2b core, staged from pinned producer bytes, with irDefs/irCat/irTsem overridden by yair/
python3 -B stage.py
if grep -rnw 'sorry' --include='*.mm1' stage yair; then exit 1; fi
if grep -nE '^(axiom|term|sort) ' yair/*.mm1; then exit 1; fi
for f in yair/*.mm1; do python3 -B mkmm0.py "$f" "build/iface.mm0"; cmp -s build/iface.mm0 "${f%1}0" || { echo "stale interface ${f%1}0" >&2; exit 1; }; done
for mode in normal stripped; do
  opts=(-W); out=build/verified.mmb; [[ $mode == normal ]] || { opts+=(-s); out=build/verified.s.mmb; }
  python3 -B rss.py "compile $mode" "build/$mode.log" taskset -c "$CPU" "$T/mm0-rs" compile "${opts[@]}" yair/verified.mm1 "$out"
  if sed 's/\x1b\[[0-9;]*m//g' "build/$mode.log" | grep -E '^(warning|error)|panicked'; then exit 1; fi
done
"$T/mm0-rs" join yair/verified.mm0 build/verified.flat.mm0
# The R2.3.2b spec this extends, for the statement preservation gate
"$T/mm0-rs" join ../R2.3.2b/yair/verified.mm0 build/old.flat.mm0
for f in build/verified{,.s}.mmb; do python3 -B rss.py "mm0-c $(basename "$f")" - "$T/mm0-c" "$f" < build/verified.flat.mm0; done
python3 -B controls.py
for f in build/controls/*.flat.mm0; do
  name=$(basename "$f" .flat.mm0)
  if "$T/mm0-c" build/verified.mmb < "$f" > "build/controls/$name.log" 2>&1; then
    echo "Unexpectedly accepted: $name" >&2; exit 1
  else
    rc=$?
    test "$rc" = 255
    echo "Rejected $name (mm0-c exit $rc)"
  fi
done
sha256sum build/verified{.mmb,.s.mmb,.flat.mm0} > build/verified.sha256
# P2: R2.2-zf.1b and R3.1.2's frontend staged on this core, fe/ overrides and the byte templates, root p2.mm1
python3 -B stagefe.py
python3 -B asm.py fe/defs.mm1
own=(fe/*.mm1 p2.mm1)
if grep -nw 'sorry' "${own[@]}"; then exit 1; fi
if grep -nE '^(axiom|term|sort) ' "${own[@]}"; then exit 1; fi
for f in "${own[@]}"; do python3 -B mkmm0.py "$f" build/iface.mm0; cmp -s build/iface.mm0 "${f%1}0" || { echo "stale interface ${f%1}0" >&2; exit 1; }; done
for mode in normal stripped; do
  opts=(-W); out=build/p2.mmb; [[ $mode == normal ]] || { opts+=(-s); out=build/p2.s.mmb; }
  RUST_MIN_STACK=67108864 python3 -B rss.py "p2 compile $mode" "build/p2-$mode.log" taskset -c "$CPU" "$T/mm0-rs" compile "${opts[@]}" p2.mm1 "$out"
  if sed 's/\x1b\[[0-9;]*m//g' "build/p2-$mode.log" | grep -E '^(warning|error)|panicked'; then exit 1; fi
done
"$T/mm0-rs" join p2.mm0 build/p2.flat.mm0
for f in build/p2{,.s}.mmb; do python3 -B rss.py "mm0-c $(basename "$f")" - "$T/mm0-c" "$f" < build/p2.flat.mm0; done
python3 -B controls2.py
for f in build/controls2/*.flat.mm0; do
  name=$(basename "$f" .flat.mm0)
  for c in build/p2{,.s}.mmb; do
    if "$T/mm0-c" "$c" < "$f" > "build/controls2/$name.log" 2>&1; then
      echo "Unexpectedly accepted: $name ($c)" >&2; exit 1
    else
      rc=$?
      test "$rc" = 255
    fi
  done
  echo "Rejected $name (mm0-c exit 255, both certificates)"
done
sha256sum build/p2{.mmb,.s.mmb,.flat.mm0} > build/p2.sha256
printf 'OK\n'
