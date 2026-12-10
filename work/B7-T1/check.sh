#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
[[ ${MC_CPU:-8} == 8 ]]
taskset -pc 8 $$ >/dev/null
mkdir -p build logs
exec 8>logs/compile.lock
flock 8
python3 -B stage.py
if grep -rnw --include='*.mm1' --include='*.mm0' sorry stage *.mm[01]; then exit 1; fi
for f in *.mm1; do
  python3 -B ../R3.1.3/mkmm0.py "$f" build/interface.mm0
  cmp "${f%1}0" build/interface.mm0
done
T=../../tools/bin
for mode in normal stripped; do
  opts=(-W); [[ $mode == normal ]] || opts+=(-s)
  python3 -B ../R3.1.3/rss.py "compile $mode" - "$T/mm0-rs" compile "${opts[@]}" t1.mm1 "build/$mode.mmb" 2>&1 | tee "logs/$mode.log" | tail -3
done
"$T/mm0-rs" join t1.mm0 build/t1.flat.mm0
for mode in normal stripped; do
  python3 -B ../R3.1.3/rss.py "stock $mode" - "$T/mm0-c" "build/$mode.mmb" < build/t1.flat.mm0
done
python3 -B controls.py
sha256sum build/{normal.mmb,stripped.mmb,t1.flat.mm0}
echo OK
