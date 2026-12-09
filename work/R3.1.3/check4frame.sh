#!/usr/bin/env bash
# Isolated layout decision gate; no large native or frontend fixtures in this root
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 RUST_MIN_STACK=67108864
T=../../tools/bin
mkdir -p build logs
b=$(mktemp -d build/p4frame.XXXXXX)
exec > >(tee "logs/p4-frame-gate-${b##*.}.log") 2>&1
printf 'Frame replay: %s\n' "$b"
python3 -B test_stagebe.py
python3 -B stagebe.py p4frame
for f in backend/{frame,wr8}.mm1 p4frame.mm1; do
  if grep -nwE 'sorry|axiom|sort|term' "$f"; then exit 1; fi
  python3 -B mkmm0.py "$f" "$b/interface.mm0"
  cmp "$b/interface.mm0" "${f%1}0"
done
if grep -rnw sorry --include='*.mm1' stagebe; then exit 1; fi
"$T/mm0-rs" join p4frame.mm0 "$b/joined.mm0"
python3 -B controls4frame.py "$b"
for mode in normal stripped; do
  opts=(-W); [[ $mode == normal ]] || opts+=(-s)
  log="logs/p4-frame-${b##*.}-$mode.log"
  taskset -c 6 python3 -B rss.py "p4frame compile $mode" - "$T/mm0-rs" compile "${opts[@]}" p4frame.mm1 "$b/$mode.mmb" 2>&1 | tee "$log"
  if sed 's/\x1b\[[0-9;]*m//g' "$log" | grep -E '^(warning|error)|panicked'; then exit 1; fi
  python3 -B rss.py "p4frame mm0-c $mode" - "$T/mm0-c" "$b/$mode.mmb" < "$b/joined.mm0"
  for f in "$b"/negative-*.mm0; do
    rc=0; "$T/mm0-c" "$b/$mode.mmb" < "$f" > "${f%.mm0}-$mode.log" 2>&1 || rc=$?
    [[ $rc == 255 ]] || { echo "Expected rejection of $f ($mode), got $rc"; exit 1; }
    echo "Rejected ${f##*/} ($mode, exit 255)"
  done
done
printf 'Packed last-byte frame verified\n'
