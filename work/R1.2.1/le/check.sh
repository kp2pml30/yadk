#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
T=../../../tools/bin
mkdir -p build
D=$(mktemp -d build/replay.XXXXXX)
python3 numbers.py > "$D/numbers.mm1"
cmp numbers.mm1 "$D/numbers.mm1"
for m in le example; do
  "$T/mm0-rs" join "$m.mm0" "$D/$m.flat.mm0"
  for f in normal stripped; do
    flags=(-W)
    if [[ $f == stripped ]]; then flags+=(-s); fi
    "$T/mm0-rs" compile "${flags[@]}" "$m.mm1" "$D/$m.$f.mmb" > "$D/$m.$f.log" 2>&1
    "$T/mm0-c" "$D/$m.$f.mmb" < "$D/$m.flat.mm0"
  done
done
python3 audit.py "$D"
for f in normal stripped; do
  if "$T/mm0-c" "$D/example.$f.mmb" < "$D/swapped.mm0" > "$D/swapped.$f.log" 2>&1; then
    echo 'Bad endianness accepted' >&2; exit 1
  fi
done
wc -c "$D"/{le,example}.{flat.mm0,normal.mmb,stripped.mmb}
printf 'Rejected swapped bytes (normal and stripped); logs: %s\nOK\n' "$D"
