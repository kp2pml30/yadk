#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864
T=../../../tools/bin
for m in rem laws; do
  "$T/mm0-rs" compile -W -s "$m.mm1" "$m.mmb" > "$m.compile.log" 2>&1 || { tail -60 "$m.compile.log"; exit 1; }
  "$T/mm0-rs" join "$m.mm0" "$m.flat.mm0"
  "$T/mm0-c" "$m.mmb" < "$m.flat.mm0"
done
printf 'OK\n'
