#!/bin/sh
set -eu
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864
tools=../../../tools/bin
sha256sum -c sets.mm0.sha256
"$tools/mm0-rs" join sets.mm0 joined.mm0
for mode in normal stripped; do
  set --
  if [ "$mode" = stripped ]; then set -- -s; fi
  "$tools/mm0-rs" compile -W "$@" sets.mm1 "$mode.mmb"
  "$tools/mm0-c" "$mode.mmb" < joined.mm0
done
awk '/^theorem bytes_materialize / {sub(/s = B/, "s = N"); n++} {print} END {if (n != 1) exit 1}' joined.mm0 > changed.mm0
rc=0
"$tools/mm0-c" stripped.mmb < changed.mm0 > changed.log 2>&1 || rc=$?
[ "$rc" -eq 255 ]
printf '%s\n' 'Both certificates verified; changed materialization target rejected'
