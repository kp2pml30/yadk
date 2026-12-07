#!/bin/sh
set -eu
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864
tools=../../../tools/bin
sha256sum -c examples.sha256
"$tools/mm0-rs" join examples.mm0 joined.mm0
for mode in normal stripped; do
  set --
  if [ "$mode" = stripped ]; then set -- -s; fi
  "$tools/mm0-rs" compile -W "$@" examples.mm1 "$mode.mmb"
  "$tools/mm0-c" "$mode.mmb" < joined.mm0
done
awk '/sys_write1 s h z n s lit_hdr u1/ {sub(/bytes_slice lit_hdr mz u1/, "bytes_slice lit_hdr u1 u1"); n++} {print} END {if (n != 1) exit 1}' joined.mm0 > wrong-offset.mm0
rc=0
"$tools/mm0-c" stripped.mmb < wrong-offset.mm0 > wrong-offset.log 2>&1 || rc=$?
[ "$rc" -eq 255 ]
printf '%s\n' 'Both certificates verified; short write from wrong offset rejected'
