#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
for t in x_movValue x_movFrame x_writeBytes x_writeRegs x_writeFrame x_writeFull x_writeShort x_writeError x_exitBit x_faultNotExit x_movPreserves x_writePreserves; do
  if ! test -f host.mm0 || ! awk -v t="$t" '$1=="theorem" && $2==t {ok=1} END{exit !ok}' host.mm0; then echo "Missing host theorem: $t"; exit 1; fi
done
awk '/^def x_writeStep/ && /sys_response B \(x_reg R x_rdx\) Z D/{ok=1} END {if(!ok)print "Missing upstream response on real register count";exit !ok}' host.mm0
