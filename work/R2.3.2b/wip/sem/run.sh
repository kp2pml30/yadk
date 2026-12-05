#!/usr/bin/env bash
# compile a wip file, show only diagnostic blocks that mention that file
cd /home/kp2pml30/work/personal/ya/yadk/.local/work/R2.3.2b
f=$1
../../tools/bin/mm0-rs compile -W "$f" 2>&1 | sed 's/\x1b\[[0-9;]*m//g' > wip/sem/last.log
awk -v f="$(basename $f)" '
  function flush() { if (blk != "" && index(blk, f) > 0) print blk; blk = "" }
  /^(error|warning|info)/ { flush(); inb = 1 }
  /^(elab|elabbed) / { flush(); inb = 0 }
  inb { blk = blk $0 "\n" }
  END { flush() }' wip/sem/last.log | head -${2:-80}
tail -1 wip/sem/last.log
