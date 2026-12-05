#!/usr/bin/env bash
# compile $1, show only diagnostics located in files matching $2 (default: basename of $1)
cd /home/kp2pml30/work/personal/ya/yadk/.local/work/R2.3.2b
f=$1; pat=${2:-$(basename "$f")}
out=wip/valid/$(basename "$f" .mm1).log
../../tools/bin/mm0-rs compile -W "$f" build/v_$(basename "$f" .mm1).mmb > "$out" 2>&1
sed 's/\x1b\[[0-9;]*m//g' "$out" | awk -v pat="$pat" '
/^(error|warning|info)/ {if (blk!="" && keep) printf "%s", blk; blk=$0 "\n"; keep=0; next}
/^elab/ {next}
{blk=blk $0 "\n"; if ($0 ~ "-->" && index($0, pat)) keep=1}
END {if (keep) printf "%s", blk}' | grep -v "^ *$" | head -${3:-60}
sed 's/\x1b\[[0-9;]*m//g' "$out" | tail -1
