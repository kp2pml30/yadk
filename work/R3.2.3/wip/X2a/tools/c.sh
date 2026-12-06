#!/usr/bin/env bash
# Compile R3.2.3/x/xiImg with the X2a overlay on CPU 9; print errors of xiImg only, count the others
cd "$(dirname "$0")/../../.."
start=$(date +%s)
MC_CPU=9 OVERLAY=wip/X2a ./mc.sh x/xiImg > /dev/null 2>&1; rc=$?
log=logs/last.X2a.x_xiImg.log
sed 's/\x1b\[[0-9;]*m//g' "$log" > wip/X2a/tools/log.txt
python3 -I - wip/X2a/tools/log.txt <<'PY'
import sys,re
t=open(sys.argv[1]).read().split('\n')
blocks=[];cur=[]
for l in t:
    if re.match(r'^(error|warning)',l) or 'panic' in l:
        if cur: blocks.append(cur)
        cur=[l]
    elif cur: cur.append(l)
if cur: blocks.append(cur)
other=0;shown=0
for b in blocks:
    loc=[l for l in b if '-->' in l]
    if loc and 'xiImg' not in loc[0]: other+=1; continue
    if shown<6: print('\n'.join(b[:40])); shown+=1
print('other-file diagnostics:',other)
PY
tail -1 wip/X2a/tools/log.txt
echo "rc=$rc time=$(( $(date +%s) - start ))s"
exit $rc
