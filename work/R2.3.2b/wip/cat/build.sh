#!/usr/bin/env bash
# assemble and compile the wip module; show only real errors outside irData
cd /home/kp2pml30/work/personal/ya/yadk/.local/work/R2.3.2b
cat wip/cat/head.mm1 wip/cat/lisp.mm1 wip/cat/ty.mm1 $( [ -f wip/cat/sem.mm1 ] && echo wip/cat/sem.mm1 ) $( [ -f wip/cat/gate.mm1 ] && echo wip/cat/gate.mm1 ) > wip/cat/t.mm1
../../tools/bin/mm0-rs compile -W wip/cat/t.mm1 2>&1 | sed 's/\x1b\[[0-9;]*m//g' > wip/cat/full.log
grep -v "^elab" wip/cat/full.log | awk '/^(error|warning: theorem)/ && !/^error: \|-/{p=1} /^error: \|-/{p=0} /^warning: Unused/{p=0} p' | grep -v "irData.mm1" > wip/cat/log.txt
grep -c "^error" wip/cat/log.txt; grep "warning: theorem" wip/cat/full.log | grep -v "ir_pair\|ir_eq\|ir_empty\|IsSet\|ir_pairOpC"
