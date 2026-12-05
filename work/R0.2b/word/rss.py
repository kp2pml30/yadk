"""Peak RSS of individual parser-enabled checker processes, measured by Linux wait4."""
import os
import sys
from pathlib import Path
from bench import C


def measure(d):
    print('case\tpeak_KiB_1\tpeak_KiB_2\tpeak_KiB_3')
    for case in sorted(d.glob('*/flat.mm0')):
        binary=case.parent/'circuit.mmb'; values=[]
        for _ in range(3):
            pid=os.posix_spawn(str(C),[str(C),str(binary)],os.environ,file_actions=[(os.POSIX_SPAWN_OPEN,0,str(case),os.O_RDONLY,0)])
            _,status,ru=os.wait4(pid,0); assert os.waitstatus_to_exitcode(status)==0; values.append(ru.ru_maxrss)
        print(case.parent.name,*values,sep='\t')


if __name__=='__main__': measure(Path(sys.argv[1]))
