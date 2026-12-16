"""R3.4b's joined audit (TASK.controls "audit" "joined", run by ya-elab/corpus/check.sh): its public theorems are in
JOINED. Usage: python3 -IB audit.py JOINED OWNER"""
from pathlib import Path
import re
import sys

THEOREMS = '''bk_term bkt_termOf bkt_stepJmp r34b_range r34b_terminates r34b_terminatesE r34x_trap r34x_ret r34x_call
r34x_deny r34b_exitHalts r34b_mustRun r34b_mustBit r34b_mustEvery r34b_mustBound r34b_mustIff r34b_noNewLoop
r34b_noNewLoopE'''.split()

joined = Path(sys.argv[1]).read_text()
missing = [t for t in THEOREMS if not re.search(rf'(?m)^theorem {t}\b', joined)]
if missing:
    sys.exit(f'missing theorems: {" ".join(missing)}')
print(f'{len(THEOREMS)} public theorems present')
