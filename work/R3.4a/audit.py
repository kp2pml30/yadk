"""R3.4a's joined audit (TASK.controls "audit" "joined", run by ya-elab/corpus/check.sh): its public theorems are in
JOINED. Usage: python3 -IB audit.py JOINED OWNER"""
from pathlib import Path
import re
import sys

THEOREMS = '''r34_halt r34_sep r34_prog r34_lookup r34_templateOk r34_srcOk r34_tOkCall r34_tOkBr0 r34_dataOk r34_start
r34_deep r34_room r34_progV r34_simGen r34_declsOk r34_arity r34_src r34_okI r34_wr r34_accept r34_immsValid r34e_fin
r34e_one r34_expNat r34_acceptR r34_refines r34_e2e
r34f_listing r34f_total r34f_cellCount r34f_inputs r34f_accept r34f_state r34f_trap r34f_headline
a64f_store64 a64f_move a64f_load a64f_store a64f_bankSet a64f_advance r34fr_write r34fr_read r34fr_run r34fr_headAt
r34fr_closed'''.split()

joined = Path(sys.argv[1]).read_text()
missing = [t for t in THEOREMS if not re.search(rf'(?m)^theorem {t}\b', joined)]
if missing:
    sys.exit(f'missing theorems: {" ".join(missing)}')
print(f'{len(THEOREMS)} public theorems present')
