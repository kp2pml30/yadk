"""R3.2.3's joined audit (TASK.controls "audit" "joined", run by ya-elab/corpus/check.sh): the a64 model's compare
slots, absent from fe_xProg's images, run on the machine (gen/test_ltu.py: 49 ELFs), and the octets of xc_elf8 and
xc_elf7 in JOINED are the reference emitter's images of fe_xProg.
Usage: python3 -IB audit.py JOINED OWNER"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'gen'))
sys.path.insert(0, str(HERE.parent / 'R3.2.2'))
import emit  # noqa: E402
import extract  # noqa: E402
import test_ltu  # noqa: E402
import xprog  # noqa: E402

test_ltu.main()
sys.setrecursionlimit(100000)
octets = extract.Expander(extract.statements(Path(sys.argv[1]).read_text()))
for budget in (8, 7):
    image, _ = emit.image(xprog.blocks(), {h: h for h in range(9)}, budget)
    if octets.named(f'xc_elf{budget}') != image:
        sys.exit(f'xc_elf{budget}: its octets are not the reference emitter\'s image')
    print(f'xc_elf{budget}: {len(image)} octets, the reference emitter\'s image')
