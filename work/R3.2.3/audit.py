"""R3.2.3's joined audit (TASK.controls "audit" "joined", run by ya-elab/corpus/check.sh): the a64 model's compare
slots, absent from fe_xProg's images, run on the machine (gen/test_ltu.py: 49 ELFs).
Usage: python3 -IB audit.py JOINED OWNER"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / 'gen'))
import test_ltu  # noqa: E402

test_ltu.main()
