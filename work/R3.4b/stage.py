"""Stage C's proof closure with the same path canonicalization and pin format as R3.4a."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOTS = ('R3.4a/deep', 'R3.4a/deepP', 'R3.4a/dataD', 'R3.1.2/fg/progCong', 'R3.1.2/fg/bnd', 'R3.1.2/fg/layN',
         'R3.2.3/a64/model', 'R3.4a/a64fwdCong', 'R3.4a/a64fwdWrite', 'R3.4a/a64fwdBank', 'R3.4a/a64fwdRun', 'R3.4a/wrOk',
         'R3.1.2/fg/term', 'R3.4a/r34', 'R3.4a/fixL')

if __name__ == '__main__':
    sys.dont_write_bytecode = True
    spec = spec_from_file_location('r34_stage', HERE.parent / 'R3.4a/stage.py')
    stage = module_from_spec(spec)
    spec.loader.exec_module(stage)
    stage.HERE = HERE
    stage.ROOTS = ROOTS
    stage.TASKS = stage.TASKS | {'R3.4a'}
    stage.main()
