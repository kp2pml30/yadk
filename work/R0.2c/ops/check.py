"""Regenerate the MM0 interface, then check its proof and the joined spec."""
from pathlib import Path
import re
import subprocess
import sys

work = Path(__file__).resolve().parent
bin_dir = work.parents[2] / 'tools/bin'
name = sys.argv[1] if len(sys.argv) > 1 else 'ops'
source = (work/f'{name}.mm1').read_text()
spec = []
for item in source.split(';'):
    item = item.strip()
    if item.startswith('import '):
        spec.append(item.replace('.mm1', '.mm0'))
    elif item.startswith('def '):
        spec.append(item)
    elif item.startswith('pub theorem '):
        spec.append(re.sub(r'\$\s*=.*$', '$', item[4:], flags=re.S).strip())
(work/f'{name}.mm0').write_text(';\n'.join(spec) + ';\n')
for cmd in [('mm0-rs', 'compile', '-W', '-s', f'{name}.mm1', f'{name}.mmb'), ('mm0-rs', 'join', f'{name}.mm0', f'{name}.flat.mm0')]:
    subprocess.run([bin_dir/cmd[0], *cmd[1:]], cwd=work, check=True)
with (work/f'{name}.flat.mm0').open() as f:
    subprocess.run([bin_dir/'mm0-c', f'{name}.mmb'], stdin=f, cwd=work, check=True)
