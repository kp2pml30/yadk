"""Check the frozen trust base and reject four well-typed interface mutations."""
from pathlib import Path
import re
import subprocess

flat = Path('build/t1.flat.mm0').read_text()
basis = Path('../../third-party/mm0/examples/set.mm0').read_text()
for kind in ('axiom', 'term', r'(?:strict |pure )?(?:provable )?sort'):
    def declarations(text):
        return [' '.join(s.split()) for s in re.findall(rf'(?m)^{kind}\s+[^;]*;', re.sub(r'--[^\n]*', '', text))]
    expected = [s for s in declarations(basis) if not s.startswith('axiom ax_ac ')]
    if expected != declarations(flat) or (kind == 'axiom' and len(expected) != 23):
        raise ValueError(f'changed {kind} declarations')
print('Frozen sorts, terms and 23 axioms match set.mm0 minus ax_ac')
for label, name, replacements in [
    ('zero-request', 'b7_zeroSnapshot', [('sys_writeEvent c1 b7_bytesA', 'sys_writeEvent c1 (bytes_one (ms b7_A))')]),
    ('extra-event', 'b7_twoNotOne', [('~ b7_single f t', 'b7_single f t')]),
    ('swapped-segments', 'b7_twoHeads', [('b7_append p u t', 'b7_append q u t'), ('b7_append q v u', 'b7_append p v u')]),
    ('errno-delivery', 'b7_eintrReply', [('sys_eintr bytes_empty', 'sys_eintr b7_bytesA')]),
]:
    match, = re.finditer(rf'(?m)^theorem {name}\b[^;]*;', flat)
    text = match[0]
    for old, new in replacements:
        if text.count(old) != 1:
            raise ValueError(f'{name}: missing or ambiguous mutation target {old}')
        text = text.replace(old, new)
    for mode in ('normal', 'stripped'):
        r = subprocess.run(['../../tools/bin/mm0-c', f'build/{mode}.mmb'], input=flat[:match.start()] + text + flat[match.end():],
                           text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        Path(f'logs/{label}-{mode}.log').write_text(r.stdout)
        if r.returncode != 255:
            raise ValueError(f'{label}: {mode} returned {r.returncode}')
    print(f'{label}: rejected by both certificates (255)')
