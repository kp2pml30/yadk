"""Specialize the legacy backend rows to the packed compiler's operand types and relocated addresses."""
from pathlib import Path
import re
import sys

source = Path('stagebe/R3.2.3/bk/defs.mm0').read_text()
rows = {name: text for text, name in re.findall(r'^(def (bk_\w+)\b[^;]*;)', source, re.M)}
rename = dict.fromkeys('arg ca xa ta cv enc idx size mcode jcode dcell endOk grpOk blockOk midOk'.split())
rename = {f'bk_{key}': f'p4c_{key}' for key in rename}
rename.update(bk_opOk='p4c_oldOp', bk_effOk='p4c_oldEff', bk_ins='p4c_oldIns', bk_src='p4c_src', bk_DV='p4c_DV')
old = r'\b(bk_(?:nt|th|te|tc|tix|ncell|dk|dp)) D\b'


def row(name):
    text = re.sub(r'\bbk_\w+\b', lambda m: rename.get(m[0], m[0]), rows['bk_' + name])
    text = re.sub(old, r'\1 (p4_old D)', text)
    return text.replace('bk_dataOk L D', 'bk_dataOk L (p4_old D)')


sections = {
    'accept': ('import "layout.mm1";', ['opOk', 'effOk', 'endOk']),
    'source': ('import "extra.mm1";', ['grpOk', 'blockOk', 'src']),
    'reloc': ('import "encode.mm1";', ['mcode', 'jcode', 'ins', 'dcell', 'DV']),
}
if __name__ == '__main__':
    header, names = sections[sys.argv[1]]
    Path(sys.argv[2]).write_text(header + '\n\n' + '\n\n'.join(row(name) for name in names) + '\n')
