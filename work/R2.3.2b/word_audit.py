import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
MM0 = ROOT.parent.parent / 'third-party/mm0/mm0-c'
MM0_RS = ROOT.parent.parent / 'tools/bin/mm0-rs'


def build_verifier(out):
    for source in MM0.glob('*.c'):
        shutil.copy(source, out)
    shutil.copy(ROOT / 'word_audit.h', out)
    source = out / 'verifier.c'
    text = source.read_text()
    for anchor, hook in (
        ('u8* g_ucmd;', '#include "word_audit.h"'),
        ('u8* stmt = &file[p->p_proof];', 'audit_init(p);'),
        ('ENSURE("Unfold: not a definition", (t->sort & 0x80) != 0);', 'audit_unfold(p->termid);'),
        ('parse_until(CMD_END);', 'printf("word audit OK: %u theorems/axioms, %u Unfold, %u interface exceptions\\n", g_num_thms, audit_total, audit_allowed);'),
    ):
        if text.count(anchor) != 1:
            raise RuntimeError(f'unsupported verifier; missing unique hook: {anchor}')
        text = text.replace(anchor, f'{anchor}\n{hook}')
    source.write_text(text)
    exe = out / 'word_audit'
    subprocess.run(['cc', '-O2', '-DNO_PARSER', out / 'main.c', '-o', exe], check=True)
    return exe


def main():
    parser = argparse.ArgumentParser(description='Audit indexed MMB Unfold operations; MM1 inputs are freshly strictly compiled')
    parser.add_argument('files', nargs='+', type=Path)
    args = parser.parse_args()
    build = ROOT / 'build/word_audit'
    build.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=build) as tmp:
        out = Path(tmp)
        exe = build_verifier(out)
        for path in args.files:
            print(f'word audit: {path}', flush=True)
            if path.suffix == '.mm1':
                mmb = out / 'proof.mmb'
                compiled = subprocess.run([MM0_RS, 'compile', '-W', path, mmb])
                if compiled.returncode:
                    return compiled.returncode
            elif path.suffix == '.mmb':
                mmb = path
            else:
                parser.error(f'expected MM1 or indexed MMB: {path}')
            code = subprocess.run([exe, mmb], check=False).returncode
            if code:
                return code
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
