"""Cold rebuild named files; compare each flattened public basis to the source allowlist."""
import argparse
import hashlib
import re
import subprocess
from pathlib import Path

WORK = Path(__file__).resolve().parent
BIN = WORK.parents[1] / 'tools/bin'
DEFAULT = ['pairs/injective', 'library/finite', 'library/fold', 'byte-lists/lists',
           'machine/uniform', 'machine/nat-100000000000/concrete', 'word/packed/pack']


def basis(src):
    # The C parser validates the grammar; here match complete declaration tokens,
    # not source lines. In particular a math block may itself contain `;`.
    tokens = re.findall(r'--[^\n]*|\$[^$]*\$|"[^"\n]*"|[A-Za-z0-9_]+|[^\s]', src)
    result, stmt = [], []
    for token in tokens:
        if token.startswith('--'):
            continue
        if token != ';':
            stmt.append(token)
            continue
        if not stmt:
            raise ValueError('empty declaration')
        keywords = [t for t in stmt if t not in ('strict', 'provable', 'free', 'pure')]
        if keywords[0] in ('sort', 'term', 'axiom'):
            result.append(tuple(stmt))
        elif keywords[0] == 'def' and '=' not in stmt:
            raise ValueError('unexpected opaque definition: ' + stmt[1])
        elif keywords[0] not in ('def', 'theorem', 'delimiter', 'notation', 'coercion', 'infixl', 'infixr', 'prefix'):
            raise ValueError(f'unexpected declaration: {stmt[:3]}')
        stmt = []
    if stmt:
        raise ValueError('unterminated declaration')
    return result


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('dest', type=Path)
    ap.add_argument('stems', nargs='*', default=DEFAULT)
    args = ap.parse_args()
    args.dest.mkdir(exist_ok=False)
    template = (WORK / 'basis/set.mm0').read_bytes()
    if hashlib.sha256(template).hexdigest() != '6e3b4ac3ed4bc001d685803ade2546c0c318c33e6e96bef456ffe20a18bc4e19':
        raise ValueError('source basis hash mismatch')
    for key in args.stems:
        stem = WORK / key
        cert, spec = [args.dest / (key.replace('/', '-') + suffix) for suffix in ['.mmb', '.mm0']]
        subprocess.run([BIN / 'mm0-rs', 'join', stem.with_suffix('.mm0'), spec], check=True)
        if basis(template.decode()) != basis(spec.read_text()):
            raise ValueError(f'{stem}: primitive/axiom allowlist mismatch')
        subprocess.run([BIN / 'mm0-rs', 'compile', '-W', '-s', stem.with_suffix('.mm1'), cert], check=True)
        with spec.open('rb') as stream:
            subprocess.run([BIN / 'mm0-c', cert], stdin=stream, check=True)
        print(key, cert.stat().st_size, 'accepted', sep='\t', flush=True)


if __name__ == '__main__':
    main()
