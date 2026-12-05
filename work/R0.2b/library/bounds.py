"""Extend ordinal/ordgen.Emit's shared proof DAG with strict remainder bounds."""
import argparse
import csv
import os
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent / 'word/ordinal'))
from ordgen import Emit, app, bits, nest, use


def add_bound_basis(e, directory):
    prefix = os.path.relpath(HERE / 'order', directory)
    e.s.insert(0, f'import "{prefix}.mm0";')
    e.p.insert(0, f'import "{prefix}.mm1";')
    for i in range(e.w + 1):
        keep, enter = ('ordKeep', 'ordEnter') if not i else (
            f'(Lsyl bk{i-1} bk{i-1})', f'(Lsyl bk{i-1} be{i-1})')
        for label, rel, proof in [('bk', 'ec.', keep), ('be', '=', enter)]:
            e.p.append(f"theorem {label}{i} (r: set) (x: class): "
                       f"$ r {rel} x -> r ec. w{i} x $ = '{proof};")


def add_bound(e, label, remainder):
    modulus = 1 << e.w
    if not 0 <= remainder < modulus:
        raise ValueError(f'{remainder} is not below {modulus}')
    rbits, gbits = bits(remainder), bits(modulus - remainder)
    result = nest([f'w{i}' for i in rbits], 'mz')
    acc = f'be{gbits[-1]}'
    for i in reversed(gbits[:-1]):
        acc = f'(Lsyl bk{i} {acc})'
    eq = use(e.add(gbits, rbits), 'mz')
    stmt = (f'theorem {label} {{r: set}} (m: set): '
            f'$ (r = {result} /\\ m = w{e.w} mz) -> r es. m $')
    # Explicit middle class keeps elaboration independent of the size of r.
    middle = nest([f'w{i}' for i in gbits], result)
    t = f'(! ordTransport r m ${middle}$ $w{e.w} mz$ {eq})'
    e.s.append(stmt + ';')
    e.p.append('pub ' + stmt + f" = '(imp @ Lsyl {t} {acc});")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('out', type=Path)
    parser.add_argument('--width', type=int, default=64)
    parser.add_argument('values', type=int, nargs='*')
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True)
    e = Emit(args.out, args.width)
    e.base()
    add_bound_basis(e, args.out)
    if args.values:
        values = args.values
    elif args.width == 64:
        with (HERE.parent / 'word/ordinal/operands.tsv').open() as f:
            values = [int(row[col], 16) for row in csv.DictReader(f, delimiter='\t')
                      for col in ('add_r', 'mul_r')]
        values += [0, 1, (1 << 64) - 1]
    else:
        values = list(range(1 << args.width))
    for i, r in enumerate(dict.fromkeys(values)):
        add_bound(e, f'ordBound{i}', r)
    for ext, source in [('mm0', e.s), ('mm1', e.p)]:
        (args.out / f'b.{ext}').write_text('\n'.join(source) + '\n')


if __name__ == '__main__':
    main()
