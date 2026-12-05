"""Emit the fixture octet trees and their sequence certificates using R1.2.1."""
import argparse
import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(root.parent / 'R1.2.1/literals'))
from emit import balanced, num, term, Proofs


def heap(name):
    source = (root.parent / 'M-hello.0/fixtures' / name).read_text()
    return bytes.fromhex(re.search(r'^memory \w+ = \[([^]]+)\]$', source, re.M)[1])


def generate(spec):
    swap = heap('two-writes.yair')
    trees = {key: balanced(data) for key, data in (
        ('hello', heap('hello.yair')), ('head', swap[5:]), ('tail', swap[:5]))}
    ext = 'mm0' if spec else 'mm1'
    print(f'import "../stage/R1.2.1/bytes/closure.{ext}";')
    if not spec:
        print('import "../stage/R1.2.1/literals/helpers.mm1";')
    for n in (5, 12):
        print(f'def img_{n}: class = $ {num(n)} $;')
    for key, tree in trees.items():
        print(f'def img_{key}: class = $ {term(tree)} $;')
    cert = Proofs('imgLit')
    for key, tree in trees.items():
        stmt = f'theorem img_{key}Seq: $ bytes_seq img_{key} img_{len(tree.data)} $'
        if spec:
            print(f'{stmt};')
        else:
            body = cert.sequence(tree)
            print(*cert.lines, sep='\n')
            cert.lines.clear()
            print(f"pub {stmt} = '{body};")
    if not spec:
        for n in (5, 10, 12):
            proof = cert.less(n, 256)
            nat = cert.guard(n)
            print(*cert.lines, sep='\n')
            cert.lines.clear()
            print(f"theorem imgNat{n}: $ pNat {num(n)} $ = '{nat};")
            print(f"theorem imgLt{n}: $ paLT {num(n)} word_mod8 $ = '{proof};")
        print(f"theorem imgSum: $ pAdd img_5 img_5 = {num(10)} $ = '{cert.plus(5,5)};")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--spec', action='store_true')
    generate(parser.parse_args().spec)
