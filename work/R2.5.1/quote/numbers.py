"""Emit `numbers.mm1`: numeral facts and the two-writes octet literal, via the R1.2.1 proof emitter."""
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'R1.2.1/literals'))
from emit import Proofs, balanced, num, term

WORD = 2**64
FIXTURES = HERE.parents[1] / 'M-hello.0/fixtures'


def heap(name):
    source = (FIXTURES / name).read_text()
    return bytes.fromhex(re.search(r'^memory \w+ = \[([^]]+)\]$', source, re.M)[1].replace(' ', ''))


def generate():
    e = Proofs('quoteN')
    out = ['import "lemmas.mm1";']
    facts = []

    def fact(name, stmt, body):
        facts.append(f"theorem {name}: $ {stmt} $ = '{body};")

    def less(a, b, name, rhs=None):
        fact(name, f'paLT {num(a)} {rhs or num(b)}', e.less(a, b))

    def plus(a, b, name):
        fact(name, f'pAdd {num(a)} {num(b)} = {num(a + b)}', e.plus(a, b))

    less(1, 64, 'quote_lt1w64')
    less(1, 2, 'quote_lt1w2')
    less(0, 1, 'quote_lt0w1')
    less(0, 2, 'quote_lt0w2')
    less(1, 32, 'quote_lt1w32')
    less(32, 64, 'quote_lt32w64')
    for n in (2, 5, 10, 12, 13, 32, 64):
        fact(f'quote_nat{n}', f'pNat {num(n)}', e.guard(n))
    for n in (5, 10, 12, 13):
        less(n, WORD, f'quote_word{n}', 'word_mod64')
    less(12, 13, 'quote_lt12w13')
    less(5, 12, 'quote_lt5w12')
    less(5, 10, 'quote_lt5w10')
    plus(0, 12, 'quote_add0w12')
    plus(0, 13, 'quote_add0w13')
    plus(0, 5, 'quote_add0w5')
    plus(5, 5, 'quote_add5w5')
    swap = balanced(heap('two-writes.yair'))
    # hello.yair's memory is R1.2.1's `lit_data`, used directly
    sample = (HERE.parent / 'stage/R1.2.1/literals/sample.mm0').read_text()
    assert f'def lit_data: class = $ {term(balanced(heap("hello.yair")))} $;' in sample
    out.append(f'def quote_swapData: class = $ {term(swap)} $;')
    seq = e.sequence(swap)
    out += e.lines
    out += facts
    out.append(f"theorem quote_swapSeq: $ bytes_seq quote_swapData {num(len(swap.data))} $ = '{seq};")
    return '\n'.join(out) + '\n'


if __name__ == '__main__':
    print(generate(), end='')
