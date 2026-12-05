"""Emit compose/images.mm1: closed evaluation of `compile` on the R2.5.1 hello and two-writes quotes.

Reuses R3.3.1/hello/gen.py's evaluator (read in place, pinned in stage.sha256) on the instruction table of
R3.2.1's lowering instead of R3.3.1's hand-lowered literals: tags, values and flags come from the vals lemmas
about `lw_T`/`lw_V`/`lw_F`, the length from `lw_N`, the data is the quote's own octets.
Usage: python3 -I gen_images.py OUT.mm1
"""
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
spec = spec_from_file_location('r331_gen', HERE.parent / 'R3.3.1/hello/gen.py')
gen = module_from_spec(spec)
spec.loader.exec_module(gen)
num = gen.num

# name: (R3.3.1 fixture, quote prefix, data def, data length lemma, lemma prefix, ELF def, M-hello.0 file, size)
QUOTES = {
    'hello': ('hello', 'quote_hello', 'lit_data', 'lit_data_seq', 'cpH', 'cp_helloElf', 'hello', 196),
    'two': ('two', 'quote_swap', 'quote_swapData', 'quote_swapSeq', 'cpS', 'cp_twoElf', 'two-writes', 236),
}


class Lowered(gen.Fixture):
    """A fixture with its table read from R3.2.1's lowering of the quote"""

    def __init__(self, quote, ins, data):
        _, self.q, self.data_def, self.data_seq, self.pre, self.elf, _, _ = quote
        super().__init__('cpGen' + self.pre, ins, data)
        self.ast = f'{self.q}Lets {self.q}Body {self.q}Exit'
        self.lw_n = f'(lw_N {self.q}Body)'

    def d(self, x):
        return {'T': f'(lw_T {self.ast})', 'V': f'(lw_V {self.ast})', 'F': f'(lw_F {self.ast})', 'D': self.data_def}[x]

    @property
    def args(self):
        return f'{self.d("T")} {self.d("V")} {self.d("F")} {self.lw_n}'

    def seq(self, x):
        assert x == 'D'
        return self.data_seq

    def read(self, x, i):
        assert x in 'TVF' and 0 <= i < self.n
        return f'{self.pre}_{x}{i}'

    def off_n(self):
        return f'(Teqtr (wrHello_offEq {self.pre}_N) {self.off(self.n)})'

    @cache
    def rip(self):
        o = self.offs[-1]
        return gen.save(self.h('Rip'), f'wr_rip {self.d("T")} {self.lw_n} = {num(self.base)}',
                        f'(fxPlus mEqId (fxPlus mEqId {self.off_n()} {gen.plus(120, o)}) {gen.plus(0x400000, 120 + o)})')

    @cache
    def size_eq(self):
        o, m = self.offs[-1], len(self.data)
        inner = f'(fxPlus {self.off_n()} (x_seqLength {self.seq("D")}) {gen.plus(o, m)})'
        return gen.save(self.h('Size'), f'wr_size {self.d("T")} {self.lw_n} {self.d("D")} = {num(self.size)}',
                        f'(fxPlus mEqId {inner} {gen.plus(120, o + m)})')

    def image_proof(self):
        le = gen.le64_eq(self.size_eq(), self.size)
        header = f'(wrHello_catEq (wrHello_catEq mEqId mEqId {le}) mEqId (wrHello_catEq {le} mEqId mEqId))'
        code = f'(Teqtr (wrHello_codeEq {self.pre}_N) {self.code_eq(self.n)})'
        return f'(wrHello_catEq {header} mEqId (wrHello_catEq {code} {self.off_n()} mEqId))'


def main(out):
    defs, pubs = [], []
    for name, quote in QUOTES.items():
        ins, data = gen.FIXTURES[quote[0]]
        fx = Lowered(quote, ins, data)
        image = fx.image()
        octets = gen.octets(image)
        assert len(octets) == fx.size == quote[7]
        assert octets == (HERE.parent / 'M-hello.0/out' / quote[6]).read_bytes()
        ok = 'lw_helloOk' if name == 'hello' else 'lw_swapOk'
        defs += [f'--| The {fx.size} octets of the compiled {quote[6]} ELF',
                 f'def {fx.elf}: class = $ {gen.render(image)} $;']
        pubs += [f'--| Closed evaluation: lowering then writing the R2.5.1 {quote[6]} quote gives these {fx.size} octets',
                 f"pub theorem cp_{name}Image: $ lw_image {fx.data_def} {fx.ast} = {fx.elf} $ = '{fx.image_proof()};",
                 f'--| `compile {name}AST = Ok literalELF`',
                 f"pub theorem cp_{name}Compile: $ cp_compile mz {fx.data_def} {fx.ast} = cp_ok {fx.elf} $ =",
                 f"  '(mpbir cp_okIff @ iani {ok} @ Teqcom cp_{name}Image);"]
    text = [f'import "{name}Vals.mm1";' for name in QUOTES] + [''] + defs + gen.lines + pubs
    Path(out).write_text('\n'.join(text) + '\n')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(f'usage: {sys.argv[0]} OUT.mm1')
    main(sys.argv[1])
