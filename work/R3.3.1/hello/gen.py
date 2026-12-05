"""Emit hello.mm0/hello.mm1: closed evaluation of the logical ELF writer on two hand-lowered fixtures.

Usage: python3 -I gen.py OUTDIR
"""
from functools import cache
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parents[1] / 'R1.2.1/literals'))
from emit import Proofs, balanced, build_succ, num, succ, term  # noqa: E402

RAX, RDI, RSI, RDX, SYSCALL = 0xB8, 0xBF, 0xBE, 0xBA, 0x05
ENTRY = 0x400000 + 120
MOD8, MOD64 = 256, 2**64


def write(offset, count):
    return [(RAX, 1, 0), (RDI, 1, 0), (RSI, offset, 1), (RDX, count, 0), (SYSCALL, 0, 0)]


def exit_(bit):
    return [(RAX, 60, 0), (RDI, bit, 0), (SYSCALL, 0, 0)]


# Hand lowering of M-hello.0/fixtures/{hello,two-writes}.yair: (tag, value, flag); flag 1 = value is a data offset
FIXTURES = {
    'hello': (write(0, 12) + exit_(0), b'hello world\n'),
    'two': (write(5, 5) + write(0, 5) + exit_(1), bytes.fromhex('74 61 69 6c 0a 68 65 61 64 20')),
}

WRITER = (HERE.parent / 'writer/writer.mm0').read_text()


def body(name):
    (text,) = re.findall(rf'def {name}: class = \$(.*?)\$;', WRITER, re.S)
    return text.strip()


# Literal octet trees: ('one', v) | ('empty',) | ('cat', A, B) | ('text', term, octets)
def one(v):
    assert 0 <= v < MOD8
    return ('one', v)


def cat(a, b):
    return ('cat', a, b)


def octets(t):
    if t[0] == 'one':
        return bytes([t[1]])
    if t[0] == 'empty':
        return b''
    if t[0] == 'text':
        return t[2]
    return octets(t[1]) + octets(t[2])


@cache
def render(t):
    if t[0] == 'one':
        return f'(bytes_one {num(t[1])})'
    if t[0] == 'empty':
        return 'bytes_empty'
    if t[0] == 'text':
        return t[1]
    return f'(bytes_cat {render(t[1])} {num(len(octets(t[1])))} {render(t[2])})'


def le64(v):
    b = [one(x) for x in v.to_bytes(8, 'little')]
    return cat(cat(cat(b[0], b[1]), cat(b[2], b[3])), cat(cat(b[4], b[5]), cat(b[6], b[7])))


def tree_of(t):
    """A balanced literal from R1.2.1 as an octet tree."""
    if t.left is not None:
        return cat(tree_of(t.left), tree_of(t.right))
    return one(t.data[0]) if t.data else ('empty',)


EHDR = ('text', body('wr_ehdr'), bytes.fromhex(
    '7f454c4602010100 0000000000000000 02003e0001000000 7800400000000000'
    '4000000000000000 0000000000000000 0000000040003800 0100000000000000'
    '0100000005000000 0000000000000000 0000400000000000 0000400000000000'))
ALIGN = ('text', body('wr_align'), (0x1000).to_bytes(8, 'little'))

proof = Proofs('wrHello')
lines = proof.lines


def save(name, goal, prf, fresh=False):
    p = f"(fresh '{prf})" if fresh else f"'{prf}"
    lines.append(f'theorem {name}: $ {goal} $ = {p};')
    return name


@cache
def succ_eq(a):
    """ms a = a + 1"""
    return save(f'wrHello_succ{a}', f'ms {num(a)} = {num(a + 1)}', proof.proof(succ(build_succ(a), a)))


@cache
def less(a, b):
    return save(f'wrHello_lt{a}_{b}', f'paLT {num(a)} {num(b)}', proof.less(a, b))


@cache
def plus(a, b):
    return save(f'wrHello_add{a}_{b}', f'pAdd {num(a)} {num(b)} = {num(a + b)}', proof.plus(a, b))


@cache
def product(a, b):
    """pMul a b = a * b for a = 0 or a power of two"""
    if not a:
        p = f'(Tmul01 {proof.guard(b)})'
    elif not b:
        p = f'(Tmul0 {proof.guard(a)})'
    elif a == 1:
        p = f'(Teqtr (Tmuleq1 Tb10) (Tmul11 {proof.guard(b)}))'
    else:
        assert a % 2 == 0
        g, h = proof.guard(a // 2), proof.guard(b)
        p = f'(Teqtr (Taddmul {g} {g} {h}) (Tb0eq {product(a // 2, b)}))'
    return save(f'wrHello_mul{a}_{b}', f'pMul {num(a)} {num(b)} = {num(a * b)}', p)


@cache
def digit(x):
    """x_digit (x mod 256) (x div 256) = x"""
    r, q = x % MOD8, x // MOD8
    return save(f'wrHello_digit{x}', f'x_digit {num(r)} {num(q)} = {num(x)}',
                f'(fxPlus mEqId {product(MOD8, q)} {plus(r, MOD8 * q)})')


def le64_eq(e, v):
    """wr_le64 E = le64 v from e: E = v"""
    assert v < MOD64
    steps, prev, x = [], e, v
    for _ in range(7):
        r, q = x % MOD8, x // MOD8
        d = f'(wrHello_digit {prev} {proof.guard(r)} {less(r, MOD8)} {proof.guard(q)} {digit(x)})'
        steps.append(d)
        prev, x = f'(anri {d})', q
    return f"(wrHello_le64 {' '.join(f'(anli {d})' for d in steps)} {prev})"


class Fixture:
    def __init__(self, name, ins, data):
        self.name, self.ins, self.data = name, ins, data
        self.n = len(ins)
        tag, val, flag = zip(*ins)
        self.trees = {'T': balanced(bytes(tag)), 'V': balanced(bytes(val)), 'F': balanced(bytes(flag)),
                      'D': balanced(data)}
        self.lens = [2 if t == SYSCALL else 10 for t in tag]
        self.offs = [sum(self.lens[:k]) for k in range(self.n + 1)]
        self.base = ENTRY + self.offs[-1]
        self.size = 120 + self.offs[-1] + len(data)
        for t, v, f in ins:
            assert t in (RAX, RDI, RSI, RDX, SYSCALL) and f in (0, 1) and (t != SYSCALL or v == f == 0)

    def d(self, x):
        return f'wr_{self.name}{x}'

    def h(self, x):
        return f'wrHello_{self.name}{x}'

    @property
    def args(self):
        return f'{self.d("T")} {self.d("V")} {self.d("F")} {num(self.n)}'

    def imm(self, k):
        _, v, f = self.ins[k]
        return v + f * self.base

    def enc(self, k):
        t = self.ins[k][0]
        return cat(one(0x0F), one(0x05)) if t == SYSCALL else cat(cat(one(0x48), one(t)), le64(self.imm(k)))

    def code(self, k):
        c = ('empty',)
        for j in range(k):
            c = cat(c, self.enc(j))
        return c

    def image(self):
        header = cat(cat(EHDR, le64(self.size)), cat(le64(self.size), ALIGN))
        return cat(header, cat(self.code(self.n), tree_of(self.trees['D'])))

    def defs(self):
        out = [f'def {self.d(x)}: class = $ {term(t)} $;' for x, t in self.trees.items()]
        return out + [f'def {self.d("Elf")}: class = $ {render(self.image())} $;']

    @cache
    def seq(self, x):
        t = self.trees[x]
        return save(self.h(f'{x}Seq'), f'bytes_seq {self.d(x)} {num(len(t.data))}', proof.sequence(t))

    @cache
    def read(self, x, i):
        t = self.trees[x]
        v = t.data[i]
        return save(self.h(f'{x}At{i}'), f'x_at {self.d(x)} {num(i)} = {num(v)}',
                    f'(fxRead {self.seq(x)} {proof.guard(i)} {proof.guard(v)} {proof.hit(t, i)})')

    @cache
    def sys(self, k):
        t = self.ins[k][0]
        goal = f'wr_sys {self.d("T")} {num(k)}'
        if t == SYSCALL:
            return save(self.h(f'Sys{k}'), goal, self.read('T', k))
        return save(self.h(f'Mov{k}'), f'~ {goal}',
                    f'(wrHello_ne {self.read("T", k)} (lit_lessNe {proof.guard(SYSCALL)} {less(SYSCALL, t)}))')

    @cache
    def ins_len(self, k):
        rule = 'wr_insLenSys' if self.ins[k][0] == SYSCALL else 'wr_insLenMov'
        return save(self.h(f'Len{k}'), f'wr_insLen {self.d("T")} {num(k)} = {num(self.lens[k])}',
                    f'({rule} {self.sys(k)})')

    @cache
    def off(self, k):
        goal = f'wr_off {self.d("T")} {num(k)} = {num(self.offs[k])}'
        if not k:
            return save(self.h('Off0'), goal, 'wr_offZero')
        j = k - 1
        step = f'(fxPlus {self.off(j)} {self.ins_len(j)} {plus(self.offs[j], self.lens[j])})'
        return save(self.h(f'Off{k}'), goal,
                    f'(Teqtr (wrHello_offEq (Teqcom {succ_eq(j)})) (Teqtr (wr_offSucc {proof.guard(j)}) {step}))')

    @cache
    def rip(self):
        o = self.offs[-1]
        return save(self.h('Rip'), f'wr_rip {self.d("T")} {num(self.n)} = {num(self.base)}',
                    f'(fxPlus mEqId (fxPlus mEqId {self.off(self.n)} {plus(120, o)}) {plus(0x400000, 120 + o)})')

    @cache
    def imm_eq(self, k):
        _, v, f = self.ins[k]
        mul = f'(fxTimes {self.read("F", k)} {self.rip()} {product(f, self.base)})'
        return save(self.h(f'Imm{k}'), f'wr_imm {self.args} {num(k)} = {num(self.imm(k))}',
                    f'(fxPlus {self.read("V", k)} {mul} {plus(v, f * self.base)})')

    @cache
    def enc_eq(self, k):
        goal = f'wr_enc {self.args} {num(k)} = {render(self.enc(k))}'
        if self.ins[k][0] == SYSCALL:
            return save(self.h(f'Enc{k}'), goal, f'(wr_encSysEq {self.sys(k)})')
        le = le64_eq(self.imm_eq(k), self.imm(k))
        return save(self.h(f'Enc{k}'), goal,
                    f'(Teqtr (wr_encMovEq {self.sys(k)}) (wrHello_catEq (wrHello_catEq mEqId mEqId '
                    f'(wrHello_oneEq {self.read("T", k)})) mEqId {le}))')

    @cache
    def code_eq(self, k):
        goal = f'wr_code {self.args} {num(k)} = {render(self.code(k))}'
        if not k:
            return save(self.h('Code0'), goal, 'wr_codeZero')
        j = k - 1
        step = f'(wrHello_catEq {self.code_eq(j)} {self.off(j)} {self.enc_eq(j)})'
        return save(self.h(f'Code{k}'), goal,
                    f'(Teqtr (wrHello_codeEq (Teqcom {succ_eq(j)})) (Teqtr (wr_codeSucc {proof.guard(j)}) {step}))')

    @cache
    def size_eq(self):
        o, m = self.offs[-1], len(self.data)
        inner = f'(fxPlus {self.off(self.n)} (x_seqLength {self.seq("D")}) {plus(o, m)})'
        return save(self.h('Size'), f'wr_size {self.d("T")} {num(self.n)} {self.d("D")} = {num(self.size)}',
                    f'(fxPlus mEqId {inner} {plus(120, o + m)})')

    def image_proof(self):
        le = le64_eq(self.size_eq(), self.size)
        header = f'(wrHello_catEq (wrHello_catEq mEqId mEqId {le}) mEqId (wrHello_catEq {le} mEqId mEqId))'
        return f'(wrHello_catEq {header} mEqId (wrHello_catEq {self.code_eq(self.n)} {self.off(self.n)} mEqId))'

    @cache
    def ins_ok(self, k):
        t, v, f = self.ins[k]
        rt = self.read('T', k)
        if t == SYSCALL:
            tag = f'(orr {rt})'
        else:
            inner = {RAX: f'(orl (orl {rt}))', RDX: f'(orl (orr {rt}))',
                     RSI: f'(orr (orl {rt}))', RDI: f'(orr (orr {rt}))'}[t]
            tag = f'(orl {inner})'
        flag = f'({"orr" if f else "orl"} {self.read("F", k)})'
        nat = f'(bi2i (bNatCong {self.read("V", k)}) {proof.guard(v)})'
        lt = f'(fxLt {self.imm_eq(k)} mEqId {less(self.imm(k), MOD64)})'
        if t == SYSCALL:
            cond = f'(a1i (iani {self.read("V", k)} {self.read("F", k)}))'
        else:
            cond = f'(absurd {self.sys(k)})'
        return save(self.h(f'InsOk{k}'), f'wr_insOk {self.args} {num(k)}',
                    f'(iani (iani {tag} {flag}) (iani (iani {nat} {lt}) {cond}))')

    def all_below(self):
        chain = '(wrHello_none Lid)'
        for j in range(self.n):
            here = f'(La1i (mpbird wrHello_insOkEq (La1i {self.ins_ok(j)})))'
            chain = f'(wrHello_split {proof.guard(j)} {succ_eq(j)} Lid {here} {chain})'
        lines.append(f'theorem {self.h("Below")} (K: class): $ pNat K -> paLT K {num(self.n)} -> '
                     f"wr_insOk {self.args} K $ = '{chain};")
        return self.h('Below')

    def ok_proof(self):
        lst = save(self.h('List'), f'wr_list {self.args}',
                   f'(iani {proof.guard(self.n)} (!! ax_gen x @ sylc {self.all_below()} (Lsyl bNatCv anl) anr))',
                   fresh=True)
        ne = f'(mt Teqcom (lit_lessNe pZeroNat {less(0, self.n)}))'
        bound = 2**31
        fits = f'(fxLt {self.size_eq()} {succ_eq(bound)} {less(self.size, bound + 1)})'
        return f'(iani (iani {lst} {ne}) (iani (x_seqView {self.seq("D")}) {fits}))'

    def exports(self):
        a = f'{self.args} {self.d("D")}'
        return [(f'wr_{self.name}Ok', f'wr_ok {a}', self.ok_proof()),
                (f'wr_{self.name}Image', f'wr_image {a} = {self.d("Elf")}', self.image_proof())]


def main(out):
    out = Path(out)
    spec = ['import "../writer/writer.mm0";', '']
    mm1 = ['import "../writer/writer.mm1";', 'import "lemmas.mm1";', '']
    pubs = []
    for name, (ins, data) in FIXTURES.items():
        fx = Fixture(name, ins, data)
        image = octets(fx.image())
        assert len(image) == fx.size, (name, len(image), fx.size)
        defs = fx.defs()
        spec += defs
        mm1 += defs
        for n, goal, prf in fx.exports():
            spec.append(f'theorem {n}: $ {goal} $;')
            pubs.append(f"pub theorem {n}: $ {goal} $ = '{prf};")
    # helper theorems precede the public ones; spec order among publics is preserved
    mm1 += lines + pubs
    spec_text = '\n'.join(spec[:2] + [s for s in spec[2:] if s.startswith('def ')]
                          + [s for s in spec[2:] if s.startswith('theorem ')]) + '\n'
    (out / 'hello.mm0').write_text(spec_text)
    (out / 'hello.mm1').write_text('\n'.join(mm1) + '\n')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(f'usage: {sys.argv[0]} OUTDIR')
    main(sys.argv[1])
