"""Instance proofs: successor preserves naturalness and reflects equality."""
from pathlib import Path


def numeral(n):
    return 'cz' if n == 0 else f'c{n}' if n <= 8 or n == 64 else f'word_tag{n}'


def generate():
    lines = ['import "yair/word.mm1";', 'import "../R0.2c/transport/ring.mm1";',
             'theorem word_setOfNat (A: class) {x: set} (h: $ pNat A $): $ E. x x = A $ = \'(!! eximi x anr h);',
             'theorem word_neSucc (A B: class) (ha: $ pNat A $) (hb: $ pNat B $) (ne: $ ~ A = B $): $ ~ ms A = ms B $ = \'(mtbir (pPeano2 ha hb) ne);']
    for n in range(65):
        a = numeral(n)
        if 8 < n < 64:
            lines.append(f'local def {a}: class = $ cS {numeral(n-1)} $;')
        proof = 'pZeroNat' if not n else f'(pSuccNat word_tag{n-1}Nat)'
        pub = 'pub ' if n <= 8 or n == 64 else ''
        lines.append(f"{pub}theorem word_tag{n}Nat: $ pNat {a} $ = (fresh '{proof});")
        if pub:
            lines.append(f"pub theorem word_tag{n}Set {{x:set}}: $ E. x x = {a} $ = (fresh '(word_setOfNat word_tag{n}Nat));")
    pairs = {(i, j) for j in range(1, 9) for i in range(j)} | {(1,64),(8,64)}
    for i,j in sorted(pairs):
        proof = f'(mt gSym (pPeano1 word_tag{j-i-1}Nat))'
        for k in range(i):
            proof = f'(word_neSucc word_tag{k}Nat word_tag{j-i+k}Nat {proof})'
        lines.append(f"pub theorem word_width{i}Ne{j}: $ ~ {numeral(i)} = {numeral(j)} $ = (fresh '{proof});")
    lines.insert(2,'import "../R0.2c/word/graph.mm1";')
    return '\n'.join(lines) + '\n'


if __name__ == '__main__':
    Path(__file__).with_name('tags.mm1').write_text(generate())
