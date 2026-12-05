"""Emit transparent, binary Church iterators of the two-lane INC/JUMP machine."""
import argparse
import os
from pathlib import Path

HERE = Path(__file__).resolve().parent


class Emit:
    def __init__(self, n, path, fast):
        self.n, self.fast = n, fast
        self.s = [f'import "{os.path.relpath(HERE / "core.mm0", path)}";']
        self.p = [self.s[0].replace('mm0', 'mm1')]
        self.kmax = max(0, n.bit_length() - 1)
        self.cnt = 0

    def decl(self, name, args, sort, rhs):
        line = f'def {name} {args}: {sort} = $ {rhs} $;'
        self.s.append(line)
        self.p.append(line)

    def thm(self, name, args, goal, proof, public=False):
        stmt = f'theorem {name} {args}: $ {goal} $'
        if public:
            self.s.append(stmt + ';')
        self.p.append(('pub ' if public else '') + stmt + ' = ' + proof + ';')

    def num(self, i):
        ans = 'mz'
        for k in reversed(range(i.bit_length())):
            if i >> k & 1:
                ans = f'w{k} ({ans})'
        return ans

    def blocks(self):
        for k in range(self.kmax + 1):
            pj = k - 1
            self.decl(f'w{k}', '(a: class)', 'class', 'ms a' if not k else f'w{pj} (w{pj} a)')
            self.thm(f'wc{k}', '(a b: class) (h: $ a = b $)', f'w{k} a = w{k} b', "'(mSuccEq h)" if not k else f"'(wc{pj} (wc{pj} h))")
            for char in 'abcd':
                control = char in 'cd'
                arg = 'wff' if control else 'class'
                left,right = 'cd' if control else 'ab'
                base = {'a':'y','b':'ms x','c':'y','d':'x'}[char]
                rhs = f'{char}{pj} ({left}{pj} x y) ({right}{pj} x y)' if k else base
                params = ('_x y' if char in 'ac' else 'x _y') if not k else 'x y'
                self.decl(f'{char}{k}', f'({params}: {arg})', arg, rhs)
            for char in 'ab':
                key = 'hx' if char == 'b' else 'hy'
                proof = "'hy" if char == 'a' else "'(mSuccEq hx)"
                if k:
                    proof = f"'({char}c{pj} (ac{pj} hx hy) (bc{pj} hx hy))"
                if not k and char == 'a':
                    proof = "'(:verb (:conv (wceq (a0 x y) (a0 u v)) (wceq (:unfold a0 (x y) () y) (:unfold a0 (u v) () v)) hy))"
                hx = '_hx' if not k and char == 'a' else 'hx'
                hy = '_hy' if not k and char == 'b' else 'hy'
                self.thm(f'{char}c{k}', f'(x y u v: class) ({hx}: $ x = u $) ({hy}: $ y = v $)',  f'{char}{k} x y = {char}{k} u v', proof)
            for char in 'cd':
                expected = ('y' if char=='c' else 'x') if not k else ('x' if char=='c' else 'y')
                actual = 'd' if char=='c' else 'c'
                other = actual if k==1 else char
                proof = "'Lbiid" if not k else f"'(bitr (! {char}s{pj} $c{pj} x y$ $d{pj} x y$) ({other}s{pj}))"
                if not k:
                    proof = f"'(:verb (:conv (wb ({char}0 x y) {expected}) (wb (:unfold {char}0 (x y) () {expected}) {expected}) (Lbiid {expected})))"
                self.thm(f'{char}s{k}', '(x y: wff)', f'{char}{k} x y <-> {expected}', proof)
            if self.fast and not k:
                self.thm('aProj', '(x y: class)', 'a0 x y = y', "'(:verb (:conv (wceq (a0 x y) y) (wceq (:unfold a0 (x y) () y) y) (mEqId y)))")
                self.thm('bProj', '(x y: class)', 'b0 x y = ms x', "'mEqId")
            if self.fast and k:
                for char, var in zip('ab', 'xy'):
                    proof = "'mEqId" if k == 1 else f"'(mEqTr (! {char}s{pj} $a{pj} x y$ $b{pj} x y$) (wc{pj-1} ({char}s{pj})))"
                    if k == 1:
                        proof = "'(mEqTr (! aProj $a0 x y$ $b0 x y$) bProj)" if char == 'a' else "'(mEqTr (! bProj $a0 x y$ $b0 x y$) (mSuccEq aProj))"
                    self.thm(f'{char}s{k}', '(x y: class)', f'{char}{k} x y = w{pj} {var}', proof)

    def replay(self, k, start):
        # Called only at a power-of-two-aligned instruction boundary, except odd leaf.
        ia, ib = start//2, (start+1)//2
        na, nb = self.num(ia), self.num(ib)
        end = start + (1 << k)
        if k:
            la, lb = self.replay(k-1, start)
            ra, rb = self.replay(k-1, start + (1 << (k-1)))
        idx = self.cnt
        self.cnt += 1
        for char, val in zip('ab', (end//2, (end+1)//2)):
            proof = "'mEqId" if not k else f"'(mEqTr ({char}c{k-1} {la} {lb}) {ra if char=='a' else rb})"
            self.thm(f'r{char}{idx}', '', f'{char}{k} ({na}) ({nb}) = {self.num(val)}', proof)
        return f'ra{idx}', f'rb{idx}'

    def run(self):
        self.blocks()
        for name, sort, val in [('A','class','mz'), ('B','class','mz'), ('C','wff','T.'), ('D','wff','~T.')]:
            self.decl(f'e{name}0', '', sort, val)
        self.thm('pa0','','eA0 = mz',"'mEqId")
        self.thm('pb0','','eB0 = mz',"'mEqId")
        self.thm('pc0','','eC0 <-> T.',"'Lbiid")
        self.thm('pd0','','eD0 <-> ~T.',"'Lbiid")
        i = start = 0
        for k in reversed(range(self.n.bit_length())):
            if not (self.n >> k & 1):
                continue
            j = i; i += 1
            for char, pair, sort in [('a','AB','class'),('b','AB','class'),('c','CD','wff'),('d','CD','wff')]:
                x, y = pair
                self.decl(f'e{char.upper()}{i}', '', sort, f'{char}{k} e{x}{j} e{y}{j}')
            end = start + (1 << k)
            if not self.fast:
                ra, rb = self.replay(k,start)
            for char, val in [('a',end//2),('b',(end+1)//2)]:
                if self.fast and k:
                    proof = f"'(mEqTr (! {char}s{k} $eA{j}$ $eB{j}$) (wc{k-1} p{char}{j}))"
                elif self.fast:
                    proof = f"'(mEqTr (! aProj $eA{j}$ $eB{j}$) pb{j})" if char=='a' else f"'(mEqTr (! bProj $eA{j}$ $eB{j}$) (mSuccEq pa{j}))"
                else:
                    proof = f"'(mEqTr ({char}c{k} pa{j} pb{j}) {ra if char=='a' else rb})"
                self.thm(f'p{char}{i}', '', f'e{char.upper()}{i} = {self.num(val)}', proof)
            for char in 'cd':
                src = char if k else ('d' if char=='c' else 'c')
                expected = 'T.' if (char=='c') == (end%2==0) else '~T.'
                self.thm(f'p{char}{i}', '', f'e{char.upper()}{i} <-> {expected}', f"'(bitr (! {char}s{k} $eC{j}$ $eD{j}$) p{src}{j})")
            start = end
        pc = f'eC{i}'; val = self.num((self.n+1)//2)
        expected = '~T.' if self.n%2 else 'T.'
        goal = f'({pc} <-> {expected}) /\\ (({pc} -> eA{i} = {val}) /\\ (~{pc} -> eB{i} = {val}))'
        pos = f'(La1i pa{i})' if not self.n%2 else f'(Lsyl absurdr (bi1i pc{i}))'
        neg = f'(La1i pb{i})' if self.n%2 else f'(absurd (bi2i pc{i} tru))'
        if self.n%2:
            pos = f'(absurd (mt (bi1i pc{i}) (notnot1 tru)))'
        else:
            neg = f'(absurdr (bi2i pc{i} tru))'
        self.thm('endpoint','',goal,f"'(iani pc{i} (iani {pos} {neg}))",True)


def main():
    p=argparse.ArgumentParser(); p.add_argument('steps',type=int); p.add_argument('out',type=Path); p.add_argument('--fast',action='store_true'); args=p.parse_args()
    if args.steps < 0: p.error('negative steps')
    args.out.mkdir(parents=True,exist_ok=False)
    e=Emit(args.steps,args.out,args.fast); e.run()
    for ext, data in [('mm0',e.s),('mm1',e.p)]: (args.out/f'm.{ext}').write_text('\n'.join(data)+'\n')

if __name__=='__main__': main()
