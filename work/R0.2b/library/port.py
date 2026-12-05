"""Retarget only existing propositional and predicate proofs, never PA axioms."""
from pathlib import Path
import re

here = Path(__file__).resolve().parent
src = (here / '../../../third-party/mm0/examples/peano.mm1').read_text().splitlines()

def block(i, j):
    return '\n'.join(src[i-1:j]) + '\n'

out = 'import "../basis/set.mm1";\n'
out += '''do {
  (def (foldl l z s) (if (null? l) z (foldl (tl l) (s z (hd l)) s)))
  (def (verb e) (copy-span e (list ':verb e)))
  (def (fresh pf) (refine pf) (def n (ref! 0))
    (map (fn (v) (set! n {n + 1}) (set! v (dummy! (string->atom (string-append "aux" (->string n)))
      (match v @ (mvar s _) s)))) (get-mvars)))
  (def (refine-extra-args refine tgt e . ps)
    @ refine tgt (foldl ps (verb e) @ fn (acc p2) @ copy-span e '(ax_mp ,p2 ,acc)))
};
'''
for a,b in [(431,775), (858,859),(865,865),(874,874),(885,885),(897,981)]:
    text = re.sub(r'--[^\n]*', '', block(a,b))
    for stmt in re.findall(r'\b(?:pub )?theorem\s+\w+\b[^;]*;', text):
        stmt = stmt.removeprefix('pub ')
        stmt = re.sub(r'\bnat\b', 'set', stmt)
        stmt = re.sub(r'(\$[^$]*\$)', lambda m: m[0].replace(' = ', ' =s '),stmt)
        # Names and arities from the PA proof text are private to this port.
        stmt = re.sub(r'\b(a1i|a2i|mpd|id|syl|a2d|com12|mpcom|imidm|imim2|con1|con2|bi1|bi2|bi3|biid)\b',r'L\1',stmt)
        if stmt.startswith('theorem oreq1i '):
            out += r'''theorem oreq1d (h: $ G -> (a <-> b) $): $ G -> (a \/ c <-> b \/ c) $ = '(imeq1d (noteqd h));
theorem oreq2d (h: $ G -> (a <-> b) $): $ G -> (c \/ a <-> c \/ b) $ = '(imeq2d h);
theorem oreq2: $ (a <-> b) -> (c \/ a <-> c \/ b) $ = '(oreq2d Lid);
'''
        out += stmt+'\n'
(here/'logic.mm1').write_text(out)
