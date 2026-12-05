"""Compare the trust basis, then challenge the certificate with altered statements."""
import re
from pathlib import Path

spec = Path('build/verified.flat.mm0').read_text()
basis = Path('lib/basis/set.mm0').read_text()
axioms = re.compile(r'^axiom\b[^;]*;', re.M)
if axioms.findall(spec) != axioms.findall(basis) or len(axioms.findall(spec)) != 23 or 'ax_ac' in spec:
    raise ValueError('joined axioms differ from the 23 pinned basis statements')


def mutate(theorem, old, new, name):
    pattern = re.compile(rf'^theorem {theorem}\b[^;]*;', re.M)
    match, = pattern.finditer(spec)
    statement = match.group()
    if statement.count(old) != 1:
        raise ValueError(f'{name}: mutation did not match exactly once')
    changed = statement.replace(old, new)
    Path(f'controls/{name}.flat.mm0').write_text(spec[:match.start()] + changed + spec[match.end():])


mutate('sumSafe', ' (hL: $ sumLaws V $)', '', 'no-word-laws')
mutate('sumSafe', ' (hne: $ ~ asum =s aret $)', '', 'no-hne')
mutate('typing_wrongArity', '~ yTypedJump', 'yTypedJump', 'wrong-arity')
mutate('typing_wrongType', '~ yTypedJump', 'yTypedJump', 'wrong-type')
old = 'A. d2 (wNum V N c1 u -> wNum V N cz z -> ~ n =s z ->'
if spec.count(old) != 1:
    raise ValueError('weak-law: predecessor premise not found')
Path('controls/weak-law.flat.mm0').write_text(spec.replace(old, old.replace('~ n =s z', 'n =s n')))
