"""Compare the trust basis, then write altered statements that the trusted checker must reject.

Rejection shows only that the certificate binds the exact statement (R2.3.2 audit M2), not that a hypothesis is needed.
"""
import re
from pathlib import Path

spec = Path('build/verified.flat.mm0').read_text()
basis = Path('lib/basis/set.mm0').read_text()
axioms = re.compile(r'^axiom\b[^;]*;', re.M)
if axioms.findall(spec) != axioms.findall(basis) or len(axioms.findall(spec)) != 23 or 'ax_ac' in spec:
    raise ValueError('joined axioms differ from the 23 pinned basis statements')
for kind in ('term', 'sort'):
    if re.findall(rf'^{kind}\b[^;]*;', spec, re.M) != re.findall(rf'^{kind}\b[^;]*;', basis, re.M):
        raise ValueError(f'joined {kind} declarations differ from the basis')
out = Path('build/controls')
out.mkdir(parents=True, exist_ok=True)
for old in out.glob('*'):
    old.unlink()


def mutate(theorem, old, new, name):
    match, = re.finditer(rf'^theorem {theorem}\b[^;]*;', spec, re.M)
    statement = match.group()
    if statement.count(old) != 1:
        raise ValueError(f'{name}: mutation did not match exactly once')
    (out / f'{name}.flat.mm0').write_text(spec[:match.start()] + statement.replace(old, new) + spec[match.end():])


mutate('word_sumVerified', '$ ir_valid (sum_prog heap asum aret) /\\', '$', 'drop-validation')
mutate('sumVerified', '(sum_contract V heap asum aret) $', '(ir_ent V (sum_prog heap asum aret)) $', 'safe-on-all-typed')
mutate('word_sumNonvac', 'E. c c ec.', 'E. c ~ c ec.', 'nonvac-negated')
mutate('sum_valid', '$ ir_valid', '$ ~ ir_valid', 'sum-invalid')
mutate('sum_arityRejected', '$ ~ ir_valid', '$ ir_valid', 'wrong-arity-valid')
mutate('sum_typeRejected', '$ ~ ir_valid', '$ ir_valid', 'wrong-type-valid')
mutate('table_valid', '$ ir_valid', '$ ~ ir_valid', 'table-invalid')
mutate('ir_jumpTyped', '-> d ec. ir_ent V P $', '-> ~ d ec. ir_ent V P $', 'jump-untyped')
mutate('ir_rejectUnsafe', '~ ySafe', 'ySafe', 'rejected-safe')
mutate('sum_den', '$ yHas (sumD asum aret) c -> (', '$ (', 'den-unguarded')
print(f'{len(list(out.glob("*.flat.mm0")))} altered statements written')
