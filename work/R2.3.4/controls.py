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


def mutate_def(name, old, new, label):
    match, = re.finditer(rf'^def {name}\b[^;]*;', spec, re.M)
    body = match.group()
    if body.count(old) != 1:
        raise ValueError(f'{label}: mutation did not match exactly once')
    (out / f'{label}.flat.mm0').write_text(spec[:match.start()] + body.replace(old, new) + spec[match.end():])


# ltu64 and trunc8: altered results in the catalog definition and in the public lemmas
mutate_def('ir_opR', 'wLt V c64 a b /\\ wNum V c1 c1 x', 'wLt V c64 a b /\\ wNum V c1 cz x', 'def-ltu-result')
mutate_def('ir_opR', 'wNum V c64 cz k /\\ wByte V c64 a k x', 'wNum V c64 c1 k /\\ wByte V c64 a k x', 'def-trunc-octet1')
mutate_def('ir_opTy', 'q = ir_l1 (ir_tWord ir_w64) /\\ r = ir_tWord ir_w8', 'q = ir_l1 (ir_tWord ir_w64) /\\ r = ir_tWord ir_w64',
           'def-trunc-ty64')
mutate('ir_semLtu64', 'wLt V c64 a b /\\ wNum V c1 c1 x', 'wLt V c64 a b /\\ wNum V c1 cz x', 'ltu-sem-swapped')
mutate('ir_semTrunc8', 'wNum V c64 cz k', 'wNum V c64 c1 k', 'trunc-sem-octet1')
mutate('ir_gateLtu64', 'wW V c1 x', 'wW V c64 x', 'ltu-gate-wide')
mutate('ir_gateTrunc8', 'wW V c8 x', 'wW V c64 x', 'trunc-gate-wide')
mutate('ir_ltuOne', '<-> wLt V c64 a b)', '<-> ~ wLt V c64 a b)', 'ltu-one-negated')
mutate('word_ltuVal', 'wLt word_V c64 a b /\\ x = c1', 'wLt word_V c64 a b /\\ x = cz', 'word-ltu-swapped')
mutate('word_truncW', 'wW word_V c8 x', 'wW word_V c1 x', 'word-trunc-width1')
mutate('word_trunc257', 'x = Tb1 mz', 'x = Tb1 (Tb0 mz)', 'word-trunc257-is2')
# The closed example: `ltu64 (zext8 (trunc8 257)) 257` exits with 1
mutate('cmp_valid', '$ ir_valid', '$ ~ ir_valid', 'cmp-invalid')
mutate('word_cmpExit', 'wNum word_V c1 c1 v', 'wNum word_V c1 cz v', 'cmp-exit-zero')
mutate('word_cmpNonvac', 'E. c c ec.', 'E. c ~ c ec.', 'cmp-nonvac-negated')
mutate_def('cmp_lit', 'Tb1 u80', 'Tb0 u80', 'cmp-lit-256')

# `any`, `to-any`, `is`, `cast`: altered catalog definitions and per-op lemmas
mutate_def('ir_opR', 'a = ir_pair l x', 'x = ir_pair l a', 'def-cast-result')
mutate_def('ir_opR', 'E. b a = ir_pair l b /\\ wNum V c1 c1 x', 'E. b a = ir_pair l b /\\ wNum V c1 cz x', 'def-is-swapped')
mutate_def('ir_opG', 'q = ir_l2 a w /\\ E. b a = ir_pair l b', 'q = ir_l2 a w', 'def-cast-unguarded')
mutate_def('ir_opTy', 'r = ir_tAny /\\ (ir_opq l \\/ l = ir_tAny)', 'r = ir_tAny', 'def-toany-words')
mutate_def('ir_opTy', 'r = ir_tAny /\\ (ir_opq l \\/ l = ir_tAny)', 'r = ir_tAny /\\ ir_opq l', 'def-toany-any-invalid')
mutate_def('ir_wrap', 'T = ir_tAny /\\ x = a', 'T = ir_tAny /\\ x = ir_pair T a', 'def-toany-any-rewraps')
mutate_def('ir_anyVal', 'ir_opq e /\\ A. s', 'A. s', 'def-any-word-payload')
mutate('ir_valAny', '<-> ir_anyVal P x)', '<-> T.)', 'val-any-all')
mutate('ir_tyToAny', 'r = ir_tAny /\\ (ir_opq T \\/ T = ir_tAny)', 'r = ir_tAny', 'toany-ty-words')
mutate('ir_semIs', 'E. b a = ir_pair T b /\\ wNum V c1 c1 x', 'E. b a = ir_pair T b /\\ wNum V c1 cz x', 'is-sem-swapped')
mutate('ir_semCast', '(ir_opG V f q <-> E. b a = ir_pair T b)', '(ir_opG V f q <-> T.)', 'cast-sem-total')
mutate('ir_semToAny', 'ir_wrap T a x', 'x = a', 'toany-sem-bare')
mutate('ir_semToAnyOpq', 'x = ir_pair T a', 'x = a', 'toany-opq-sem-bare')
mutate('ir_gateToAny', '(ir_opq T \\/ T = ir_tAny -> ir_anyVal P x)', '(ir_opq T -> ir_anyVal P x)', 'toany-gate-opq-only')
mutate('ir_opqNeAny', '~ T = ir_tAny', 'T = ir_tAny', 'opq-is-any')
mutate('ir_wrapAny', '(ir_wrap T a x <-> x = a)', '(ir_wrap T a x <-> x = ir_pair T a)', 'wrap-any-pairs')
mutate('ir_semToAnyAny', '(ir_opR V f q x <-> x =s a)', '(ir_opR V f q x <-> x = ir_pair ir_tAny a)', 'toany-any-sem-rewraps')
mutate('ir_toAnyAny', '(ir_opR V f q x <-> x =s a)', '(ir_opR V f q x <-> x = ir_pair ir_tAny a)', 'toany-any-rewraps')
mutate('ir_toAnyAny', '(ir_opR V f q x -> ir_anyVal P x)', '(ir_opR V f q x -> ~ ir_anyVal P x)', 'toany-any-not-any')
# Frontend lemmas: checked cast, cast of to-any, is of to-any
mutate('ir_isCast', 'ir_opR V f q x -> wNum V c1 c1 x ->', 'ir_opR V f q x ->', 'iscast-unchecked')
mutate('ir_castToAny', '(ir_opR V g r x <-> x =s v)', '(ir_opR V g r x <-> x =s a)', 'cast-toany-wrapped')
mutate('ir_isToAny', '(wNum V c1 c1 x <-> T = U)', '(wNum V c1 c1 x <-> T. )', 'is-toany-always')
mutate('ir_valAnyPair', '<-> ir_opq t /\\ ir_val V P t y)', '<-> ir_opq t)', 'anypair-untyped')
mutate('word_isToAny', '<-> T = U)', '<-> ~ T = U)', 'word-is-toany-negated')
mutate('any_valid', '$ ir_valid', '$ ~ ir_valid', 'any-invalid')
mutate('word_anyOk', 'wNum word_V c1 c1 v /\\ yMk0', 'wNum word_V c1 cz v /\\ yMk0', 'any-ok-bit0')
mutate('word_anyOk', 'yJmp o a1 e', 'yJmp o a2 e', 'any-ok-to-f2')
mutate('word_anyTrap', 'wNum word_V c1 cz v', 'wNum word_V c1 c1 v', 'any-trap-exit1')
mutate('word_anyNonvac', 'wNum word_V c64 c1 i /\\ any_ready', 'wNum word_V c64 cz i /\\ ~ any_ready', 'any-nonvac-unready')
mutate_def('any_stored', 'ir_pair (ir_tCode any_sig2) a2', 'ir_pair (ir_tCode any_sig1) a2', 'any-stored-sig1')
mutate_def('any_check','ir_fIs (ir_tCode any_sig1)', 'ir_fIs (ir_tCode any_sig2)', 'any-check-sig2')
print(f'{len(list(out.glob("*.flat.mm0")))} altered statements written')
