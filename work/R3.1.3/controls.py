"""Check the trust basis and that every R2.3.2b statement survives, then write altered statements mm0-c must reject.

Rejection shows only that the certificate binds the exact statement, not that a hypothesis is needed.
"""
import re
from pathlib import Path

spec = Path('build/verified.flat.mm0').read_text()
old = Path('build/old.flat.mm0').read_text()
basis = Path('stage/R0.2b/basis/set.mm0').read_text()
axioms = re.compile(r'^axiom\b[^;]*;', re.M)
if axioms.findall(spec) != axioms.findall(basis) or len(axioms.findall(spec)) != 23 or 'ax_ac' in spec:
    raise ValueError('joined axioms differ from the 23 pinned basis statements')
for kind in ('term', 'sort'):
    if re.findall(rf'^{kind}\b[^;]*;', spec, re.M) != re.findall(rf'^{kind}\b[^;]*;', basis, re.M):
        raise ValueError(f'joined {kind} declarations differ from the basis')

# Every R2.3.2b statement is kept verbatim; only the 3 catalog definitions grow, by appended disjuncts
decl = re.compile(r'^(?:pub )?(theorem|def) (\w+)\b[^;]*;', re.M)
new_decls = {m[2]: m[0] for m in decl.finditer(spec)}
grown = {'ir_opTy', 'ir_opG', 'ir_opR'}
count = 0
for m in decl.finditer(old):
    name, text = m[2], m[0]
    count += 1
    if name in grown:
        head = text[:-len(' $;')]
        if not new_decls[name].startswith(head + ' \\/'):
            raise ValueError(f'{name}: not the R2.3.2b definition with appended disjuncts')
    elif new_decls.get(name) != text:
        raise ValueError(f'R2.3.2b {m[1]} {name} changed or missing')
print(f'{count} R2.3.2b statements kept ({len(grown)} catalog definitions grown)')

out = Path('build/controls')
out.mkdir(parents=True, exist_ok=True)
for f in out.glob('*'):
    f.unlink()


def mutate(kind, name, old_text, new_text, label):
    match, = re.finditer(rf'^{kind} {name}\b[^;]*;', spec, re.M)
    body = match.group()
    if body.count(old_text) != 1:
        raise ValueError(f'{label}: mutation did not match exactly once')
    (out / f'{label}.flat.mm0').write_text(spec[:match.start()] + body.replace(old_text, new_text) + spec[match.end():])


def thm(*a):
    mutate('theorem', *a)


def dfn(*a):
    mutate('def', *a)


# The R2.3.2b controls
thm('word_sumVerified', '$ ir_valid (sum_prog heap asum aret) /\\', '$', 'drop-validation')
thm('sumVerified', '(sum_contract V heap asum aret) $', '(ir_ent V (sum_prog heap asum aret)) $', 'safe-on-all-typed')
thm('word_sumNonvac', 'E. c c ec.', 'E. c ~ c ec.', 'nonvac-negated')
thm('sum_valid', '$ ir_valid', '$ ~ ir_valid', 'sum-invalid')
thm('sum_arityRejected', '$ ~ ir_valid', '$ ir_valid', 'wrong-arity-valid')
thm('sum_typeRejected', '$ ~ ir_valid', '$ ir_valid', 'wrong-type-valid')
thm('table_valid', '$ ir_valid', '$ ~ ir_valid', 'table-invalid')
thm('ir_jumpTyped', '-> d ec. ir_ent V P $', '-> ~ d ec. ir_ent V P $', 'jump-untyped')
thm('ir_rejectUnsafe', '~ ySafe', 'ySafe', 'rejected-safe')
thm('sum_den', '$ yHas (sumD asum aret) c -> (', '$ (', 'den-unguarded')
# The R2.3.3 controls, on the one compare `ltu64` of R2.3.2b
dfn('ir_opR', 'wLt V c64 a b /\\ wNum V c1 c1 x', 'wLt V c64 a b /\\ wNum V c1 cz x', 'def-ltu-result')
dfn('ir_opR', 'wNum V c64 cz k /\\ wByte V c64 a k x', 'wNum V c64 c1 k /\\ wByte V c64 a k x', 'def-trunc-octet1')
dfn('ir_opTy', 'q = ir_l1 (ir_tWord ir_w64) /\\ r = ir_tWord ir_w8', 'q = ir_l1 (ir_tWord ir_w64) /\\ r = ir_tWord ir_w64',
    'def-trunc-ty64')
thm('ir_semLtU64', 'wLt V c64 a b /\\ wNum V c1 c1 x', 'wLt V c64 a b /\\ wNum V c1 cz x', 'ltu-sem-swapped')
thm('ir_semTrunc8', 'wNum V c64 cz k', 'wNum V c64 c1 k', 'trunc-sem-octet1')
thm('ir_gateLtU64', 'wW V c1 x', 'wW V c64 x', 'ltu-gate-wide')
thm('ir_gateTrunc8', 'wW V c8 x', 'wW V c64 x', 'trunc-gate-wide')
thm('ir_ltuOne', '<-> wLt V c64 a b)', '<-> ~ wLt V c64 a b)', 'ltu-one-negated')
thm('word_ltuVal', 'wLt word_V c64 a b /\\ x = c1', 'wLt word_V c64 a b /\\ x = cz', 'word-ltu-swapped')
thm('word_truncW', 'wW word_V c8 x', 'wW word_V c1 x', 'word-trunc-width1')
thm('word_trunc257', 'x = Tb1 mz', 'x = Tb1 (Tb0 mz)', 'word-trunc257-is2')
thm('cmp_valid', '$ ir_valid', '$ ~ ir_valid', 'cmp-invalid')
thm('word_cmpExit', 'wNum word_V c1 c1 v', 'wNum word_V c1 cz v', 'cmp-exit-zero')
thm('word_cmpNonvac', 'E. c c ec.', 'E. c ~ c ec.', 'cmp-nonvac-negated')
dfn('cmp_lit', 'Tb1 u80', 'Tb0 u80', 'cmp-lit-256')
# Shifts in the catalog
dfn('ir_opR', 'word_div l u100000000 k', 'word_div l u80000000 k', 'def-shr-by31')
dfn('ir_opR', 'paRem (pMul l u100000000) word_mod64 k', 'paRem (pMul l u100000000) u100000000 k', 'def-shl-mod32')
dfn('ir_opTy', '(f = ir_fShl32 /\\ q = ir_l1 (ir_tWord ir_w64) /\\ r = ir_tWord ir_w64)',
    '(f = ir_fShl32 /\\ q = ir_l1 (ir_tWord ir_w8) /\\ r = ir_tWord ir_w64)', 'def-shl-ty8')
thm('ir_semShr32', 'word_div l u100000000 k', 'word_div k u100000000 l', 'shr-sem-inverted')
thm('ir_gateShl32', 'wW V c64 x', 'wW V c8 x', 'shl-gate-narrow')
# Law 1, decode
thm('word_shrEnc', '<-> x = X)', '<-> x = pMul X u100000000)', 'decode-no-shift')
thm('word_shrEnc', 'paLT X u100000000 ->', 'paLT X u200000000 ->', 'decode-33bit')
thm('word_shrVal', 'word_div a u100000000 x', 'word_div a u80000000 x', 'shr-val-by31')
# Law 2, truncation after decode
thm('word_shrTrunc', 'paRem X word_mod8 z', 'paRem (pMul X u100000000) word_mod8 z', 'trunc-encoded-lane')
thm('word_shrTrunc', 'paRem X word_mod8 z', 'paRem X u200 z', 'trunc-9bit-lane')
# Law 3, re-encode a loaded byte
thm('word_shlEnc', 'x = pMul B u100000000', 'x = pMul B u80000000', 'encode-by31')
thm('word_shlZext', 'x = pMul b u100000000', 'x = b', 'encode-no-shift')
thm('word_shl255', 'x = pMul conv_byte255 u100000000', 'x = pMul conv_byte255 u10000000000000000', 'encode255-by64')
# Law 4, exact add
thm('word_addExact', 'paLT A u100000000 ->', 'paLT A u10000000000000000 ->', 'add-64bit-operand')
thm('word_addMax', 'x = pAdd conv_i32max conv_i32max', 'x = conv_i32max', 'add-max-wrapped')
# Law 5, compare through 2^32
thm('word_ltuNum', 'paLT A B /\\ x = c1', 'paLT B A /\\ x = c1', 'ltu-num-swapped')
thm('word_ltuBelow', 'x = c1', 'x = cz', 'ltu-below-zero')
thm('word_ltuEq', 'x = cz', 'x = c1', 'ltu-eq-one')
thm('word_ltuHigh', 'x = cz', 'x = c1', 'ltu-high-signed')
thm('word_ltuCross', 'x = c1', 'x = cz', 'ltu-cross-signed')
# The closed example
thm('conv_valid', '$ ir_valid', '$ ~ ir_valid', 'conv-invalid')
thm('word_convExit', 'wNum word_V c1 c1 v', 'wNum word_V c1 cz v', 'conv-exit-zero')
thm('word_convNonvac', 'E. c c ec.', 'E. c ~ c ec.', 'conv-nonvac-negated')
dfn('conv_lit', 'Tb1 u100', 'Tb0 u100', 'conv-lit-512')
print(f'{len(list(out.glob("*.flat.mm0")))} altered statements written')
