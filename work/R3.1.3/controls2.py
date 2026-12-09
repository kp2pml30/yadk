"""P2: check the trust basis of the joined frontend spec, then write altered statements mm0-c must reject.

Rejection shows only that the certificate binds the exact statement, not that a hypothesis is needed.
"""
import re
from pathlib import Path

spec = Path('build/p2.flat.mm0').read_text()
basis = Path('stage/R0.2b/basis/set.mm0').read_text()
axioms = re.compile(r'^axiom\b[^;]*;', re.M)
if axioms.findall(spec) != axioms.findall(basis) or len(axioms.findall(spec)) != 23 or 'ax_ac' in spec:
    raise ValueError('joined axioms differ from the 23 pinned basis statements')
for kind in ('term', 'sort'):
    if re.findall(rf'^{kind}\b[^;]*;', spec, re.M) != re.findall(rf'^{kind}\b[^;]*;', basis, re.M):
        raise ValueError(f'joined {kind} declarations differ from the basis')
if re.search(r'\bfe_noMem\b', spec):
    raise ValueError('fe_noMem is still in the spec')

out = Path('build/controls2')
out.mkdir(parents=True, exist_ok=True)
for f in out.glob('*'):
    f.unlink()


def mutate(kind, name, pairs, label):
    match, = re.finditer(rf'^(?:pub )?{kind} {name}\b[^;]*;', spec, re.M)
    body = match.group()
    for old_text, new_text in pairs:
        if body.count(old_text) != 1:
            raise ValueError(f'{label}: mutation {old_text!r} did not match exactly once')
        body = body.replace(old_text, new_text)
    (out / f'{label}.flat.mm0').write_text(spec[:match.start()] + body + spec[match.end():])


def thm(name, old, new, label):
    mutate('theorem', name, [(old, new)], label)


# Compare boundary, byte lane, store operand order, exit bit
thm('fe_rLoadHit', 'ws_w64 Z -> paLT E Z ->', 'ws_w64 Z -> paLT E (ms Z) ->', 'loadHit-boundary')
thm('fe_rLoadMiss', '~ paLT E Z', '~ paLT (ms E) Z', 'loadMiss-boundary')
thm('fe_rLoadHit', 'pMul B u100000000 = Bw', 'B = Bw', 'loadHit-lane')
mutate('theorem', 'fe_rStoreHit', [('fe_cl w fe_hOS SP1 Vw', 'fe_cl w fe_hOS SP2 Vw'),
                                   ('fe_cl w fe_hOS SP2 Xw', 'fe_cl w fe_hOS SP1 Xw')], 'storeHit-operands')
thm('fe_rStoreHit', 'ws_rem V word_mod8 = Bs', 'ws_rem Vw word_mod8 = Bs', 'storeHit-lane')
thm('fe_rStoreHit', 'fe_go o (fe_cfg R SP2 FP CP U d)', 'fe_go o (fe_cfg R SP1 FP CP U d)', 'storeHit-pops-one')
thm('fe_rStoreMiss', 'fe_exit word_V c1 o', 'fe_exit word_V cz o', 'storeMiss-exit-bit')
thm('fe_rLoadMiss', 'fe_exit word_V c1 o', 'fe_exit word_V cz o', 'loadMiss-exit-bit')
thm('fe_rLoadWrap', 'paLT Z (ms u100000000)', 'paLT Z (ms (ms u100000000))', 'wrap-size')
thm('fe_stAway', '~ J = E ->', '', 'away-drops-distinct')
thm('fe_stHb', 'fe_hb d E B', 'fe_hb d (ms E) B', 'stored-address')
thm('fe_stReload', 'fe_hb d E (Tb1 mz)', 'fe_hb d E (Tb1 u80)', 'reload-257')
thm('fe_rReload', 'pMul (Tb1 mz) u100000000', 'pMul (Tb1 u80) u100000000', 'reload-run-257')
thm('fe_hzLe', 'paLT (ws_memSize M) (ms u100000000)', 'paLT (ws_memSize M) u100000000', 'size-strict')
thm('fe_errorIff', '<-> ~ ws_valid M', '<-> ~ (ws_valid M /\\ ws_fits M)', 'accept-needs-fits')
mutate('def', 'fe_tLoad', [('(ir_op ir_fLtU64 (ir_pair ir_n1 (ir_pair cz cz))', '(ir_op ir_fLtU64 (ir_pair cz (ir_pair ir_n1 cz))')],
       'tLoad-compare-swapped')
mutate('def', 'fe_tStore', [('(ir_op ir_fShr32 (ir_pair ir_n8 cz) (ir_op ir_fTrunc8', '(ir_op ir_fShr32 (ir_pair ir_n7 cz) (ir_op ir_fTrunc8')],
       'tStore-value-slot')
thm('fe_xMilestone', 'fe_sim word_V ws_xMod fe_xProg ws_n8', 'fe_sim word_V ws_xMod fe_xProg ws_n7', 'legacy-budget-swap')
(out / 'extra-axiom.flat.mm0').write_text(spec + '\naxiom fe_cheat: $ fe_compile ws_xMod = fe_error $;\n')
print(f'{len(list(out.glob("*.flat.mm0")))} P2 controls written')
