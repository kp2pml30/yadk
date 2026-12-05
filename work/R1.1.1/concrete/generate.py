"""Instantiate the fixed-width reading rules without repeating proof templates."""
from pathlib import Path

widths = (1, 8, 64)
ops = ('W', 'Num', 'Add', 'Sub', 'Lt', 'Byte')
arity = {'W': 1, 'Num': 2, 'Add': 3, 'Sub': 3, 'Lt': 2, 'Byte': 3}
rels = {op: f'word_{op.lower()}At' for op in ops}
rels['W'] = 'word_below'
payload = {op: f'word_{op.lower()}Payload' for op in ops}
payload['W'] = 'word_domain'
lines = ['import "zrows.mm1";', 'import "../encoding/empty.mm1";', '']
for op in ops:
    d, rel, pl = arity[op], rels[op], payload[op]
    if d == 2:
        lines += [f'def {pl} (M:class) (.a .b:set): class = $ word_graph a b ({rel} M a b) $;',
                  f'theorem {pl}At (M:class) (a b:set): $ yRun ({pl} M) a b <-> {rel} M a b $ =',
                  f"  (fresh '(!! word_runEval i j @ {rel}Cong anl anr));"]
    elif d == 3:
        lines += [f'def {pl} (M:class) (.a .b .c:set): class = $ word_triple a b c ({rel} M a b c) $;',
                  f'theorem {pl}At (M:class) (a b c:set): $ E. s (zOp b c s /\\ yRun ({pl} M) a s) <-> {rel} M a b c $ =',
                  f"  (fresh '(!! word_guard s (!! orderedPairExists s) @ bitrd (La1i (!! word_runEval i j @ !! word_tailCong y z anr ({rel}Cong anl (La1i eqid) (La1i eqid)))) (!! word_pairSplit y z @ {rel}Cong (La1i eqid) anl anr)));" ]
    branches = ' '.join(f'({pl} word_mod{w})' for w in widths)
    lines.append(f'def word_rows{op}: class = $ word_row {branches} $;')
lines += ['def word_V: class = $ word_model word_rowsW word_rowsNum word_rowsAdd word_rowsSub word_rowsLt word_zRows word_rowsByte $;', '']
for w in widths:
    for op in ops:
        d, rel, pl = arity[op], rels[op], payload[op]
        args = {1:'x', 2:'a b', 3:'a b c'}[d]
        ctx = f'({args}:set)'
        left = f'w{op} word_V c{w} {args}'
        right = f'{rel} word_mod{w} {args}'
        base = f'(bitrd word_read{op} word_row{w})'
        row = f'word_row{w}'
        if op == 'W':
            proof = f'bitrd {base} (La1i word_domainAt)'
        elif op == 'Num':
            ctx = '(L:class) (x:set)'
            left = f'wNum word_V c{w} L x'
            right = f'(word_below word_mod{w} x /\\ x = L)'
            proof = f'bitrd (!! word_readNum l t) @ bitrd (!! rexeqd l @ !! rexeqd t {row}) @ bitrd (La1i (!! exeqi l @ aneq2i {pl}At)) (La1i word_numClose)'
        elif d == 2:
            proof = f'bitrd (!! word_read{op} t) @ bitrd (!! rexeqd t {row}) (La1i {pl}At)'
        else:
            proof = f'bitrd (!! word_read{op} s t) @ bitrd (!! rexeqd s @ !! rexeqd t {row}) (La1i {pl}At)'
        lines += [f'pub theorem word_{op}{w} {ctx}: $ {left} <-> {right} $ =',
                  f"  (fresh '(!! word_whole n (!! word_tag{w}Set n) @ {proof}));"]
for i, u in enumerate(widths):
    for w in widths[i:]:
        lines += [f'pub theorem word_Zext{u}To{w} (a b:set): $ wZext word_V c{u} c{w} a b <-> word_zextAt word_mod{u} word_mod{w} a b $ =',
                  f"  (fresh '(!! word_threeSets i j k (!! word_tag{u}Set i) (!! word_tag{w}Set j) (!! word_keySet k i2 j2 (!! word_tag{u}Set i2) (!! word_tag{w}Set j2)) @ bitrd (Lsyl (!! word_readZext t) anr) @ bitrd (!! rexeqd t @ bitrd word_nestedAt @ bitrd (La1i word_select{u}) (Lsyl word_row{w} anlr)) (La1i word_zPayloadAt)));"]
lines.append("pub theorem word_OpEmpty (N K:class) (a b c:set): $ ~ wOp word_V N K a b c $ = (fresh 'word_emptyOp);")
Path(__file__).with_name('concrete.mm1').write_text('\n'.join(lines)+'\n')
