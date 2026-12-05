"""Full-width edge endpoints and stale-proof controls, using fresh output only."""
import sys
from pathlib import Path
from bench import invoke, RS, C
from circuit import emit


def main(out):
    out.mkdir(exist_ok=False); mask=(1<<64)-1
    for op,inputs in [('add',[(mask,1),(0,0),(1<<63,1<<63)]),('mul',[(mask,mask),(0,mask),(1,1)])]:
        d=out/op; emit(d, op,inputs)
        invoke([RS,'compile','-W','-s',d/'circuit.mm1',d/'circuit.mmb'],d/'compile.log')
        invoke([RS,'join',d/'circuit.mm0',d/'flat.mm0'],d/'join.log')
        invoke([C,d/'circuit.mmb'],d/'check.log',(d/'flat.mm0').read_bytes())
        wrong=(d/'circuit.mm1').read_text().replace('def w0X0: wff = $ T. $;', 'def w0X0: wff = $ wZero $;',1)
        assert wrong!=(d/'circuit.mm1').read_text(); (d/'wrong-input.mm1').write_text(wrong)
        _,rs=invoke([RS,'compile','-W','-s',d/'wrong-input.mm1',d/'wrong-input.mmb'],d/'wrong-input.log',success=False)
        print(f'{op}: {len(inputs)} endpoints verified; changed operand pin with original proofs rejected ({rs})')


if __name__=='__main__': main(Path(sys.argv[1]))
