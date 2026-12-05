"""Exhibit a single set whose membership tracks circuit and literal bit masks."""
from pathlib import Path
from os.path import relpath
import sys
from word import HERE,bits,lit,conj,call,corpus
from circuit import emit
from bench import invoke,RS,C


def main(d):
    d.mkdir(exist_ok=False); pairs=corpus('dense',1); emit(d/'net','mul',pairs)
    tags=[f't{i}' for i in range(64)]; vals=[f'b{i}' for i in range(64)]; actual=[f'w0Out{i}' for i in range(64)]; result=bits(pairs[0][0]*pairs[0][1],64)
    tj=' '.join(tags); bj=' '.join(vals)
    mask=conj([f'(z =s {t} /\\ {b})' for t,b in zip(tags,vals)],lambda a,b:f'({a} \\/ {b})')
    defs=[f'def bitMask (z {tj}: set) ({bj}: wff): wff = $ {mask} $;',
          f'def bitPack (d w {tj}: set) ({bj}: wff) {{.z: set}}: wff = $ A. z (z es. w <-> z es. d /\\ bitMask z {tj} {bj}) $;']
    goal=f'theorem productAsSet (d {tj}: set) {{w: set}}: $ E. w (bitPack d w {tj} {" ".join(actual)} /\\ bitPack d w {tj} {" ".join(map(lit,result))}) $'
    helper='''theorem packCong (d: set) {w z: set} (P Q: wff z) (h: $ P <-> Q $):
  $ E. w ((A. z (z es. w <-> z es. d /\\ P)) /\\ A. z (z es. w <-> z es. d /\\ Q)) $ =
  '(eximi (iand Lid (alimi @ syl6bb (aneq2i h) Lid)) (! separate d w z P));'''
    ps=[]
    for i,v in enumerate(result):
        proof='wResult0'
        for k in reversed(range(6)): proof=call('anri' if i>>k&1 else 'anli',proof)
        ps.append(call('aneq2i',call('bith' if v else 'binth',proof,'tru' if v else 'wNZ')))
    proof=conj(ps,lambda a,b:call('oreqi',a,b));
    for ext in ['mm0','mm1']:
        imports=[f'import "{relpath(HERE.parent/"library"/f"sets.{ext}",d)}";',f'import "net/circuit.{ext}";']; end=[goal+';'] if ext=='mm0' else [helper,'pub '+goal+" = '(!! packCong w z "+proof+');']; (d/f'pack.{ext}').write_text('\n'.join(imports+defs+end)+'\n')
    invoke([RS,'compile','-W','-s',d/'pack.mm1',d/'pack.mmb'],d/'compile.log'); invoke([RS,'join',d/'pack.mm0',d/'flat.mm0'],d/'join.log'); flat=(d/'flat.mm0').read_bytes(); invoke([C,d/'pack.mmb'],d/'check.log',flat)
    old=' '.join(map(lit,result)); new=' '.join(map(lit,[1-result[0]]+result[1:])); wrong=flat.replace(old.encode(),new.encode()); assert wrong!=flat
    _,rc=invoke([C,d/'pack.mmb'],d/'wrong-bit.log',wrong,False); print('Checked productAsSet:',(d/'pack.mmb').stat().st_size,'bytes; wrong literal mask exit',rc)


if __name__=='__main__': main(Path(sys.argv[1]))
