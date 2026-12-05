"""Build closed ordinals by certified powers of von Neumann successor."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def generate(dir):
    import os
    ref = os.path.relpath(HERE / 'succ', dir)
    out = {e: [f'import "{ref}.{e}";\n'] for e in ('mm0', 'mm1')}

    def define(s):
        for parts in out.values():
            parts.append(s + ';')

    def theorem(s, proof, public=True):
        if public:
            out['mm0'].append('theorem ' + s + ';')
        out['mm1'].append(('pub ' if public else '') + 'theorem ' + s + " =\n  '" + proof + ';')

    theorem('ordinalAt (a b k: set): $ zSucc a b -> (k es. b <-> k es. a \\/ k =s a) $',
            '(!! get i @ bi1d @ bieqd elemEq (bitrd (oreq1d elemEq) (oreq2d eqeq1)))', False)
    theorem('advanceIn1 (a b: set): $ zSucc a b -> a es. b $', '(mpbiri (orr eqid) ordinalAt)', False)
    theorem('retain1 (a b k: set): $ zSucc a b -> k es. a -> k es. b $', '(syl5 orl @ bi2d ordinalAt)', False)
    for width in (2, 4, 8, 16, 32, 64, 128, 256):
        half = width // 2
        rel = 'zSucc' if half == 1 else f'advance{half}'
        exists = 'successorExists' if half == 1 else f'total{half}'
        define(f'def advance{width} (a b .m: set): wff = $ E. m ({rel} a m /\\ {rel} m b) $')
        theorem(f'join{width} (a b: set) {{m: set}}: $ {rel} a m -> {rel} m b -> advance{width} a b $',
                '(exp @ !! iex m)', False)
        theorem(f'total{width} (a: set) {{b: set}}: $ E. b advance{width} a b $',
                f'(!! eex m (mpi (!! {exists} b) @ !! eximd b @ !! join{width} m) (!! {exists} m))')
        theorem(f'advanceIn{width} (a b: set): $ advance{width} a b -> a es. b $',
                f'(!! eex m @ sylc retain{half} anr (Lsyl advanceIn{half} anl))', False)
        theorem(f'retain{width} (a b k: set): $ advance{width} a b -> k es. a -> k es. b $',
                f'(!! eex m @ exp @ Lmpd (sylc retain{half} anll anr) (Lsyl retain{half} anlr))', False)
    define('def ordinal256 (m .e: set): wff = $ E. e (zEmpty e /\\ advance256 e m) $')
    define('def octet (x .m: set): wff = $ E. m (ordinal256 m /\\ x es. m) $')
    theorem('emptyIsOctet {e: set}: $ zEmpty e -> octet e $',
            '(mpi (!! total256 m) @ !! eximd m @ exp @ iand (!! iex e) (Lsyl advanceIn256 anr))')
    define('def octetCons (h t l: set): wff = $ octet h /\\ zOp h t l $')
    theorem('consTotal (h t: set) {l: set}: $ octet h -> E. l octetCons h t l $',
            '(mpi (!! orderedPairExists l) @ !! eximd l ian)')
    define('def oneZero (l .e: set): wff = $ E. e (zEmpty e /\\ octetCons e e l) $')
    theorem('packZero {e: set} (l: set): $ zEmpty e -> octetCons e e l -> oneZero l $',
            '(exp @ !! iex e)', False)
    theorem('oneZeroExists {l: set}: $ E. l oneZero l $',
            '(!! eex e (Lmpd (Lsyl (!! consTotal l) (!! emptyIsOctet e)) (!! eximd l @ !! packZero e)) (!! emptySet e))')
    dir.mkdir(exist_ok=False)
    for ext, parts in out.items():
        (dir / ('octets.' + ext)).write_text('\n'.join(parts) + '\n')


if __name__ == '__main__':
    generate(Path(sys.argv[1]).resolve())
