"""Compare elaborated proof sizes of the PA ring slice with their ZF replays (tree and shared-DAG nodes)."""
import sys
sys.dont_write_bytecode = True
from transport import BITS, RING, D, source


def tree(n):
    return 1 + sum(tree(c) for c in n[1:]) if isinstance(n, list) else 1


def dag(n, seen):
    key = repr(n)
    if key in seen: return 0
    seen.add(key)
    return 1 + sum(dag(c, seen) for c in n[1:]) if isinstance(n, list) else 1


def sizes(ds, prefix=''):
    out = {}
    for n in RING + BITS:
        _, _, _, (_, p) = ds[prefix + n]
        out[n] = (tree(p), dag(p, set()))
    return out


def main():
    pa = sizes(source(RING + BITS))
    zf = sizes(source(['D' + n for n in RING + BITS], D / 'ring.mm1'), 'D')
    print('theorem\tPA_tree\tPA_dag\tZF_tree\tZF_dag\ttree_x\tdag_x')
    tot = [0, 0, 0, 0]
    for n in RING + BITS:
        a, b = pa[n]; c, d = zf[n]
        tot = [x + y for x, y in zip(tot, (a, b, c, d))]
        print(f'{n}\t{a}\t{b}\t{c}\t{d}\t{c/a:.2f}\t{d/b:.2f}')
    print(f'TOTAL\t{tot[0]}\t{tot[1]}\t{tot[2]}\t{tot[3]}\t{tot[2]/tot[0]:.2f}\t{tot[3]/tot[1]:.2f}')


if __name__ == '__main__': main()
