"""Proof-stream bytes per statement of an .mmb (needs the debugging index).

Usage: python3 -I mmbsize.py FILE.mmb [TOP] [PREFIX]  -- TOP largest statements, totals by name family
"""
import re
import struct
import sys
from collections import Counter


def main():
    b = open(sys.argv[1], 'rb').read()
    top = int(sys.argv[2]) if len(sys.argv) > 2 else 30
    pre = sys.argv[3] if len(sys.argv) > 3 else ''
    _, _, nsorts, _, nterms, nthms, _, _, p_proof, _, p_index = struct.unpack_from('<4sBBHIIIIIIQ', b, 0)
    n = struct.unpack_from('<Q', b, p_index)[0]
    names = None
    for i in range(n):
        ty, _, ptr = struct.unpack_from('<4sIQ', b, p_index + 8 + 16 * i)
        if ty == b'Name':
            names = ptr
    ents = []
    for i in range(nsorts + nterms + nthms):
        pp, pn = struct.unpack_from('<QQ', b, names + 16 * i)
        nm = b[pn:b.index(b'\0', pn)].decode()
        if i >= nsorts:
            ents.append((pp, nm))
    ents.sort()
    end = p_index
    sizes = [(ents[i + 1][0] if i + 1 < len(ents) else end) - p for i, (p, _) in enumerate(ents)]
    rows = [(s, nm) for s, (_, nm) in zip(sizes, ents) if nm.startswith(pre)]
    print(f'file {len(b)} B, proof stream {end - p_proof} B, {len(rows)} statements, {sum(s for s, _ in rows)} B selected')
    fam = Counter()
    cnt = Counter()
    for s, nm in rows:
        k = re.sub(r'\d+', '#', nm)
        fam[k] += s
        cnt[k] += 1
    for k, s in fam.most_common(top):
        print(f'{s:>12} {cnt[k]:>6} {k}')
    print('--')
    for s, nm in sorted(rows, reverse=True)[:top]:
        print(f'{s:>12} {nm}')


if __name__ == '__main__':
    main()
