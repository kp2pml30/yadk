"""Inventory the referenced proof labels of a pinned external Metamath proof slice."""
import collections
import re
from pathlib import Path


def database(path):
    text = re.sub(r'\$\(.*?\$\)', ' ', path.read_text(), flags=re.S)
    index = {}
    for label, kind, body in re.findall(r'(\S+)\s+\$([ap])\s+(.+?)\s+\$\.', text, re.S):
        stmt, _, proof = body.partition('$=')
        labels = proof.split()
        if labels and labels[0] == '(':
            labels = labels[1:labels.index(')')]
        index[label] = (kind, stmt.split()[0], set(labels))
    return index


def closure(index, roots):
    seen = set()
    todo = list(roots)
    while todo:
        label = todo.pop()
        if label not in seen:
            seen.add(label)
            todo.extend(k for k in index[label][2] if k in index and k not in seen)
    return seen


if __name__ == '__main__':
    index = database(Path(__file__).with_name('set.mm'))
    for roots in [('opth',), ('omex',), ('fr0g', 'frsuc'), ('opth', 'omex', 'fr0g', 'frsuc', 'peano5'), ('opth', 'omex', 'fr0g', 'frsuc', 'peano5', 'axinf2')]:
        used = closure(index, roots)
        counts = collections.Counter((index[k][0], index[k][1]) for k in used)
        print(' '.join(roots), len(used), counts, 'ax-ac' in used, sorted(k for k in used if k.startswith('ax-')))
