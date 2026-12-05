"""Count distinct MM1 source modules reached by the named public endpoints."""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def closure(paths):
    seen = {}
    while paths:
        p = paths.pop().resolve()
        if p in seen:
            continue
        text = p.read_text()
        seen[p] = (len(text.splitlines()), len(re.findall(r'(?m)^(?:pub |local )?theorem\s', text)),
                   len(re.findall(r'(?m)^(?:local )?def\s', text)))
        paths.extend(p.parent / ref for ref in re.findall(r'(?m)^import "([^"]+)";', text))
    return seen


if __name__ == '__main__':
    data = closure([ROOT / (s + '.mm1') for s in sys.argv[1:]])
    for path, row in sorted(data.items()):
        print(path.relative_to(ROOT), *row, sep='\t')
    nonbase = [r for p, r in data.items() if p != ROOT / 'basis/set.mm1']
    print('NEW incl retargeted/generated', *map(sum, zip(*nonbase)), sep='\t')
