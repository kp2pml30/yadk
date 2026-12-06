import sys, re
# usage: deps.py FILE root1 root2 ...  -> prints the items (line ranges) in the dependency closure of the roots
path = sys.argv[1]; roots = sys.argv[2:]
lines = open(path).read().split('\n')
starts = []
pend = None
for i, l in enumerate(lines):
    if l.startswith('--|'):
        if pend is None: pend = i
        continue
    if re.match(r'(pub |local )?(theorem|def|axiom|term)\b', l) or l.startswith('do {') or l.startswith('import'):
        starts.append(pend if pend is not None else i)
    pend = None if not l.startswith('--|') else pend
starts.append(len(lines))
items = []
for a, b in zip(starts, starts[1:]):
    text = '\n'.join(lines[a:b])
    names = set()
    for m in re.finditer(r'^(?:pub |local )?(?:theorem|def|axiom|term)\s+(\w+)', text, re.M): names.add(m.group(1))
    for m in re.finditer(r'\(def \(?(\w[\w-]*)', text): names.add(m.group(1))
    items.append((a, b, names, set(re.findall(r'[A-Za-z_][\w-]*', text))))
owner = {}
for k, it in enumerate(items):
    for n in it[2]: owner.setdefault(n, k)
need = set(); todo = [owner[r] for r in roots]
while todo:
    k = todo.pop()
    if k in need: continue
    need.add(k)
    for t in items[k][3]:
        if t in owner and owner[t] != k and owner[t] < k: todo.append(owner[t])
        elif t in owner and owner[t] > k: print('FORWARD?', t, file=sys.stderr)
for k in sorted(need):
    a, b, names, _ = items[k]
    print(a + 1, b, ' '.join(sorted(names)) or lines[a][:40])
