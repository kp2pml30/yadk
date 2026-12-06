import re, sys
# paren balance of each top-level statement (theorem / axiom / def / do) of an .mm1 file
lines = open(sys.argv[1]).read().split('\n')
starts = [i for i, l in enumerate(lines) if re.match(r'^(pub |local )?(theorem|axiom|def|do|import|--\|)', l)] + [len(lines)]
for a, b in zip(starts, starts[1:]):
  if lines[a].startswith('--|'): continue
  s = '\n'.join(l.split('--')[0] if not l.lstrip().startswith('--|') else '' for l in lines[a:b])
  d = sum(1 for c in s if c == '(') - sum(1 for c in s if c == ')')
  if d: print(a + 1, d, lines[a][:60])
