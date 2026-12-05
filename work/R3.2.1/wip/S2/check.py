import re, sys
orig = open(sys.argv[1]).read(); new = open(sys.argv[2]).read()
names = re.findall(r'^axiom (lw_\w+)', orig, re.M)
bad = 0
for n in names:
    a = re.search(r'^axiom ' + n + r'( .*?\$);', orig, re.S | re.M).group(1)
    m = re.search(r'^(axiom|theorem) ' + n + r'( .*?\$)(;| =)', new, re.S | re.M)
    if not m or m.group(2) != a: print('MISMATCH', n); bad = 1
    else: print(m.group(1), n)
print('axioms:', len(re.findall(r'^axiom', new, re.M)), 'sorry:', new.count('sorry'))
sys.exit(bad)
