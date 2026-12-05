import sys
s = open(sys.argv[1]).read()
i = s.index('theorem ' + sys.argv[2] + ' ')
j = s.index('\ntheorem', i + 1) if '\ntheorem' in s[i + 1:] else len(s)
t = s[i:j]
k = t.index('$ =') + 3; k = t.index('(', k)
d = 0
for n, c in enumerate(t[k:]):
    d += (c == '(') - (c == ')')
    if d == 0:
        print('closes, rest:', repr(t[k + n + 1:k + n + 20]))
        break
else:
    print('unclosed depth', d)
