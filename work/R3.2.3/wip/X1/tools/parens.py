import sys
# print depth at the start of each line between two line numbers (strings and -- comments ignored)
p, a, b = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
d = 0
for n, line in enumerate(open(p), 1):
    if a <= n <= b:
        print(f'{n:4} {d:3} {line.rstrip()[:110]}')
    code = line.split('--')[0] if line.lstrip().startswith('--') or ' -- ' in line else line
    instr = False
    for ch in code:
        if ch == '$':
            instr = not instr
        elif not instr:
            d += (ch == '(') - (ch == ')')
