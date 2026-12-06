import sys
# usage: fixp.py FILE NAME DELTA -> prints the last line of theorem NAME with DELTA closing parens removed (for manual Edit)
F, name, d = sys.argv[1], sys.argv[2], int(sys.argv[3])
L = open(F).read().split('\n')
i = [k for k, l in enumerate(L) if l.startswith('theorem ' + name + ' ') or l.startswith('pub theorem ' + name + ' ')][0]
k = i
while not L[k].endswith(';'): k += 1
print(L[k])
