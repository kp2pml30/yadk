import sys,re
def stmts(path):
    s=open(path).read()
    out={}
    for m in re.finditer(r'(axiom|pub theorem)\s+(\w+)(.*?\$.*?\$)',s,re.S):
        out[m.group(2)]=(m.group(1),' '.join(m.group(3).split()))
    return out
a=stmts(sys.argv[1]); b=stmts(sys.argv[2])
for k,(kind,st) in a.items():
    if k not in b: print('MISSING',k); continue
    kb,sb=b[k]
    print(k, kb, 'SAME' if st==sb else 'DIFF')
