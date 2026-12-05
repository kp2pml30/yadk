import re,sys
s=open(sys.argv[1]).read()
# split into top-level statements by ';' at depth 0 outside $...$
blocks=re.split(r'\n(?=(?:pub |local )?(?:theorem|axiom|def|do)\b)', s)
for b in blocks:
    t=re.sub(r'\$[^$]*\$','',b)
    t=re.sub(r'--[^\n]*','',t)
    o,c=t.count('('),t.count(')')
    if o!=c:
        print(b.split('\n')[0][:80], o, c)
