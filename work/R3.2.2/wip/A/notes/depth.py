import sys,re
s=open(sys.argv[1]).read(); i=s.index(sys.argv[2]); j=s.index('\n\n',i)
for l in s[i:j].split('\n'):
    t=re.sub(r'\$[^$]*\$','',l)
    print(t.count('(')-t.count(')'), l.strip()[:70])
