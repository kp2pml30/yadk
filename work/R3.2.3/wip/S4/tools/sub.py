import sys,re
# every top-level item (theorem/def) of A appears verbatim in B
a=open(sys.argv[1]).read(); b=open(sys.argv[2]).read()
for m in re.finditer(r'^((?:local )?(?:theorem|def) (\w+).*?)(?=^(?:--\||local |theorem|def|do|pub)|\Z)', a, re.M|re.S):
    print(m.group(2), 'OK' if m.group(1) in b else 'MISSING')
