import sys
lines=open(sys.argv[1]).read().split('\n')
a,b=int(sys.argv[2]),int(sys.argv[3])
s='\n'.join(lines[a-1:b])
d=0
for i,c in enumerate(s):
  if c=='(':d+=1
  elif c==')':d-=1
  if d<0: print('neg at line',a+s[:i].count('\n')); break
print('final',d)
