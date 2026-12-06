import sys
F='wip/S2/bk/flow.mm1' if len(sys.argv)<3 else sys.argv[2]
L=open(F).read().split('\n')
for name in sys.argv[1].split(','):
    i=[k for k,l in enumerate(L) if (l.startswith('theorem '+name+' ') or l.startswith('pub theorem '+name+' '))][0]
    j=i
    while not L[j].endswith('$ ='): j+=1
    k=j+1
    while not L[k].endswith(';'): k+=1
    s='\n'.join(L[j+1:k+1]); print(name, s.count('(')-s.count(')'))
