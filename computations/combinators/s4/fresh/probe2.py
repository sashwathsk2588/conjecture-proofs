from hc import *
import sys
t=parse("XXX(XXX)XXXXXXXX")
names={}
def nm(a):
    if a not in names: names[a]='t%d'%len(names)
    return names[a]
for i in range(int(sys.argv[1])):
    print(i,len(NODES[t][1]),' '.join(nm(a) for a in NODES[t][1]))
    t=hstep(t)
inv={v:k for k,v in names.items()}
for k in sorted(names.values(),key=lambda s:int(s[1:]))[:int(sys.argv[2])]:
    a=inv[k]; print(k, size(a), 'X '+' '.join(names.get(b,'#%d'%b) for b in NODES[a][1]))
