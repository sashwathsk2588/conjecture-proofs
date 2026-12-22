import sys
from backsearch import *
from fwdback import fwd
depth=int(sys.argv[1]); cap=int(sys.argv[2])
start=ap(U,'a','b','c')
seen={start}; layer=[start]; allt=[start]
for d in range(depth):
    nxt=[]
    for t in layer:
        for s in fwd(t):
            if s not in seen and size(s)<=cap: seen.add(s); nxt.append(s)
    layer=nxt; allt+=nxt
print('forward terms',len(allt))
best,out=search(allt,cap+10,0,limit=3_000_000)
print('explored',len(out))
by={}
for s,t in out: by.setdefault(s,[]).append(t)
for s in sorted(by)[:5]:
    print(s,len(by[s]))
    for t in by[s][:5]: print('   ',show(t))
