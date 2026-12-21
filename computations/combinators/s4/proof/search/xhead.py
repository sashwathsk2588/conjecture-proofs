from nf import *
import sys
N=int(sys.argv[1])
NF=nf_enum(N)
x=var('x')
cnt=0
for n in range(1,N+1):
    for Q in NF[n]:
        ev=Ev(3000)
        try: r=ev.apply(Q,x)
        except Budget: continue
        hs=[NODES[t][1] for t in subterms(r) if NODES[t][0]=='x' and NODES[t][1]]
        if hs:
            cnt+=1
            if cnt<=25: print(n, shows(Q), ' => ', shows(r,{x:'x'},200))
print(cnt)
