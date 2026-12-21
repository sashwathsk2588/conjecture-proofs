from nf import *
import sys
N=int(sys.argv[1]); B=int(sys.argv[2]); k=int(sys.argv[3])
NF=nf_enum(N)
vs=[var(c) for c in 'abcd'[:k]]
for n in range(1,N+1):
    bad=[]
    for u in NF[n]:
        ev=Ev(B)
        try: ev.app(u,*vs)
        except Budget as e: bad.append(show(u))
    print(n,len(NF[n]),len(bad),bad[:8],flush=True)
