from nf import *
import sys
N=int(sys.argv[1]); B=int(sys.argv[2])
NF=nf_enum(N)
for n in range(1,N+1):
    bad=[]
    for u in NF[n]:
        ev=Ev(B)
        try: ev.apply(u,u)
        except Budget as e: bad.append((show(u),str(e)))
    print(n,len(NF[n]),len(bad),bad[:10],flush=True)
