from nf import *
import sys
N=int(sys.argv[1]); B=int(sys.argv[2])
# NFT[n] = distinct nfs of terms with n leaves
NFT={1:{X}}
ev=Ev(10**7)
for n in range(2,N+1):
    s=set()
    for m in range(1,n):
        for u in NFT[m]:
            for v in NFT[n-m]:
                s.add(ev.apply(u,v))
    NFT[n]=s
vs=[var('a'),var('b'),var('c')]
for n in range(1,N+1):
    res={1:[],2:[],3:[]}
    for u in NFT[n]:
        for k in (1,2,3):
            e=Ev(B)
            try: e.app(u,*vs[:k])
            except Budget: res[k].append(u); break
    print(n,len(NFT[n]),{k:len(v) for k,v in res.items()}, flush=True)
    for k in (1,2,3):
        for u in res[k][:40]: print('   k=%d'%k, leaves(u), len(subterms(u)), shows(u,None,150))
