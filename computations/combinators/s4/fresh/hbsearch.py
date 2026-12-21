"""Search closed b (spine of normal forms) such that head reduction of  b x y r [s t]  reaches a spine
   [p, q, r, A, B, X p q r, ...]  with p,q closed.  Then t_n = M_n A B M_n (M_{n+1} = X p q M_n, M_0=b)
   satisfies t_n ->+ t_{n+1}[...] Delta.   Exploration only."""
import sys,time
sys.path.insert(0,'../proof/search')
import nf as NF
from hc import *
N=int(sys.argv[1]); BUD=int(sys.argv[2]); KV=int(sys.argv[3])
nfs=NF.nf_enum(N)
conv={}
def cv(u):
    r=conv.get(u)
    if r is None:
        h,a=NF.NODES[u]; r=mk(h,tuple(cv(b) for b in a)); conv[u]=r
    return r
byS={s:[cv(u) for u in nfs[s]] for s in nfs}
x,y,r,s,t=[var(c) for c in 'xyrst']
VS={x,y,r,s,t}
_cl={}
def closed(u):
    c=_cl.get(u)
    if c is None:
        h,a=NODES[u]; c=(h=='X') and all(closed(b) for b in a); _cl[u]=c
    return c
def run(st):
    u=st
    for j in range(BUD):
        h,a=NODES[u]
        if h!='X' or len(a)<5: return None
        if len(a)>=6 and a[2]==r and closed(a[0]) and closed(a[1]) and a[5]==mk('X',(a[0],a[1],r)):
            return j
        if a[2] in VS: return None
        u=hstep(u)
    return None
def spines(total,maxlen):
    if total==0: yield (); return
    if maxlen==0: return
    for sz in range(1,total+1):
        for a in byS[sz]:
            for rest in spines(total-sz,maxlen-1): yield (a,)+rest
T0=time.time();n=0;hits=0
tails=[(x,y,r),(x,y,r,s),(x,y,r,s,t)][:KV]
for tot in range(1,N+1):
    for sp in spines(tot,8):
        for tl in tails:
            n+=1
            j=run(mk('X',sp+tl))
            if j is not None:
                hits+=1; print('HIT',j,show(mk('X',sp)),'| tail',len(tl),flush=True)
print('N',N,'tried',n,'hits',hits,time.time()-T0)
