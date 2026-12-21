"""Families t_n = u (Q^n beta) v1..vk, Q m = X p q m. Normal-order reduce t_n and look for a created
   subterm with spine  spine(u) ++ [Q^{n+1} beta] ++ (>=k args).  Exploration only."""
import sys,time
sys.path.insert(0,'../proof/search')
import nf as NF
from hc import *
UL=int(sys.argv[1]); PL=int(sys.argv[2]); BL=int(sys.argv[3]); BUD=int(sys.argv[4]); K=int(sys.argv[5])
nfs=NF.nf_enum(max(UL,PL,BL))
conv={}
def cv(u):
    r=conv.get(u)
    if r is None:
        h,a=NF.NODES[u]; r=mk(h,tuple(cv(b) for b in a)); conv[u]=r
    return r
byS={s:[cv(u) for u in nfs[s]] for s in nfs}
VV=[var(c) for c in 'yzwv']
NORMAL=set()
def nstep(u):
    if u in NORMAL: return None
    h,a=NODES[u]
    if h=='X' and len(a)>=5: return hstep(u)
    for i,b in enumerate(a):
        b2=nstep(b)
        if b2 is not None: return mk(h,a[:i]+(b2,)+a[i+1:])
    NORMAL.add(u); return None
def nest(p,q,n,b):
    t=b
    for _ in range(n): t=mk('X',(p,q,t))
    return t
def reach(u,su,target,k):
    lo=len(NODES); L=len(su)
    for st in range(BUD):
        u2=nstep(u)
        if u2 is None: return None
        u=u2; hi=len(NODES)
        for w in range(lo,hi):
            h,a=NODES[w]
            if len(a)>=L+1+k and a[L]==target and a[:L]==su: return st+1
        lo=hi
    return None
import hc
def reset():
    hc.NODES.clear(); hc.TABLE.clear(); conv.clear(); NORMAL.clear(); hc._S.clear()
    hc.mk('X',())
    VV[:]=[hc.var(c) for c in 'yzwv']
usN=[u for s in range(1,UL+1) for u in nfs[s]]
psN=[u for s in range(1,PL+1) for u in nfs[s]]
bsN=[u for s in range(1,BL+1) for u in nfs[s]]
T0=time.time();tried=0
for uN in usN:
    if len(NODES)>3_000_000: reset()
    u=cv(uN); ps=[cv(x) for x in psN]; bs=[cv(x) for x in bsN]
    su=NODES[u][1]
    for k in range(1,K+1):
        if len(su)+1+k<5: continue
        for p in ps:
            for q in ps:
                for b in bs:
                    tried+=1
                    t1=mk('X',su+(nest(p,q,1,b),)+tuple(VV[:k]))
                    r1=reach(t1,su,nest(p,q,2,b),k)
                    if r1 is None: continue
                    t2=mk('X',su+(nest(p,q,2,b),)+tuple(VV[:k]))
                    r2=reach(t2,su,nest(p,q,3,b),k)
                    if r2 is None: continue
                    t3=mk('X',su+(nest(p,q,3,b),)+tuple(VV[:k]))
                    r3=reach(t3,su,nest(p,q,4,b),k)
                    print('HIT' if r3 else 'hit2',show(u),'|p',show(p),'|q',show(q),'|b',show(b),'k',k,r1,r2,r3,flush=True)
print('tried',tried,time.time()-T0)
