"""General loop search: u v1..vk ->+ C[u s1..sk ...] (u normal form, vi variables, si arbitrary).
Normal-order reduction; every created node is checked for spine prefix spine(u) with >=k further args.
Any hit is a genuine looping term.  Exploration only."""
import sys,time
sys.path.insert(0,'../proof/search')
import nf as NF
import hc
from hc import *
N=int(sys.argv[1]); BUD=int(sys.argv[2]); K=int(sys.argv[3]); NC=int(sys.argv[4]) if len(sys.argv)>4 else 2_000_000
nfs=NF.nf_enum(N)
conv={}
def cv(u):
    r=conv.get(u)
    if r is None:
        h,a=NF.NODES[u]; r=mk(h,tuple(cv(b) for b in a)); conv[u]=r
    return r
NORMAL=set()
VV=[var(c) for c in 'vwyz']
def reset():
    hc.NODES.clear(); hc.TABLE.clear(); conv.clear(); NORMAL.clear(); hc._S.clear()
    hc.mk('X',()); VV[:]=[hc.var(c) for c in 'vwyz']
def nstep(u):
    if u in NORMAL: return None
    h,a=NODES[u]
    if h=='X' and len(a)>=5: return hstep(u)
    for i,b in enumerate(a):
        b2=nstep(b)
        if b2 is not None: return mk(h,a[:i]+(b2,)+a[i+1:])
    NORMAL.add(u); return None
hits=0;T0=time.time();cnt=0;over=0
for s in range(1,N+1):
    for uN in nfs[s]:
        if len(NODES)>NC: reset()
        u=cv(uN); su=NODES[u][1]; L=len(su)
        for k in range(1,K+1):
            if L+k<5: continue
            cnt+=1
            t=mk('X',su+tuple(VV[:k])); lo=len(NODES); found=None
            for st in range(BUD):
                t2=nstep(t)
                if t2 is None: break
                t=t2; hi=len(NODES)
                for w in range(lo,hi):
                    h,a=NODES[w]
                    if h=='X' and len(a)>=L+k and a[:L]==su: found=st+1;break
                lo=hi
                if found: break
            else:
                over+=1; print('OVER',k,NF.show(uN),flush=True)
            if found:
                hits+=1; print('LOOP',k,found,NF.show(uN),flush=True)
    print('size',s,'cnt',cnt,'over',over,'hits',hits,round(time.time()-T0,1),flush=True)
