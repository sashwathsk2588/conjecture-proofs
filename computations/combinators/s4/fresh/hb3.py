"""b x y G (G = vars, r at index j of G): normal-order reduce, look for any subterm with spine
   [p,q,r,al,be] ++ G'  with G'[j] == X p q r, p,q closed, len(G')>=len(G).   Exploration only."""
import sys,time
sys.path.insert(0,'../proof/search')
import nf as NF
from hc import *
N=int(sys.argv[1]); BUD=int(sys.argv[2])
nfs=NF.nf_enum(N)
conv={}
def cv(u):
    r=conv.get(u)
    if r is None:
        h,a=NF.NODES[u]; r=mk(h,tuple(cv(b) for b in a)); conv[u]=r
    return r
byS={s:[cv(u) for u in nfs[s]] for s in nfs}
x,y,r,s,t=[var(c) for c in 'xyrst']
_cl={}
def closed(u):
    c=_cl.get(u)
    if c is None:
        h,a=NODES[u]; c=(h=='X') and all(closed(b) for b in a); _cl[u]=c
    return c
NORMAL=set()
def nstep(u):
    if u in NORMAL: return None
    h,a=NODES[u]
    if h=='X' and len(a)>=5: return hstep(u)
    for i,b in enumerate(a):
        b2=nstep(b)
        if b2 is not None: return mk(h,a[:i]+(b2,)+a[i+1:])
    NORMAL.add(u); return None
def check_new(lo,hi,j,glen):
    for u in range(lo,hi):
        h,a=NODES[u]
        if h=='X' and len(a)>=5+glen and a[2]==r and closed(a[0]) and closed(a[1]):
            if a[5+j]==mk('X',(a[0],a[1],r)): return u
    return None
GS=[((r,),0),((r,s),0),((s,r),1),((r,s,t),0),((s,r,t),1)]
def run(b):
    out=[]
    for G,j in GS:
        u=mk('X',NODES[b][1]+(x,y)+G)
        lo=len(NODES)
        for k in range(BUD):
            u2=nstep(u)
            if u2 is None: break
            u=u2
            hi=len(NODES)
            w=check_new(lo,hi,j,len(G)); lo=hi
            if w is not None: out.append((G,j,k)); break
            if len(NODES)>3_000_000: return out
    return out
def spines(total,maxlen):
    if total==0: yield (); return
    if maxlen==0: return
    for sz in range(1,total+1):
        for a in byS[sz]:
            for rest in spines(total-sz,maxlen-1): yield (a,)+rest
T0=time.time();cnt=0
for tot in range(1,N+1):
    for sp in spines(tot,4):   # b is a normal form X c1..ck, k<=4
        cnt+=1
        b=mk('X',sp)
        o=run(b)
        if o: print('HIT',show(b),o,flush=True)
    print('size',tot,'done',cnt,time.time()-T0,flush=True)
    if len(NODES)>2_000_000:
        NODES_reset=True
