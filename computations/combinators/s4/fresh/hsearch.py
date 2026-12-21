"""Search closed spines X a1..ak (ai = distinct normal forms) with total leaves N for head-divergence."""
import sys
sys.path.insert(0,'../proof/search')
import nf as NF
from hc import *
N=int(sys.argv[1]); BUD=int(sys.argv[2])
nfs=NF.nf_enum(N-1)
# convert nf ids to hc ids
conv={}
def cv(u):
    r=conv.get(u)
    if r is None:
        h,a=NF.NODES[u]; r=mk(h,tuple(cv(b) for b in a)); conv[u]=r
    return r
byS={s:[cv(u) for u in nfs[s]] for s in nfs}
print('nf counts',{s:len(v) for s,v in byS.items()},flush=True)
cnt=0;div=[]
def rec(pref,rem):
    global cnt
    if rem==0:
        if len(pref)>=5:
            cnt+=1
            t=mk('X',tuple(pref));n=0
            while n<BUD:
                t2=hstep(t)
                if t2 is None: break
                t=t2;n+=1
            if n>=BUD: div.append((tuple(pref),len(NODES[t][1])))
        return
    for s in range(1,rem+1):
        for a in byS[s]:
            pref.append(a);rec(pref,rem-s);pref.pop()
rec([],N-1)
print('N',N,'spines',cnt,'headdiv',len(div))
for p,l in div[:200]: print(l, show(mk('X',p)))
