"""Search head loops  s v1..vk ->+ (s v1..vk)[sigma] Delta  with s a closed spine (normal-form args), k variables.
Exploration only."""
import sys
sys.path.insert(0,'../proof/search')
import nf as NF
from hc import *
N=int(sys.argv[1]); BUD=int(sys.argv[2]); KMAX=int(sys.argv[3])
nfs=NF.nf_enum(N)
conv={}
def cv(u):
    r=conv.get(u)
    if r is None:
        h,a=NF.NODES[u]; r=mk(h,tuple(cv(b) for b in a)); conv[u]=r
    return r
byS={s:[cv(u) for u in nfs[s]] for s in nfs}
VARS=[var(c) for c in 'abcdefg']
VS=set(VARS)
def match(p,t,sub):
    if p in VS:
        if p in sub: return sub[p]==t
        sub[p]=t; return True
    if p==t: return True
    hp,ap=NODES[p]; ht,at=NODES[t]
    if hp!=ht or len(ap)!=len(at): return False
    return all(match(x,y,sub) for x,y in zip(ap,at))
def run(start):
    pats=[]
    t=start
    for j in range(BUD):
        h,a=NODES[t]
        if h!='X' or len(a)<5: return None
        if a[2] in VS: return None
        for (i,pa) in pats:
            if len(pa)<=len(a):
                sub={}
                if all(match(x,y,sub) for x,y in zip(pa,a)):
                    return (i,j)
        if j<12: pats.append((j,a))
        t=hstep(t)
    return 'budget'
found=[];bud=[]
def rec(pref,rem):
    if pref:
        for k in range(0,KMAX+1):
            if len(pref)+k>=5:
                st=mk('X',tuple(pref)+tuple(VARS[:k]))
                r=run(st)
                if r=='budget': bud.append(st)
                elif r: found.append((st,r))
    if rem==0: return
    for s in range(1,rem+1):
        for a in byS[s]:
            pref.append(a);rec(pref,rem-s);pref.pop()
rec([],N-1)
print('N',N,'loops',len(found),'budget',len(bud))
for st,r in found[:50]: print('LOOP',r,show(st))
for st in bud[:30]: print('BUD',show(st))
