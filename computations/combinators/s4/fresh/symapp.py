"""Normal forms of u x y z (u normal form, x y z variables): catalog variable-headed subterms
   v A1..Ak in which v also occurs inside some Ai (self-handback shape). Exploration only."""
import sys,time
sys.path.insert(0,'../proof/search')
import nf as NF
N=int(sys.argv[1]); K=int(sys.argv[2]); BUD=int(sys.argv[3])
nfs=NF.nf_enum(N)
V=[NF.var(c) for c in 'xyzw'][:K]
_oc={}
def occ(v,u):
    k=(v,u);c=_oc.get(k)
    if c is None:
        h,a=NF.NODES[u]; c=(u==v) or any(occ(v,b) for b in a); _oc[k]=c
    return c
def walk(u,seen):
    if u in seen: return
    seen.add(u)
    for b in NF.NODES[u][1]: walk(b,seen)
memo={}
res=[]
for s in range(1,N+1):
    for u in nfs[s]:
        if len(NF.NODES[u][1])+K<5: continue
        ev=NF.Ev(BUD,memo)
        try: w=ev.app(u,*V)
        except NF.Budget as e:
            res.append((s,u,'DIVERGE?'));continue
        seen=set();walk(w,seen)
        hits=[]
        for t in seen:
            h,a=NF.NODES[t]
            if h in 'xyzw' and a:
                v=NF.var(h)
                if any(occ(v,b) for b in a): hits.append(t)
        if hits:
            res.append((s,u,hits))
print('N',N,'K',K,'count',len(res))
for s,u,h in res[:80]:
    if h=='DIVERGE?': print(s,NF.show(u),'DIVERGE?');continue
    print(s,NF.show(u),'|',NF.leaves(min(h,key=NF.leaves)),NF.shows(min(h,key=NF.leaves),lim=200))
