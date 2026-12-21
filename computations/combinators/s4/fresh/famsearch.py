"""Search one-parameter families t_n = Tmpl[Q^n beta] (+ trailing vars) with head reduction t_n ->+ t_{n+1}[sigma] Delta.
Exploration only."""
import sys, itertools, time
sys.path.insert(0,'../proof/search')
import nf as NF
from hc import *
L=int(sys.argv[1]); QL=int(sys.argv[2]); BL=int(sys.argv[3]); J=int(sys.argv[4]); B=int(sys.argv[5])
nfs=NF.nf_enum(max(L,QL,BL,2))
conv={}
def cv(u):
    r=conv.get(u)
    if r is None:
        h,a=NF.NODES[u]; r=mk(h,tuple(cv(b) for b in a)); conv[u]=r
    return r
byS={s:[cv(u) for u in nfs[s]] for s in nfs}
VARS=[var(c) for c in 'abcdefg']; VS=set(VARS)
HOLE=var('#')
def match(p,t,sub):
    if p in VS:
        if p in sub: return sub[p]==t
        sub[p]=t; return True
    if p==t: return True
    hp,ap=NODES[p]; ht,at=NODES[t]
    if hp!=ht or len(ap)!=len(at): return False
    return all(match(x,y,sub) for x,y in zip(ap,at))
def subst(t,h,v):
    if t==h: return v
    hh,a=NODES[t]
    if not a: return t
    return mk(hh,tuple(subst(x,h,v) for x in a))
def spines(total,maxlen):
    """lists of closed nfs with total leaves = total"""
    if total==0: yield (); return
    if maxlen==0: return
    for s in range(1,total+1):
        for a in byS[s]:
            for rest in spines(total-s,maxlen-1): yield (a,)+rest
# Q contexts: X c1..ck with hole inserted, k<=3 -> arity <=4
Qs=[]
for tot in range(0,QL+1):
    for sp in spines(tot,3):
        for pos in range(len(sp)+1):
            Qs.append(sp[:pos]+(HOLE,)+sp[pos:])
betas=[a for s in range(1,BL+1) for a in byS[s]]
def nest(Q,n,b):
    t=b
    for _ in range(n): t=mk('X',tuple(t if x==HOLE else x for x in Q))
    return t
def reaches(t,target):
    pa=NODES[target][1]
    for j in range(B):
        h,a=NODES[t]
        if h!='X' or len(a)<5 or a[2] in VS: return False
        if j>0 and len(pa)<=len(a):
            sub={}
            if all(match(x,y,sub) for x,y in zip(pa,a)): return j
        t=hstep(t)
    return False
T0=time.time();tried=0;hits=[]
for tot in range(0,L+1):
    for sp in spines(tot,8):
        for pos in range(len(sp)+1):
            tm=sp[:pos]+(HOLE,)+sp[pos:]
            for j in range(J+1):
                if len(tm)+j<5: continue
                tmpl=mk('X',tm+tuple(VARS[:j]))
                for Q in Qs:
                    for b in betas:
                        tried+=1
                        t1=subst(tmpl,HOLE,nest(Q,1,b)); t2=subst(tmpl,HOLE,nest(Q,2,b))
                        r=reaches(t1,t2)
                        if not r: continue
                        t3=subst(tmpl,HOLE,nest(Q,3,b)); t4=subst(tmpl,HOLE,nest(Q,4,b))
                        r2=reaches(t2,t3); r3=r2 and reaches(t3,t4)
                        if r3:
                            hits.append((show(tmpl),show(mk('X',tuple(x for x in Q))),show(b),r,r2,r3))
                            print('HIT',hits[-1],flush=True)
print('tried',tried,'hits',len(hits),'time',time.time()-T0)
