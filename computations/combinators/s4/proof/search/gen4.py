exec(open('seg.py').read().split("names={P")[0])
import sys
def subst(u, m, memo):
    if u in m: return m[u]
    r=memo.get(u)
    if r is not None: return r
    h,args=NODES[u]
    r=mk(h,tuple(subst(x,m,memo) for x in args)) if args else u
    memo[u]=r; return r
def pathof(f,v,L):
    s=SBEv(6*L+300)
    try: s.apply(f,v)
    except Budget: pass
    return ''.join(map(str,s.path))[:L]
def generalize(f,v,ref):
    L=len(ref)
    root=mk('@',(f,v)); m={}; cnt=0
    for node in sorted(subterms(root), key=lambda x:-len(subterms(x))):
        if node==root or not NODES[node][1]: continue
        cur=subst(root,m,{})
        if node not in subterms(cur): continue
        m2=dict(m); m2[node]=var('y%d'%cnt)
        nf_,nv=NODES[subst(root,m2,{})][1]
        if NODES[nf_][0]!='X' or len(NODES[nf_][1])!=4: continue
        if pathof(nf_,nv,L)==ref: m=m2; cnt+=1
    return subst(root,m,{})
def canon(t):
    ren={}
    def go(x):
        h,args=NODES[x]
        if h!='X' and h not in 'abc':
            if h not in ren: ren[h]='v%d'%len(ren)
            h=ren[h]
        return mk(h,tuple(go(y) for y in args))
    return go(t)
unit='2562562356125655615561'
H=int(sys.argv[1])
out={}
for seg in [4,6]:
    lo,hi=idx[seg],idx[seg+1]
    segp=path[lo:hi]
    pos=[]; i=segp.find(unit)
    while i>=0: pos.append(i); i=segp.find(unit,i+1)
    for j in [1,2]:
        p=lo+pos[j]
        f,v=st[p]; ref=path[p:p+H]
        g=canon(generalize(f,v,ref))
        out[(seg,j)]=g
        print(seg,j,'dag',len(subterms(g)),shows(g,{P:'P',N:'N'},700),flush=True)
print('all equal:',len(set(out.values()))==1)
