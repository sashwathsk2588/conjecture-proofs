exec(open('b9.py').read().split("for i,k in enumerate(KS[:-1]):")[0])
z25=[z for z in inv if nm(z)=='z25'][0]
def abstract(t,rep,memo):
    if t in rep: return rep[t]
    if t in memo: return memo[t]
    h,a=NODES[t]; r=mk(h,tuple(abstract(x,rep,memo) for x in a)) if a else t
    memo[t]=r; return r
pats={}
for k in KS[:-1]:
    rep={}
    # prefer larger subterms: map instance value -> var (z25 first)
    for z in inv:
        val=theta[k][z]
        if len(NODES[val][1])>0 and val not in rep: rep[val]=z
    p=abstract(theta[k+1][z25],rep,{})
    pats[k]=p
    print('k',k,'pattern dag',len(subterms(p)),'vars',sorted(nm(x) for x in subterms(p)&ZV))
print('same pattern for all k:',len(set(pats.values()))==1)
