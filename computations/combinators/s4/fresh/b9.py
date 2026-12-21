exec(open('b8.py').read().split("print('Sigma regs")[0])
ok=pmatch(eS['v27'],eF['v27'],env:={})
thp=env  # theta' on v27 variables
v27vars=subterms(eS['v27'])&ZV; v28vars=subterms(eS['v28'])&ZV
nm=lambda z:NODES[z][0]
print('v27 vars',sorted(map(nm,v27vars),key=lambda s:int(s[1:])))
print('v28 vars',sorted(map(nm,v28vars),key=lambda s:int(s[1:])))
print('v28-only',sorted(map(nm,v28vars-v27vars),key=lambda s:int(s[1:])))
# theta_k from lgg memo: inv maps var -> tuple of instances over KS
theta={k:{z:inv[z][i] for z in inv} for i,k in enumerate(KS)}
def subst(t,env,memo):
    if t in env: return env[t]
    if t in memo: return memo[t]
    h,a=NODES[t]; r=mk(h,tuple(subst(x,env,memo) for x in a)) if a else t
    memo[t]=r; return r
for i,k in enumerate(KS[:-1]):
    res=[]
    for z in sorted(thp,key=lambda z:int(nm(z)[1:])):
        lhs=theta[k+1][z]; rhs=subst(thp[z],theta[k],{})
        res.append((nm(z),lhs==rhs))
    print('k',k,'->',k+1,'theta_{k+1}(z)==theta\'(z)[theta_k] :',all(r for _,r in res),[n for n,r in res if not r])
# whole frame: E_{k+1} == Sigma[theta'theta_k] if v28 vars subset of v27 vars
