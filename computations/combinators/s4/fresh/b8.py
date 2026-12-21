exec(open('b5.py').read().split("h,a=NODES[Sig]")[0])
h,a=NODES[Sig]
Fs=mk(h,a[:-1]); bs=a[-1]
u2,b2=follow(Fs,bs,[int(c) for c in trans])
eS={}; assert match(G,mk('@',(Fs,bs)),eS)
eF={}; assert match(G,mk('@',(u2,b2)),eF)
ZV={v for v in range(len(NODES)) if NODES[v][0].startswith('z') and not NODES[v][1]}
PM=set()
def pmatch(p,t,env):
    if (p,t) in PM: return True
    r=pmatch0(p,t,env)
    if r: PM.add((p,t))
    return r
def pmatch0(p,t,env):
    if p in ZV:
        if p in env: return env[p]==t
        env[p]=t; return True
    if p==t: return True
    hp,ap_=NODES[p]; ht,at=NODES[t]
    if hp!=ht or len(ap_)!=len(at): return False
    return all(pmatch(x,y,env) for x,y in zip(ap_,at))
print('Sigma regs: which contain z vars:',[i for i in range(1,29) if subterms(eS['v%d'%i])&ZV])
env={}
print('Fr.v27 matches Sigma.v27:',pmatch(eS['v27'],eF['v27'],env))
for z in sorted(env,key=lambda z:int(NODES[z][0][1:])):
    t=env[z]; print('   ',NODES[z][0],'->', NODES[t][0] if not NODES[t][1] else 'dag %d'%len(subterms(t)), 'vars',sorted(NODES[x][0] for x in subterms(t)&ZV))
print('leaves Sigma v27',leaves(eS['v27']),'v28',leaves(eS['v28']))
