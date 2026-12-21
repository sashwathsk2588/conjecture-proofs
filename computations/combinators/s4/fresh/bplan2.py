exec(open('bplan.py').read().split("# L-C")[0])
q=var('q')
# generalise Sigma.v28 at depth-3 unit path to a fresh variable zq
UP=(0,3,3,1,3)
def replace_at(t,path,new):
    if not path: return new
    h,a=NODES[t]; i=path[0]
    return mk(h,a[:i]+(replace_at(a[i],path[1:],new),)+a[i+1:])
def get_at(t,path):
    for i in path: t=NODES[t][1][i]
    return t
zq=var('zq'); ZV.add(zq)
h,a=NODES[Sig]
Sig2=mk(h,a[:-1]+(replace_at(a[-1],UP*3,zq),))
for k in KS: theta[k][zq]=get_at(NODES[ft(endpos(k))][1][-1],UP*3)
def subst2(t,env): return subst(t,env)
print("Sigma' instance check: E_k == Sigma'[theta_k]:",all(subst(Sig2,theta[k])==ft(endpos(k)) for k in KS))
eS2={}; assert match(G,mk('@',(mk('X',NODES[Sig2][1][:-1]),NODES[Sig2][1][-1])),eS2)
# L-T on Sigma'
Fs=mk('X',NODES[Sig2][1][:-1]); bs=NODES[Sig2][1][-1]
u2,b2=follow(Fs,bs,[int(c) for c in trans])
eF={}; okF=match(G,mk('@',(u2,b2)),eF); pW=peel(eF['v1'])
NP=pW['HOLE']; thp={}
print("L-T on Sigma': frame",okF,'W',pW is not None,'e4..9 ok',all(pW['E_v%d'%i]==eF['v%d'%i]==eS2['v%d'%i] for i in range(4,10)),
      'v27 inst',pmatch(eS2['v27'],eF['v27'],thp),'NP thp == new v1',subst(NP,thp)==eF['v1'],'NP theta_k == nest_k',all(subst(NP,theta[k])==nest[k] for k in KS))
v27vars=subterms(eS2['v27'])&ZV
print('   theta\' domain == v27 vars:',set(thp)==v27vars)
#### ENDLT
# L-C
env={var('v%d'%i):R[6][1]['v%d'%i] for i in range(1,27)}
env[var('v27')]=eS2['v27']; env[var('v28')]=q
GFr,GBr=NODES[G][1]
u3,b3=follow(subst(GFr,env),q,[int(c) for c in tail])
endt=mk('X',NODES[u3][1]+(b3,))
th2={}
okC=pmatch(Sig2,endt,th2)
print("L-C on Sigma': result instance",okC,' identity on v27 vars',okC and all(th2[z]==z for z in v27vars),' zq ->', okC and (th2.get(zq)==q))
print('   all Sigma\' vars bound:',okC and sorted(NODES[z][0] for z in th2))
# regs at nest_3 frame equal Lemma-U prediction from nest levels? (checked separately)
