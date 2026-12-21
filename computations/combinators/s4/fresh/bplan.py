exec(open('bchain.py').read())
exec(open('bunit.py').read().split("GF,GB=NODES[G][1]")[0].split("exec(open('bchain.py')")[1].split("\n",1)[1])
import os
KS=list(range(int(os.environ.get('KLO','6')),12))
KR=[k for k in KS if k>=6]
def regs_at(pos):
    e={}; assert match(G,mk('@',st[pos]),e); return e
def ft(pos):
    u,bb=st[pos]; h,a=NODES[u]; return mk(h,a+(bb,))
endpos=lambda k: idx[k]+50+22*k
S={k:regs_at(idx[k]+50) for k in range(3,12)}
nest={k:S[k]['v1'] for k in S}
for k in range(3,11):
    p=peel(nest[k+1]); assert p and p['HOLE']==nest[k]
print('nest_{k+1} = W(nest_k; ...) for k=3..10: True')
trans=path[endpos(6):idx[7]+50]
for k in KS: assert path[endpos(k):idx[k+1]+50]==trans
print('transition digits (len %d) equal for k in'%len(trans),KS)
# lgg
def lgg(ts,memo,cnt):
    if ts in memo: return memo[ts]
    if all(t==ts[0] for t in ts): r=ts[0]
    else:
        hs=[NODES[t] for t in ts]
        if all(h[0]==hs[0][0] and len(h[1])==len(hs[0][1]) for h in hs) and hs[0][1]:
            r=mk(hs[0][0],tuple(lgg(tuple(h[1][i] for h in hs),memo,cnt) for i in range(len(hs[0][1]))))
        else:
            cnt[0]+=1; r=var('z%d'%cnt[0])
    memo[ts]=r; return r
memo={};cnt=[0]
Sig=lgg(tuple(ft(endpos(k)) for k in KS),memo,cnt)
inv={v:ts for ts,v in memo.items() if NODES[v][0].startswith('z') and not NODES[v][1]}
ZV=set(inv)
theta={k:{z:inv[z][i] for z in inv} for i,k in enumerate(KS)}
print('Sigma dag',len(subterms(Sig)),'vars',len(ZV))
eS={}; assert match(G,mk('@',NODES[Sig][1][:0] and None or (mk('X',NODES[Sig][1][:-1]),NODES[Sig][1][-1])),eS)
print('Sigma registers containing vars:',[i for i in range(1,29) if subterms(eS['v%d'%i])&ZV])
# L-T
Fs=mk('X',NODES[Sig][1][:-1]); bs=NODES[Sig][1][-1]
u2,b2=follow(Fs,bs,[int(c) for c in trans])
eF={}; okF=match(G,mk('@',(u2,b2)),eF)
pW=peel(eF['v1'])
print('L-T: lands on F-frame',okF,' v1 is W-layer',pW is not None,
      ' e4..e9 = frame v4..v9:', all(pW['E_v%d'%i]==eF['v%d'%i] for i in range(4,10)),
      ' frame v4..v9 = Sigma v4..v9:', all(eF['v%d'%i]==eS['v%d'%i] for i in range(4,10)))
NP=pW['HOLE']
print('   NP vars',sorted(NODES[z][0] for z in subterms(NP)&ZV), ' NP theta_k == nest_k:',all(subst(NP,theta[k])==nest[k] for k in KS))
def pmatch(p,t,env):
    PM=env.setdefault('__cache__',set()) if False else _cache(env)
    if (p,t) in PM: return True
    if p in ZV:
        if p in env: return env[p]==t
        env[p]=t; return True
    if p==t: r=True
    else:
        hp,ap_=NODES[p]; ht,at=NODES[t]
        r= hp==ht and len(ap_)==len(at) and all(pmatch(x,y,env) for x,y in zip(ap_,at))
    if r: PM.add((p,t))
    return r
_CACHES={}
def _cache(env):
    return _CACHES.setdefault(id(env),set())
thp={}
print('   Fr.v27 instance of Sigma.v27:',pmatch(eS['v27'],eF['v27'],thp))
print('   NP theta\' == Fr.v1 :', subst(NP,thp)==eF['v1'])
print('   theta_{k+1} = theta\' theta_k on v27 vars:', all(theta[k+1][z]==subst(thp[z],theta[k]) for k in KS[:-1] for z in thp))
z25=[z for z in ZV if z not in thp]; print('   vars not in v27:',[NODES[z][0] for z in z25])
# R*: frame with v1 == nest_3 in segment k
def frame_with_v1(k,target):
    j=path.find(unit,idx[k])
    while 0<=j<idx[k+1]:
        e={}
        if match(G,mk('@',st[j]),e) and e['v1']==target: return j,e
        j=path.find(unit,j+1)
    return None
R={}
for k in KR:
    j,e=frame_with_v1(k,nest[3]); R[k]=(j,e)
same=all(all(R[k][1]['v%d'%i]==R[KR[0]][1]['v%d'%i] for i in range(1,27)) for k in KR)
print('frame with v1 = nest_3: registers v1..v26 identical for k in',KR,same,' to end',[endpos(k)-R[k][0] for k in KR])
tail=path[R[6][0]:endpos(6)]
assert all(path[R[k][0]:endpos(k)]==tail for k in KR)
# L-C
q=var('q')
env={var('v%d'%i):R[6][1]['v%d'%i] for i in range(1,27)}
env[var('v27')]=eS['v27']; env[var('v28')]=q
GFr,GBr=NODES[G][1]
Fu=subst(GFr,env); Fb=q
u3,b3=follow(Fu,Fb,[int(c) for c in tail])
endt=mk('X',NODES[u3][1]+(b3,))
th2={}
okC=pmatch(Sig,endt,th2)
print('L-C: (%d digits) result instance of Sigma:'%len(tail),okC,' identity on v27 vars:',okC and all(th2.get(z,z)==z for z in thp))
if okC: print("   rest var ->",[(NODES[z][0], th2.get(z)==q) for z in z25])
