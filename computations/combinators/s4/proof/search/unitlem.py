exec(open('envs.py').read().split("e0,e1=envs")[0])
def substv(t,env,memo=None):
    if memo is None: memo={}
    if t in memo: return memo[t]
    h,a=NODES[t]
    if not a and h in env: r=env[h]
    else: r=mk(h,tuple(substv(x,env,memo) for x in a)) if a else t
    memo[t]=r; return r
# W = residual skeleton with HOLE x and E_vk : take the v1-block of g directly
def find_block(t):
    # the subterm of g of form X (X a v1 ...) v15 v16
    for x in subterms(t):
        h,a=NODES[x]
        if h=='X' and len(a)==3 and NODES[a[0]][0]=='X' and len(NODES[a[0]][1])==3 and NODES[a[0]][1][1]==var('v1'): return x
HOLE=var('HOLE')
e0,e1=envs[2],envs[3]
mm={x:var('E_'+k) for k,x in e1.items() if len(subterms(x))>1}
mm[e1['v1']]=HOLE
def sub(u):
    if u in mm: return mm[u]
    h,a=NODES[u]; return mk(h,tuple(sub(x) for x in a)) if a else u
Wres=sub(e0['v1'])
B=Wres
print('block found', B is not None, shows(B,{P:'P',N:'N'},120))
V=lambda i:'v%d'%i
y={i:var('y%d'%i) for i in range(1,29)}
w={i:var('w%d'%i) for i in range(0,29)}
envA={V(i):w[i] for i in range(0,29)}
inner={'E_'+V(i):y[i] for i in range(2,17)}; inner['HOLE']=y[1]
for i in range(4,10): inner['E_'+V(i)]=w[i]
envA[V(1)]=substv(B,inner)          # v1 := W(y1..y16)
envA['v0']=var('v0')
fr=substv(g,envA)
F,Vv=NODES[fr][1]
s=SBEv(3000)
try: s.apply(F,Vv)
except Budget: pass
pth=''.join(map(str,s.path))
print('path',pth[:30],'unit ok', pth[:22]==unit)
F2,V2=s.st[22]
e={}
ok=match(g,mk('@',(F2,V2)),e)
print('next frame instance of skeleton:',ok)
if not ok:
    def mism(pat,t,env,path=()):
        hp,ap_=NODES[pat]
        if hp.startswith('v') and not ap_:
            if hp in env and env[hp]!=t: print('  conflict var',hp,'at',path, shows(t,None,80),'| had',shows(env[hp],None,80)); return False
            env[hp]=t; return True
        ht,at=NODES[t]
        if hp.startswith('v'): hp=ht if ht=='@' else hp
        if hp!=ht or len(ap_)!=len(at): print('  shape mismatch at',path,shows(pat,None,60),'vs',shows(t,None,60)); return False
        return all(mism(x,y_,env,path+(i,)) for i,(x,y_) in enumerate(zip(ap_,at)))
    mism(g,mk('@',(F2,V2)),{})
if ok:
    exp={1:y[1],2:y[2],3:y[3]}
    for i in range(1,29):
        val=e[V(i)]
        src=[('y%d'%j) for j in y if y[j]==val]+[('w%d'%j) for j in w if w[j]==val]
        print(V(i),'<-',src if src else 'new dag %d'%len(subterms(val)), end='; ')
    print()
    print('v28 new =',shows(e[V(28)],{**{y[j]:'y%d'%j for j in y},**{w[j]:'w%d'%j for j in w},P:'P',N:'N'},600))
import json
def tojs(t):
    h,a=NODES[t]
    r=h
    for x in a: r=[r,tojs(x)]
    return r
json.dump({'skeleton':tojs(g),'W':tojs(Wres),'unit':unit},open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','unit_data.json'),'w'))
print('exported')
