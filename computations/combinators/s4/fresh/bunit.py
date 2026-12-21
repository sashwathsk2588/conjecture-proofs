"""symbolic unit with hash-consing: b' as a function of registers"""
exec(open('bchain.py').read().split("ev=Ev(10**6)")[0])
def follow(u,b,digits,bud=200000):
    ev=Ev(bud)
    for d in digits:
        h,args=NODES[u]
        assert h=='X' and len(args)==4, 'not a frame'
        c1,c2,c3,c4=args
        if d==1: u,b=c1,c4; continue
        r1=ev.apply(c1,c4)
        if d==2: u,b=r1,b; continue
        r2=ev.apply(r1,b)
        if d==3: u,b=c3,r2; continue
        r3=ev.apply(c3,r2)
        if d==4: u,b=c2,c4; continue
        r4=ev.apply(c2,c4)
        if d==5: u,b=r4,b; continue
        r5=ev.apply(r4,b)
        u,b=r3,r5
    return u,b
def subst(t,env,memo=None):
    if memo is None: memo={}
    if t in env: return env[t]
    if t in memo: return memo[t]
    h,a=NODES[t]; r=mk(h,tuple(subst(x,env,memo) for x in a)) if a else t
    memo[t]=r; return r
GF,GB=NODES[G][1]
Y={i:var('y%d'%i) for i in range(1,17)}; Wv={i:var('w%d'%i) for i in range(1,29)}
def Wof(y1,ys,ws):
    env={var('HOLE'):y1}
    for i in [2,3]+list(range(10,17)): env[var('E_v%d'%i)]=ys[i]
    for i in range(4,10): env[var('E_v%d'%i)]=ws[i]
    return subst(W,env)
env0={var('v%d'%i):Wv[i] for i in range(1,29)}
env0[var('v1')]=Wof(Y[1],Y,Wv)
Fu=subst(GF,env0); Fb=Wv[28]
u1,b1=follow(Fu,Fb,[int(c) for c in unit])
BT=b1
if __name__=='__main__':
    vs=sorted({NODES[x][0] for x in subterms(BT) if not NODES[x][1] and NODES[x][0]!='X'})
    print("b' dag",len(subterms(BT)),'leaves',leaves(BT),'vars',vs)
    print(shows(BT,{Wv[i]:'w%d'%i for i in Wv}|{Y[i]:'y%d'%i for i in Y},400))
