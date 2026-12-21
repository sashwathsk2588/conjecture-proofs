exec(open('b4.py').read().replace('KS=list(range(3,9))','KS=list(range(4,10))').split("memo2={}")[0])
# transition digits
k0=5
pe=idx[k0]+50+22*k0; pn=idx[k0+1]+50
trans=path[pe:pn]
print('transition length',len(trans),trans)
for k in KS:
    assert path[idx[k]+50+22*k: idx[k+1]+50]==trans, k
print('transition digits identical for all k in',KS)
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
# sanity: concrete
for k in KS:
    u,bb=st[pe] if k==k0 else st[idx[k]+50+22*k]
    u2,b2=follow(u,bb,[int(c) for c in trans])
    assert (u2,b2)==st[idx[k+1]+50]
print('concrete follow ok')
h,a=NODES[Sig]
Fs=mk(h,a[:-1]); bs=a[-1]
try:
    u2,b2=follow(Fs,bs,[int(c) for c in trans])
    e={}
    ok=match(G,mk('@',(u2,b2)),e)
    print('symbolic transition lands on skeleton:',ok)
    if ok:
        p=peel(e['v1']); print('v1 is W(...):',p is not None)
        if p: print('HOLE =',NODES[p['HOLE']][0] if not NODES[p['HOLE']][1] else shows(p['HOLE'],None,100))
except AssertionError as ex:
    print('symbolic follow failed',ex)
except Budget as ex:
    print('budget',ex)
