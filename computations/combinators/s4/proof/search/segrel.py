exec(open('unitlem.py').read().split("V=lambda")[0])
def unit_envs(seg):
    lo,hi=idx[seg],idx[seg+1]; sp=path[lo:hi]
    pos=[]; i=sp.find(unit)
    while i>=0: pos.append(i); i=sp.find(unit,i+1)
    out=[]
    for p in pos:
        e={}
        if match(g,mk('@',st[lo+p]),e): out.append((lo+p,e))
    return out
def peel(x):
    # x = W(y1; ...) ? return env of W-match
    e={}
    def m2(pat,t):
        hp,ap_=NODES[pat]
        if not ap_ and (hp=='HOLE' or hp.startswith('E_')):
            if hp in e: return e[hp]==t
            e[hp]=t; return True
        ht,at=NODES[t]
        if hp!=ht or len(ap_)!=len(at): return False
        return all(m2(a_,b_) for a_,b_ in zip(ap_,at))
    return e if m2(Wres,x) else None
for seg in [4,5]:
    U_=unit_envs(seg)
    print('seg',seg,'units matched',len(U_),'first unit depth',U_[0][0]-idx[seg])
    e=U_[0][1]; x=e['v1']; depth=0
    while True:
        pe=peel(x)
        if pe is None: break
        depth+=1; x=pe['HOLE']
    print('  nest depth of v1 at first unit:',depth,' base dag',len(subterms(x)), 'last unit v1 base equal?', U_[-1][1]['v1']==x if False else '')
    last=U_[-1][1]
    print('  base == v28 of some earlier frame?', [k for k,(d,ee) in enumerate(U_) if ee['v28']==x])
    print('  base shows:',shows(x,{P:'P',N:'N'},300))
for seg in [3,4,5]:
    U_=unit_envs(seg)
    e=U_[0][1]
    print('seg',seg,'first-unit dag of v2,v3,v10..v28:',[len(subterms(e['v%d'%i])) for i in [2,3]+list(range(10,29))])
    print('   v4..v9 dags',[len(subterms(e['v%d'%i])) for i in range(4,10)])
print('----')
for seg in [3,4]:
    U_=unit_envs(seg); last=U_[-1][1]
    x=last['v28']; dpt=0
    while peel(x) is not None: x=peel(x)['HOLE']; dpt+=1
    print('seg',seg,'end-of-loop v28 W-peel depth',dpt)
    N_=unit_envs(seg+1)[0][1]
    chain=[]; x=N_['v1']
    while peel(x) is not None: chain.append(x); x=peel(x)['HOLE']
    allsub=set()
    print('  next v1 levels equal to end-frame values:',[[k for k,vv in last.items() if vv==c] for c in chain])
    print('  next v1 levels contained-in relation to end v28:',[ last['v28'] in subterms(c) for c in chain])
    # where do earlier unit frames' F appear
    Fs=[NODES[mk('@',st[d])][1][0] for d,_ in U_]
    print('  next-seg first frame F contains F of units:',[i for i,f_ in enumerate(Fs) if f_ in subterms(mk('@',st[unit_envs(seg+1)[0][0]]))])
