exec(open('loopt.py').read().split("F,Vv=NODES")[0])
def match(pat,t,env):
    hp,ap_=NODES[pat]
    if hp.startswith('v') and not ap_:
        if hp in env: return env[hp]==t
        env[hp]=t; return True
    ht,at=NODES[t]
    if hp.startswith('v'): hp=ht if ht=='@' else hp
    if hp!=ht or len(ap_)!=len(at): return False
    return all(match(x,y,env) for x,y in zip(ap_,at))
pos=[]; i=segp.find(unit)
while i>=0: pos.append(i); i=segp.find(unit,i+1)
envs=[]
for j in range(len(pos)):
    f,v=st[lo+pos[j]]; e={}
    ok=match(g,mk('@',(f,v)),e); envs.append(e); print('unit',j,'instance',ok)
e0,e1=envs[1],envs[2]
names={}
for k,x in e0.items(): names[x]=k+"'"
for k in sorted(e1,key=lambda s:int(s[1:])):
    x=e1[k]
    rel=[kk for kk,xx in e0.items() if xx==x]
    sub=[kk for kk,xx in e0.items() if x in subterms(xx) and xx!=x]
    print(k,'= prev',rel,' | subterm of prev',sub[:4],' | dag',len(subterms(x)), shows(x,names,150) if not rel else '')
