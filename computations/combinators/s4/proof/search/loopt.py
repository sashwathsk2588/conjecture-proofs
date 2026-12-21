exec(open('gen4.py').read().split("unit='2562")[0])
unit='2562562356125655615561'
seg=4; lo,hi=idx[seg],idx[seg+1]; segp=path[lo:hi]
p=lo+segp.find(unit)+22
f,v=st[p]; ref=path[p:p+27]
g=canon(generalize(f,v,ref))
F,Vv=NODES[g][1]
s=SBEv(2000)
try: s.apply(F,Vv)
except Budget: pass
print(''.join(map(str,s.path))[:30])
F2,V2=s.st[22]
def match(pat,t,env):
    hp,ap_=NODES[pat]
    if hp.startswith('v'):
        if not ap_:
            if hp in env: return env[hp]==t
            env[hp]=t; return True
    ht,at=NODES[t]
    if hp!=ht or len(ap_)!=len(at): return False
    return all(match(x,y,env) for x,y in zip(ap_,at))
env={}
print('frame after one unit is instance of skeleton:', match(g, mk(NODES[g][0],(F2,V2)), env))
