exec(open('bplan2.py').read().split("#### ENDLT")[0])
from collections import deque
DV=set()
def diff(p,t,out,path=()):
    if p in ZV or p==t or len(out)>=4 or (p,t) in DV: return
    DV.add((p,t))
    hp,ap_=NODES[p]; ht,at=NODES[t]
    if hp!=ht or len(ap_)!=len(at):
        out.append((path,NODES[p][0] if not ap_ else 'dag%d'%len(subterms(p)),NODES[t][0] if not at else 'dag%d'%len(subterms(t)))); return
    for i,(x,y) in enumerate(zip(ap_,at)): diff(x,y,out,path+(i,))
o=[]; diff(eS2['v27'],eF['v27'],o); print('v27 diffs',o)
print('zq in Fr.v27:',zq in subterms(eF['v27']), ' zq in Fr.v1:',zq in subterms(eF['v1']))
print('zq occurs in which Fr regs:',[i for i in range(1,29) if zq in subterms(eF['v%d'%i])])
