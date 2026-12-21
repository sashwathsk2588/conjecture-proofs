exec(open('bplan.py').read())
eE={}; print('result matches skeleton',match(G,mk('@',(u3,b3)),eE))
for i in range(1,29):
    if i<27: print('v%d'%i, eE['v%d'%i]==eS['v%d'%i], end='; ')
print()
print('v27 equal',eE['v27']==eS['v27'])
th3={}; print('v28 match', pmatch(eS['v28'],eE['v28'],th3))
def diff(p,t,path=(),out=[]):
    if p in ZV or p==t: return
    hp,ap_=NODES[p]; ht,at=NODES[t]
    if hp!=ht or len(ap_)!=len(at):
        out.append((path,shows(p,None,150),shows(t,None,150))); return
    for i,(x,y) in enumerate(zip(ap_,at)):
        if len(out)<5: diff(x,y,path+(i,),out)
    return out
o=diff(eS['v28'],eE['v28'])
for d in (o or [])[:5]: print(d)
qs=[R[k][1]['v28'] for k in KS]
print('v28 at nest_3 frame equal across k:',len(set(qs))==1,[len(subterms(x)) for x in qs])
z27=z25[0]
# where is z27 in Sigma.v28 ? paths
from collections import deque
def paths_of(t,target):
    seen={t:()};dq=deque([t]);out=[]
    while dq:
        x=dq.popleft()
        if x==target: out.append(seen[x])
        for i,ch in enumerate(NODES[x][1]):
            if ch not in seen: seen[ch]=seen[x]+(i,); dq.append(ch)
    return out
print('z27 paths in Sigma.v28',paths_of(eS['v28'],z27)[:3])
print('q paths in result v28',paths_of(eE['v28'],q)[:6])
print('theta_k(z27) dags',[len(subterms(theta[k][z27])) for k in KS], ' == q_k ?',[theta[k][z27]==R[k][1]['v28'] for k in KS])
