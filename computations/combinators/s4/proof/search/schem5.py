from thlib import *
import sys
t7=mk('X',(N,t6)); t8=mk('X',(t7,t6)); t9=mk('X',(a,t5,t8,t5))
names={P:'P',N:'N',V:'V',a:'a',b:'b',c:'c',t1:'t1',t2:'t2',t4:'t4',t5:'t5',t6:'t6',t9:'t9',t8:'t8',t7:'t7'}
def bfs2(t,maxd=40,width=60):
    frontier=[(t,())]
    for d in range(maxd):
        nf_=[]
        for x,pth in frontier:
            try: y,n=hnf(x,3000)
            except Budget: continue
            for i,z in enumerate(NODES[y][1]):
                th=isTheta(z)
                if th: return pth+(i,),th
                if NODES[z][1] and diverges(z,1500): nf_.append((z,pth+(i,)))
        nf_.sort(key=lambda p:len(subterms(p[0])))
        frontier=nf_[:width]
        if not frontier: return None
    return None
t=follow(app(U,a,b,c),[1,1,3,3])
S,R=isTheta(t)
Ds=[]
for k in range(int(sys.argv[1])):
    res=bfs2(Theta(S,R))
    if res is None: print('no next Theta'); break
    p,(S,R)=res
    as_=NODES[S][1]
    tag = 'S=t5 t9 D' if as_[:3]==(b,t4,t9) and len(as_)==4 else 'S other'
    print('Theta step',k,'path',p,'len',len(p),tag,'S dag',len(subterms(S)),'R dag',len(subterms(R)),flush=True)
    if tag=='S=t5 t9 D': Ds.append(as_[3])
import pickle; pickle.dump(Ds,open('Ds.pkl','wb'))
for i,D in enumerate(Ds): names[D]='D%d'%i
for i,D in enumerate(Ds):
    print('D%d ='%i, shows(D,{k:v for k,v in names.items() if k!=D},2000),flush=True)
