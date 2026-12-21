from hred import *
P=mk('X',(X,X)); N=mk('X',(P,X)); V=mk('X',(X,X,N,N)); U=mk('X',(X,P,N,V))
a,b,c=var('a'),var('b'),var('c')
t1=app(P,V,a); t2=mk('X',(t1,b)); t4=app(V,t2,c); t5=mk('X',(b,t4)); t6=mk('X',(a,t5))
def Theta(S,R):
    return app(V,t2,c, mk('X',(S, mk('X',(N,t6,mk('X',(t5,S)),R)))), mk('X',(a,t5,mk('X',(t5,S)),R)))
def isTheta(t):
    h,args=NODES[t]
    if h=='X' and args[:6]==NODES[t4][1] and len(args)==8:
        A,B=args[6],args[7]
        if len(NODES[A][1])!=2: return None
        S=NODES[A][1][0]; R=NODES[B][1][3] if len(NODES[B][1])==4 else None
        if R is not None and t==Theta(S,R): return (S,R)
    return None
def follow(t,positions):
    for p in positions:
        t,n=hnf(t,5000)
        args=NODES[t][1]
        if p>=len(args): return None
        t=args[p]
    return t
# concrete start: reproduce it4 term
t=app(U,a,b,c)
t=follow(t,[1,1,3,3])
print('start is Theta:',isTheta(t) is not None)
S0,R0=isTheta(t)

import sys
def bfs(t,maxd=9):
    # returns list of (path, S, R) for Theta forms reachable
    frontier=[(t,())]
    found=[]
    for d in range(maxd):
        nf_=[]
        for x,pth in frontier:
            try: y,n=hnf(x,3000)
            except Budget: continue
            for i,z in enumerate(NODES[y][1]):
                th=isTheta(z)
                if th: found.append((pth+(i,),th)); continue
                if len(NODES[z][1])>0 and NODES[z][0]=='X' or NODES[z][0] in 'abcr' and NODES[z][1]:
                    nf_.append((z,pth+(i,)))
        if found: return found
        frontier=nf_
        if len(frontier)>4000: break
    return found
