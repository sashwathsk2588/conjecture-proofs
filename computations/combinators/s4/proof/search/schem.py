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
r=var('r'); s=var('s')
for lab,(S,R) in {'concrete':(S0,R0),'R var':(S0,r),'S var':(s,R0),'both':(s,r)}.items():
    u=follow(Theta(S,R),[0,1,1,2,3,3])
    print(lab, 'reaches Theta:', u is not None and isTheta(u) is not None)
