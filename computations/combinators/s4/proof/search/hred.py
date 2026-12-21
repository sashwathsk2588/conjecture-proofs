from nf import *
def app(f,*xs):
    h,a=NODES[f]; return mk(h,a+tuple(xs))
def hstep(t):
    h,args=NODES[t]
    if h=='X' and len(args)>=5:
        x,y,z,w,v=args[:5]
        return app(z, app(x,w,v), app(y,w,v), *args[5:])
    return None
def hnf(t,maxs=10**5):
    n=0
    while True:
        r=hstep(t)
        if r is None: return t,n
        t=r; n+=1
        if n>maxs: raise Budget('h')
def to_nf(t,ev):
    h,args=NODES[t]
    r=mk(h,())
    for a in args: r=ev.apply(r,to_nf(a,ev))
    return r
def diverges(t,B=20000):
    ev=Ev(B)
    try: to_nf(t,ev); return False
    except Budget: return True
