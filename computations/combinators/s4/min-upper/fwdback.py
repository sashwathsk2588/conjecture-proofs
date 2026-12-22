import sys
from backsearch import *

def spine_of(t):
    args=[]
    while not isinstance(t,str):
        args.append(t[1]); t=t[0]
    return t,args[::-1]

def fwd(t):
    """all one-step successors anywhere"""
    if isinstance(t,str): return
    h,args=spine_of(t)
    if h==X and len(args)>=5:
        x,y,z,w,v=args[:5]
        r=ap(z,ap(x,w,v),ap(y,w,v))
        for a in args[5:]: r=(r,a)
        yield r
    for f in fwd(t[0]): yield (f,t[1])
    for a in fwd(t[1]): yield (t[0],a)

def has_U(t):
    if isinstance(t,str): return False
    h,args=spine_of(t)
    if h==X and len(args)>=8 and args[0]==X and args[1]==P and args[2]==N and args[3]==V:
        return True
    return has_U(t[0]) or has_U(t[1])

if __name__=='__main__':
    depth=int(sys.argv[1]); cap=int(sys.argv[2]); maxl=int(sys.argv[3])
    start=ap(U,'a','b','c')
    seen={start}; layer=[start]; withU=[start]
    for d in range(depth):
        nxt=[]
        for t in layer:
            for s in fwd(t):
                if s not in seen and size(s)<=cap:
                    seen.add(s); nxt.append(s)
        layer=nxt
        wu=[t for t in nxt if has_U(t)]
        print('depth',d+1,'terms',len(nxt),'withU',len(wu),flush=True)
        withU+=wu
    best,out=search(withU,maxl,0)
    print('explored',len(out))
    mn=min(s for s,t in out); print('min',mn)
    for s,t in sorted(out)[:12]: print(s,show(t))
