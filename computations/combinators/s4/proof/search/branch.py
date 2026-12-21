from nf import *
import sys
class BEv(Ev):
    def __init__(s,B): super().__init__(B); s.path=[]
    def apply(s,u,b):
        h,args=NODES[u]
        if h!='X' or len(args)<4: return mk(h,args+(b,))
        key=(u,b)
        r=s.memo.get(key)
        if r is not None: return r
        s.steps+=1
        if s.steps>s.budget: raise Budget('budget')
        c1,c2,c3,c4=args
        s.path.append(None)
        L=len(s.path)-1
        s.path[L]=1; r1=s.apply(c1,c4)
        s.path[L]=2; r2=s.apply(r1,b)
        s.path[L]=3; r3=s.apply(c3,r2)
        s.path[L]=4; r4=s.apply(c2,c4)
        s.path[L]=5; r5=s.apply(r4,b)
        s.path[L]=6; r=s.apply(r3,r5)
        s.path.pop()
        s.memo[key]=r
        return r
if __name__=='__main__':
    ev=Ev(10**6)
    u=nf_of(parse(sys.argv[1]),ev)
    vs=[var(c) if c!='X' else X for c in sys.argv[2]]
    s=BEv(int(sys.argv[3]))
    try: s.app(u,*vs)
    except Budget: pass
    print(len(s.path))
    print(''.join(map(str,s.path))[:3000])
