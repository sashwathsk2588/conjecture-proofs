"""Approach B exploration: call chain of U a b c, frames at unit starts, W-nests, and where nests come from."""
import sys,json
sys.path.insert(0,'../proof/search')
from nf import *
class SB(Ev):
    def __init__(s,B): super().__init__(B); s.path=[]; s.st=[]; s.origin={}
    def apply(s,u,b):
        h,args=NODES[u]
        if h!='X' or len(args)<4: return mk(h,args+(b,))
        key=(u,b)
        r=s.memo.get(key)
        if r is not None: return r
        s.steps+=1
        if s.steps>s.budget: raise Budget('budget')
        c1,c2,c3,c4=args
        s.path.append(None); s.st.append((u,b))
        L=len(s.path)-1
        s.path[L]=1; r1=s.apply(c1,c4)
        s.path[L]=2; r2=s.apply(r1,b)
        s.path[L]=3; r3=s.apply(c3,r2)
        s.path[L]=4; r4=s.apply(c2,c4)
        s.path[L]=5; r5=s.apply(r4,b)
        s.path[L]=6; r=s.apply(r3,r5)
        s.path.pop(); s.st.pop()
        s.memo[key]=r
        if r not in s.origin: s.origin[r]=key
        return r
def fromjs(j):
    if isinstance(j,str): return mk(j,()) if j!='X' else X
    f=fromjs(j[0]); a=fromjs(j[1]); h,args=NODES[f]; return mk(h,args+(a,))
D=json.load(open('../proof/unit_data.json'))
G=fromjs(D['skeleton']); W=fromjs(D['W']); unit=D['unit']
def match(pat,t,env):
    hp,ap_=NODES[pat]
    if not ap_ and (hp.startswith('v') or hp=='HOLE' or hp.startswith('E_')):
        if hp in env: return env[hp]==t
        env[hp]=t; return True
    ht,at=NODES[t]
    if hp=='v0': hp=ht
    if hp!=ht or len(ap_)!=len(at): return False
    return all(match(x,y,env) for x,y in zip(ap_,at))
ev=Ev(10**6)
U=nf_of(parse('XX(XXX)(X(XXX)X)(XXX(X(XXX)X)(X(XXX)X))'),ev)
P=nf_of(parse('XXX'),ev); N=nf_of(parse('X(XXX)X'),ev); V=nf_of(parse('XXX(X(XXX)X)(X(XXX)X)'),ev)
a,b,c=var('a'),var('b'),var('c')
BUD=int(sys.argv[1]) if len(sys.argv)>1 else 60000
s=SB(BUD)
try: s.app(U,a,b,c)
except Budget: pass
path=''.join(map(str,s.path)); st=s.st
mark='1235623561535335356'
idx=[]; i=path.find(mark)
while i>=0: idx.append(i+len(mark)); i=path.find(mark,i+1)
print('segments starts',idx[:12])
def unit_frames(k):
    lo,hi=idx[k],idx[k+1]; out=[]
    j=path.find(unit,lo)
    while 0<=j<hi:
        e={}
        ok=match(G,mk('@',st[j]),e)
        out.append((j,ok,e)); j=path.find(unit,j+1)
    return out
def peel(x):
    e={}
    return e if match(W,x,e) else None
def depth(x):
    d=0
    while True:
        p=peel(x)
        if p is None: return d,x
        d+=1; x=p['HOLE']
