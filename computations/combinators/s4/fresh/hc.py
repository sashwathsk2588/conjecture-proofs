"""Hash-consed spine terms for exploration (NOT the checker). Node id -> (head, args) where head is 'X' or a var name."""
NODES=[];TABLE={}
def mk(h,args):
    k=(h,args);i=TABLE.get(k)
    if i is None: i=len(NODES);NODES.append(k);TABLE[k]=i
    return i
X=mk('X',())
def var(n): return mk(n,())
def app(t,*bs):
    h,a=NODES[t];return mk(h,a+tuple(bs))
def parse(s):
    s=s.replace(' ','');pos=0
    def atom():
        nonlocal pos
        c=s[pos];pos+=1
        if c=='(':
            t=term();pos+=1;return t
        return X if c=='X' else var(c)
    def term():
        t=atom()
        while pos<len(s) and s[pos]!=')': t=app(t,atom())
        return t
    return term()
def hstep(t):
    """one head step or None"""
    h,a=NODES[t]
    if h!='X' or len(a)<5: return None
    x,y,z,w,v=a[:5]
    return app(z,app(x,w,v),app(y,w,v),*a[5:])
_S={}
def size(t):
    r=_S.get(t)
    if r is None:
        r=1+sum(size(b) for b in NODES[t][1]);_S[t]=r
    return r
def show(t,names=None,top=True):
    if names and t in names and not top: return names[t]
    h,a=NODES[t]
    if not a: return h
    s=h+' '+' '.join(show(b,names,False) if (not NODES[b][1] or (names and b in names)) else '('+show(b,names,False)+')' for b in a)
    return s
