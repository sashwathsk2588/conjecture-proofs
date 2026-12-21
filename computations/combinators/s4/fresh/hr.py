"""Head (spine) reduction experiments. A term is a tuple of args of head X; a variable is a str."""
import sys
def parse(s):
    s=s.replace(' ','');pos=0
    def atom():
        nonlocal pos
        c=s[pos];pos+=1
        if c=='(':
            t=term();pos+=1;return t
        return () if c=='X' else c
    def term():
        t=atom()
        while pos<len(s) and s[pos]!=')':
            a=atom()
            if isinstance(t,str): raise ValueError('var head')
            t=t+(a,)
        return t
    return term()
def show(t):
    if isinstance(t,str): return t
    if not t: return 'X'
    return 'X '+' '.join(show(a) if (isinstance(a,str) or not a) else '('+show(a)+')' for a in t)
def step(t):
    if isinstance(t,str) or len(t)<5: return None
    a1,a2,a3,a4,a5=t[:5]
    if isinstance(a3,str): return None
    return a3+((a1+(a4,a5)) if not isinstance(a1,str) else None, (a2+(a4,a5)) if not isinstance(a2,str) else None)+t[5:]
def headrun(t,maxs=10**5):
    n=0
    while n<maxs:
        if isinstance(t,str) or len(t)<5: return n,t
        if isinstance(t[2],str) or isinstance(t[0],str) or isinstance(t[1],str): return n,('stuck',)
        t=step(t);n+=1
    return n,None
if __name__=='__main__':
    for s in sys.argv[1:]:
        n,t=headrun(parse(s))
        print(s,n, 'DIVERGE?' if t is None else ('hnf len %d'%len(t) if t!=('stuck',) else 'stuck'))
