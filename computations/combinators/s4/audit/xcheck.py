"""engine.nf vs plain-tree nf on random X-spine terms (many steps)."""
import sys, random, threading
sys.path.insert(0,'.')
import plain, engine as E
def run():
    rng=random.Random(11)
    def rand(n):
        if n<=1: return rng.choice(['X']*6+['p','q'])
        k=rng.randint(5,9)
        args=[rand(rng.randint(0,n//2)) for _ in range(k)]
        return plain.ap('X',*args)
    def toE(t): return E.leaf(t) if isinstance(t,str) else E.app2(toE(t[0]),toE(t[1]))
    tot=agree=0; mx=0; skip=0; big=0
    for _ in range(6000):
        t=rand(rng.randint(2,8))
        try: pt,ns=plain.pnf(t,cap=20000)
        except (RuntimeError, RecursionError): skip+=1; continue
        E.LIMIT[0]=E.STEPS[0]+10**6
        s0=E.STEPS[0]
        try: et,k=E.nf(toE(t))
        except E.Diverge: skip+=1; continue
        tot+=1; mx=max(mx,ns); big+=ns>=100; agree+=(et==toE(pt)) and ((k>0)==(ns>0)) and k<=ns
    print('tested',tot,'with>=100 tree steps',big,'max tree steps',mx,'agree',agree,'skipped',skip)
threading.stack_size(1<<28); th=threading.Thread(target=run); th.start(); th.join()
