from nf import *
import sys
N=int(sys.argv[1])
NF=nf_enum(N)
y,z=var('y'),var('z')
def closed(u): return all(NODES[x][0]=='X' for x in subterms(u))
def Rof(t, v):
    # if t = R v with R closed, return R
    h,args=NODES[t]
    if args and args[-1]==v:
        R=mk(h,args[:-1])
        if h=='X' and closed(R): return R
    return None
res={}
for n in range(1,N+1):
    for Q in NF[n]:
        ev=Ev(3000)
        try: r=ev.app(Q,y,z)
        except Budget: continue
        Rs=set()
        for x in subterms(r):
            h,args=NODES[x]
            if h=='y' and args:
                R=Rof(args[0],z)
                if R is not None: Rs.add(R)
        if Rs: res[Q]=Rs
print(len(res))
selfs=[Q for Q,Rs in res.items() if Q in Rs]
print('Q with y (Q z):',len(selfs))
for Q in selfs[:20]: print('  ',shows(Q))
ex=list(res.items())[:15]
for Q,Rs in ex: print(shows(Q),' -> ',[shows(R) for R in Rs][:4])
