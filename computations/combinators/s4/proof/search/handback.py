from nf import *
import sys
N=int(sys.argv[1])
NF=nf_enum(N)
c,d=var('c'),var('d')
def heads(u, h, acc):
    # collect args lists of nodes with head h
    for x in subterms(u):
        H,args=NODES[x]
        if H==h: acc.append(args)
    return acc
found=[]
for n in range(1,N+1):
    for Q in NF[n]:
        for k in range(0,3):  # Q c d, Q c d e...
            ev=Ev(5000)
            try: r=ev.app(Q,c,d,*[var('e'),var('f')][:k])
            except Budget: continue
            # c applied with first arg d ?
            for args in heads(r,'c',[]):
                if args and args[0]==d:
                    found.append((n,k,shows(Q),shows(r,None,200))); break
            else: continue
            break
for f in found[:40]: print(f)
print(len(found))
