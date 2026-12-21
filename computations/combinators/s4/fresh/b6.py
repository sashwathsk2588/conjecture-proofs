exec(open('bchain.py').read())
KS=list(range(4,10))
def regs_at(pos):
    e={}; assert match(G,mk('@',st[pos]),e); return e
RE={k:regs_at(idx[k]+50+22*k) for k in KS}
RS={k:regs_at(idx[k]+50) for k in KS}
for name,R in [('END',RE),('START',RS)]:
    print(name)
    for i in range(1,29):
        vals=[R[k]['v%d'%i] for k in KS]
        print('  v%d'%i,'const' if len(set(vals))==1 else 'varies', [len(subterms(x)) for x in vals])
