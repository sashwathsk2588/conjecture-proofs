import sys
sys.path.insert(0,'../proof/search')
import nf as NF
def run(s,vars_,bud):
    t=NF.parse(s)
    ev=NF.Ev(bud)
    try:
        u=NF.nf_of(t,ev)
        r=ev.app(u,*[NF.var(c) for c in vars_])
        return 'NF',NF.leaves(r),ev.steps
    except NF.Budget as e:
        return str(e),ev.maxdepth,ev.steps
for s in sys.argv[3:]:
    for b in [10**3,10**4,10**5]:
        print(s,sys.argv[1],b,run(s,sys.argv[1],b))
