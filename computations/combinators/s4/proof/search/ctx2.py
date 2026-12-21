exec(open('ctx.py').read().split("for j in range(1,4)")[0])
for j in range(1,4):
    e0,e1=envs[j],envs[j+1]
    C=ctx_of(e0['v1'],e1['v1'])
    sub1=subterms(e1['v1'])-{e1['v1']}
    big=[x for x in subterms(C) if x in sub1 and len(subterms(x))>20]
    # which env1 values appear whole in C
    whole=[k for k,x in e1.items() if x in subterms(C) and len(subterms(x))>1]
    # replace all env1 values by names: residual skeleton size
    m={x:var('E_'+k) for k,x in e1.items() if len(subterms(x))>1}
    m[e1['v1']]=HOLE
    def sub(u,memo={}):
        if u in m: return m[u]
        h,a=NODES[u]; return mk(h,tuple(sub(x) for x in a)) if a else u
    R=sub(e0['v1'])
    print('unit',j,'C dag',len(subterms(C)),'big proper subterms of x in C:',len(big),'env values whole in C:',whole,'residual dag',len(subterms(R)))
    print('   ',shows(R,{HOLE:'x'},600))
