exec(open('b6.py').read().split("for name,R in")[0])
Y={k:RE[k]['v27'] for k in KS}; Z={k:RE[k]['v28'] for k in KS}
HY=var('Yk'); HZ=var('Zk')
def abstract(t,rep,memo):
    if t in rep: return rep[t]
    if t in memo: return memo[t]
    h,a=NODES[t]
    r=mk(h,tuple(abstract(x,rep,memo) for x in a)) if a else t
    memo[t]=r; return r
for k in KS[:-1]:
    print('k',k,'Y_k in Y_k+1',Y[k] in subterms(Y[k+1]),'Z_k in Y_k+1',Z[k] in subterms(Y[k+1]),
          'Y_k in Z_k+1',Y[k] in subterms(Z[k+1]),'Z_k in Z_k+1',Z[k] in subterms(Z[k+1]))
ctxY={};ctxZ={}
for k in KS[:-1]:
    rep={Y[k]:HY,Z[k]:HZ}
    ctxY[k]=abstract(Y[k+1],rep,{}); ctxZ[k]=abstract(Z[k+1],rep,{})
    print('k',k,'ctxY dag',len(subterms(ctxY[k])),'ctxZ dag',len(subterms(ctxZ[k])))
print('ctxY same for all k:',len(set(ctxY.values()))==1,' ctxZ same:',len(set(ctxZ.values()))==1)
