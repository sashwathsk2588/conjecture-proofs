exec(open('bchain.py').read())
KS=list(range(3,9))
def frame_term(pos):
    u,bb=st[pos]; h,a=NODES[u]; return mk(h,a+(bb,))
E={k:frame_term(idx[k]+50+22*k) for k in KS}
S={k:frame_term(idx[k]+50) for k in KS}
def lgg(ts,memo,cnt):
    if ts in memo: return memo[ts]
    if all(t==ts[0] for t in ts): r=ts[0]
    else:
        hs=[NODES[t] for t in ts]
        if all(h[0]==hs[0][0] and len(h[1])==len(hs[0][1]) for h in hs) and hs[0][1]:
            r=mk(hs[0][0],tuple(lgg(tuple(h[1][i] for h in hs),memo,cnt) for i in range(len(hs[0][1]))))
        else:
            cnt[0]+=1; r=var('z%d'%cnt[0])
    memo[ts]=r; return r
memo={};cnt=[0]
Sig=lgg(tuple(E[k] for k in KS),memo,cnt)
print('end-frame lgg: dag',len(subterms(Sig)),'vars',cnt[0])
inv={v:ts for ts,v in memo.items() if NODES[v][0].startswith('z')}
for v in sorted(inv,key=lambda v:int(NODES[v][0][1:])):
    ts=inv[v]
    print(NODES[v][0],'dags',[len(subterms(t)) for t in ts])
memo2={};cnt2=[0]
Sig2=lgg(tuple(S[k] for k in KS),memo2,cnt2)
print('start-frame lgg: dag',len(subterms(Sig2)),'vars',cnt2[0])
