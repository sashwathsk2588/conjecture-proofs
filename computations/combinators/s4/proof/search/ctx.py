exec(open('envs.py').read().split("e0,e1=envs")[0])
HOLE=var('HOLE')
def ctx_of(big,small,memo=None):
    if memo is None: memo={}
    if big==small: return HOLE
    if big in memo: return memo[big]
    h,a=NODES[big]
    r=mk(h,tuple(ctx_of(x,small,memo) for x in a)) if a else big
    memo[big]=r; return r
for j in range(1,4):
    e0,e1=envs[j],envs[j+1]
    # express e0[v1] as context around e1[v1]
    C=ctx_of(e0['v1'],e1['v1'])
    # name previous-env values inside the context for readability
    nm={x:k+'_next' for k,x in e1.items() if len(subterms(x))>3}
    print('unit',j,'v1_prev = C[v1_next], C dag',len(subterms(C)),':',shows(C,{**nm,HOLE:'[]'},400))
