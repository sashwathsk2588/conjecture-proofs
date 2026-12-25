# Independent audit of the candidate termination proof (written without reading the lane's checker).
import json, sys, itertools, random
from collections import Counter
NI = None  # -infinity
def add(a,b): return None if a is None or b is None else a+b
def mx(a,b):
    if a is None: return b
    if b is None: return a
    return max(a,b)
def ge(a,b): return b is None or (a is not None and a>=b)
def gt(a,b): return (a is None and b is None) or (a is not None and (b is None or a>b))
P = json.load(open(sys.argv[1])); NMAX = int(sys.argv[2])
stages = P["stages"]; D = 3
def mat_vec(M,x): return [ (lambda r: __import__('functools').reduce(mx,[add(r[j],x[j]) for j in range(D)],None))(M[i]) for i in range(D)]
def apply(F,x): return [mx(a,b) for a,b in zip(mat_vec(F["M"],x),F["v"])]
def compose(A,B):  # A after B
    M=[[__import__('functools').reduce(mx,[add(A["M"][i][k],B["M"][k][j]) for k in range(D)],None) for j in range(D)] for i in range(D)]
    v=[mx(a,b) for a,b in zip(mat_vec(A["M"],B["v"]),A["v"])]
    return {"M":M,"v":v}
def word(F,w):
    cur=None
    for ch in reversed(w):
        f=F[ch]; cur = f if cur is None else compose(f,cur)
    return cur
def marked(stage,w):  # 1# followed by word w : scalar function row.x max const
    mk=stage["marked"]["1"]; row=mk["row"]; c=mk["const"]
    if w=="": return row, c
    W=word(stage["F"],w)
    r=[__import__('functools').reduce(mx,[add(row[k],W["M"][k][j]) for k in range(D)],None) for j in range(D)]
    cc=mx(__import__('functools').reduce(mx,[add(row[k],W["v"][k]) for k in range(D)],None),c)
    return r,cc
rules=[("1323","23132"),("13223","231313"),("13213","231303")]
pairs=[("1323","132"),("13223","1313"),("13223","13")]
ok=True
status={p:[] for p in pairs}
for si,st in enumerate(stages):
    F=st["F"]
    for l,r in rules:
        A=word(F,l); B=word(F,r)
        w = all(ge(A["M"][i][j],B["M"][i][j]) for i in range(D) for j in range(D)) and all(ge(a,b) for a,b in zip(A["v"],B["v"]))
        print(f"stage {si} rule {l}->{r}: weakly decreasing = {w}"); ok &= w
    for l,r in pairs:
        ra,ca=marked(st,l[1:]); rb,cb=marked(st,r[1:])
        g = all(ge(a,b) for a,b in zip(ra,rb)) and ge(ca,cb)
        s = all(gt(a,b) for a,b in zip(ra,rb)) and (ca is not None and (cb is None or ca>cb))
        status[(l,r)].append("gt" if s else "ge" if g else "no"); print(f"stage {si} pair {l}->{r}: {status[(l,r)][-1]}")
for p,s in status.items():
    good = s[0]=="gt" or (s[0]=="ge" and s[1]=="gt")
    print("pair",p,"lexicographic strict:",good); ok &= good
print("symbolic part:", "OK" if ok else "FAILED")
# ---- numeric part: the full measure on every T-step ----
END=[0,None,None]
def tok(t): return str(t) if t<=3 else "0"
def wvals(lst):
    out=[]
    n=len(lst)
    # suffix values per stage
    suf=[[None]*(n+1) for _ in stages]
    for s,st in enumerate(stages):
        suf[s][n]=END
        for i in range(n-1,-1,-1): suf[s][i]=apply(st["F"][tok(lst[i])],suf[s][i+1])
    for i in range(n):
        if lst[i]==1 and not (i+2<n and lst[i+1]==3 and lst[i+2]==0):
            val=[]
            for s,st in enumerate(stages):
                mk=st["marked"]["1"]; x=suf[s][i+1]
                v=mx(__import__('functools').reduce(mx,[add(mk["row"][k],x[k]) for k in range(D)],None),mk["const"])
                assert v is not None and v>=0
                val.append(v)
            out.append(tuple(val))
    return Counter(out)
def M1(l): return sum(t-3 for t in l if t>=4)
def M2(l):
    c=0
    for i,t in enumerate(l):
        if t==2 and not (i+1<len(l) and l[i+1]==3) and not (i>=2 and l[i-1]==3 and l[i-2] in (0,1)): c+=1
    return c
def M3(l): return sum(1 for i,t in enumerate(l) if t==1 and not (i+1<len(l) and l[i+1]==3))
def ms_gt(A,B):
    X=A-B; Y=B-A
    if not X: return False
    return all(any(x>y for x in X) for y in Y)
def decreases(a,b):
    ta=(M1(a),M2(a),M3(a)); tb=(M1(b),M2(b),M3(b))
    if ta!=tb: return tb<ta
    return ms_gt(wvals(a),wvals(b))
steps=0; bad=0; by=[0,0,0,0]
def test(u,k,v):
    global steps,bad
    a=list(u)+[1,3,2,k]+list(v); b=list(u)+[2,3,1,3,k-1]+list(v)
    steps+=1
    ta=(M1(a),M2(a),M3(a)); tb=(M1(b),M2(b),M3(b))
    for j in range(3):
        if ta[j]!=tb[j]: by[j]+=1; break
    else: by[3]+=1
    if not decreases(a,b):
        bad+=1
        if bad<=5: print("VIOLATION",a,b)
for n in range(4,NMAX+1):
    for p in range(0,n-3):
        for u in itertools.product(range(6),repeat=p):
            for v in itertools.product(range(6),repeat=n-4-p):
                for k in range(1,6): test(u,k,v)
    print(f"length {n}: cumulative steps {steps}, violations {bad}",flush=True)
random.seed(7)
for _ in range(60000):
    n=random.randint(10,40)
    l=[random.choice([1,3,2,2,3,3,1,0,4,5,1,3]) for _ in range(n)]
    # bias: plant heads
    for i in range(len(l)-3):
        if l[i]==1 and l[i+1]==3 and l[i+2]==2 and l[i+3]>=1: test(l[:i],l[i+3],l[i+4:])
print(f"total steps {steps}, violations {bad}; decided by M1,M2,M3,matrix: {by}")
