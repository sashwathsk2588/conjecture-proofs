# Backward search for small witnesses.  A reverse S3 step replaces a subterm  x y (z v) (w v)  (x y an
# application, both last arguments applications with the same argument v) by  X x y z w v.  It never
# increases the leaf count (it saves |v|-1 leaves).  So the set of terms that reduce to a given term d
# by a chain of such reverse steps, restricted to reverse steps only, is finite.  If T ->* d and d
# diverges then T diverges.  We BFS over reverse steps from the known diverging terms t_n = b (Q^n b)
# and report the smallest terms reached.
# Usage: python3 backward.py N_START MAXTERMS   (t_0..t_{N_START-1} as seeds, stop after MAXTERMS visited)
import sys, heapq
from collections import deque

X = 'X'
def app(*ts):
    t = ts[0]
    for s in ts[1:]:
        t = (t, s)
    return t

def size(t, _c={}):
    if t == X: return 1
    r = _c.get(t)
    if r is None:
        r = size(t[0]) + size(t[1]); _c[t] = r
    return r

def show(t):
    if t == X: return "X"
    f, a = t
    return show(f) + (" X" if a == X else " (" + show(a) + ")")

P = app(X, X, X); Q = app(X, X, X, X); b = app(X, P, X, Q, Q)
def Qn(n, t):
    for _ in range(n): t = (Q, t)
    return t
def tn(n): return (b, Qn(n, b))

def rev_here(t):
    """Reverse steps with t itself as the contracted term:  t = A p q,  A=(x,y), p=(z,v), q=(w,v)  ->  X x y z w v."""
    if t == X: return None
    A, q = t
    if A == X: return None
    B, p = A
    if B == X or p == X or q == X: return None
    x, y = B
    z, v = p
    w, v2 = q
    if v != v2: return None
    return app(X, x, y, z, w, v)

def rev_all(t, _c={}):
    r = _c.get(t)
    if r is not None: return r
    out = []
    if t != X:
        h = rev_here(t)
        if h is not None: out.append(h)
        f, a = t
        for f2 in rev_all(f): out.append((f2, a))
        for a2 in rev_all(a): out.append((f, a2))
    _c[t] = out
    return out

def main():
    ns = int(sys.argv[1]); maxterms = int(sys.argv[2])
    seen = {}
    dq = deque()
    for n in range(ns):
        t = tn(n); seen[t] = None; dq.append(t)
    best = min(size(t) for t in seen)
    print("seed sizes", [size(tn(n)) for n in range(ns)])
    hist = {}
    while dq and len(seen) < maxterms:
        t = dq.popleft()
        for s in rev_all(t):
            if s not in seen:
                seen[s] = t; dq.append(s)
                sz = size(s); hist[sz] = hist.get(sz, 0) + 1
                if sz < best:
                    best = sz; print("new smallest", sz, "visited", len(seen), "term", show(s), flush=True)
    print("visited", len(seen), "queue left", len(dq), "smallest", best)
    print("count of discovered terms by size:", sorted(hist.items()))
    mins = [s for s in seen if size(s) == best]
    for s in mins[:5]:
        # chain back to a seed
        chain = [s]
        while seen[chain[-1]] is not None: chain.append(seen[chain[-1]])
        print("witness", size(s), show(s), " reverse-chain length", len(chain) - 1)

if __name__ == "__main__":
    main()
