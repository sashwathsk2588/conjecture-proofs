# Backward search with contexts: seeds are C[t_n] for every context C adding at most E extra leaves (a divergent term
# stays divergent inside any context).  BFS over reverse S3 steps (never increases the leaf count) at every position,
# reporting the smallest term reached.  Complements backward.py, whose seeds had empty context.
# Usage: python3 backward_ctx.py E N_START MAXTERMS
import sys
sys.setrecursionlimit(100000)
from backward import *   # noqa  (X, app, size, show, rev_all, tn)

def terms_of_size(n, _c={}):
    if n in _c: return _c[n]
    r = [X] if n == 1 else [(f, a) for i in range(1, n) for f in terms_of_size(i) for a in terms_of_size(n - i)]
    _c[n] = r; return r

def contexts(E, d):
    """all terms C[d] with at most E extra leaves around d (d itself included, E=0)."""
    out = {d}
    if E == 0: return out
    for e in range(1, E + 1):
        for s in terms_of_size(e):
            for c in contexts(E - e, d):
                out.add((c, s)); out.add((s, c))
    return out

if __name__ == "__main__":
    E = int(sys.argv[1]); ns = int(sys.argv[2]); cap = int(sys.argv[3])
    from collections import deque
    seen = {}; dq = deque()
    for n in range(ns):
        for s in contexts(E, tn(n)):
            if s not in seen: seen[s] = None; dq.append(s)
    print("seeds", len(seen), "smallest seed", min(size(t) for t in seen))
    best = min(size(t) for t in seen); hist = {}
    while dq and len(seen) < cap:
        t = dq.popleft()
        for s in rev_all(t):
            if s not in seen:
                seen[s] = t; dq.append(s); sz = size(s); hist[sz] = hist.get(sz, 0) + 1
                if sz < best: best = sz; print("new smallest", sz, show(s), flush=True)
    print("visited", len(seen), "queue left", len(dq), "smallest", best)
    print("discovered by size:", sorted(hist.items()))
