#!/usr/bin/env python3
"""Backward (reverse-step) search for small ancestors of U a b c.

Rule S4: X x y z w v -> z (x w v) (y w v).   Reverse step at a node  z A B  with
A = x w v, B = y w v (same w, v)  gives  X x y z w v   and saves |w|+|v|-1 leaves.
Terms: leaves are strings ('X' or a variable name), applications are 2-tuples.
Variables a,b,c count 1 leaf each (instantiating them by X gives a concrete witness).

usage: backsearch.py [MAXLEAVES] [PADS]
  Dijkstra-like exploration by leaf count over reverse steps; PADS = number of extra
  context leaves allowed to be added (root-level application to a fresh X on either side).
"""
import sys, itertools, heapq
sys.setrecursionlimit(100000)

X = 'X'
def ap(*ts):
    r = ts[0]
    for a in ts[1:]:
        r = (r, a)
    return r

P = ap(X, X, X)
N = ap(X, P, X)
V = ap(X, X, X, N, N)
U = ap(X, X, P, N, V)

_sz = {}
def size(t):
    if isinstance(t, str):
        return 1
    r = _sz.get(t)
    if r is None:
        r = size(t[0]) + size(t[1]); _sz[t] = r
    return r

def show(t):
    if isinstance(t, str):
        return t
    spine = []
    while not isinstance(t, str):
        spine.append(t[1]); t = t[0]
    spine.append(t); spine.reverse()
    return ' '.join(show(s) if isinstance(s, str) else '(' + show(s) + ')' for s in spine)

def local_rev(t):
    """reverse steps at the root node of t"""
    if isinstance(t, str): return
    zA, B = t
    if isinstance(zA, str) or isinstance(B, str): return
    z, A = zA
    if isinstance(A, str): return
    Ax, v = A
    if isinstance(Ax, str): return
    x, w = Ax
    By, v2 = B
    if isinstance(By, str) or v2 != v: return
    y, w2 = By
    if w2 != w: return
    yield ap(X, x, y, z, w, v)

def rev(t):
    """all one-step reverse results anywhere in t, with the position path"""
    if isinstance(t, str): return
    for r in local_rev(t):
        yield r
    for f2 in rev(t[0]):
        yield (f2, t[1])
    for a2 in rev(t[1]):
        yield (t[0], a2)

def search(starts, maxleaves, pads=0, limit=2_000_000):
    best = {}      # term -> (size, parent, padsleft)
    heap = []
    cnt = itertools.count()
    for s in starts:
        k = (s, pads)
        if k not in best:
            best[k] = (size(s), None)
            heapq.heappush(heap, (size(s), next(cnt), s, pads))
    out = []
    n = 0
    while heap:
        sz, _, t, pl = heapq.heappop(heap)
        n += 1
        if n > limit: break
        out.append((sz, t))
        cand = list(rev(t))
        if pl > 0:
            cand += [(t, X), (X, t)]
        for c in cand:
            npl = pl - (1 if (pl > 0 and (c == (t, X) or c == (X, t))) else 0)
            sc = size(c)
            if sc > maxleaves: continue
            k = (c, npl)
            if k not in best:
                best[k] = (sc, (t, pl))
                heapq.heappush(heap, (sc, next(cnt), c, npl))
    return best, out

def chain(best, t, pl):
    ch = []
    k = (t, pl)
    while k is not None:
        ch.append(k[0])
        k = best[k][1]
    return ch

if __name__ == '__main__':
    maxl = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    pads = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    atoms = [X, 'a', 'b', 'c']
    starts = [ap(U, 'a', 'b', 'c'), ap(U, X, X, X)]
    best, out = search(starts, maxl, pads)
    print('explored', len(out))
    mn = min(out, key=lambda p: p[0])
    print('min size', mn[0], show(mn[1]))
    seen = sorted({(s, show(t)) for s, t in out})[:20]
    for s, t in seen: print(s, t)
