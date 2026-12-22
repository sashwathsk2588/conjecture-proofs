# Look for small terms x such that  x Z ->* C[b Z]  for a fresh symbol Z (so that, for every z, x z ->* C[b z]).
# Then b x has an infinite reduction (argument written in README.md), and |b x| = 13 + |x|.
# Plain tree rewriting (all redex positions), breadth-first, with explicit caps on states and term size.
# A cap hit is only recorded as "undecided", never as a negative.
# Usage: python3 find_x.py MAXLEAVES [STATE_CAP]
import sys
sys.setrecursionlimit(100000)
X = 'X'; Z = 'Z'
def app(*ts):
    t = ts[0]
    for s in ts[1:]: t = (t, s)
    return t
P = app(X, X, X); Q = app(X, X, X, X); b = app(X, P, X, Q, Q)
bZ = (b, Z)

def spine(t):
    args = []
    while isinstance(t, tuple):
        args.append(t[1]); t = t[0]
    return t, args[::-1]

def reducts(t):
    out = []
    if not isinstance(t, tuple): return out
    h, args = spine(t)
    if h == X and len(args) == 5:
        x, y, z, w, v = args
        out.append(app(x, y, (z, v), (w, v)))
    f, a = t
    for f2 in reducts(f): out.append((f2, a))
    for a2 in reducts(a): out.append((f, a2))
    return out

def contains(t, s):
    if t == s: return True
    return isinstance(t, tuple) and (contains(t[0], s) or contains(t[1], s))

def size(t):
    return 1 if not isinstance(t, tuple) else size(t[0]) + size(t[1])

def terms(n, _c={}):
    if n in _c: return _c[n]
    if n == 1: r = [X]
    else:
        r = []
        for i in range(1, n):
            for f in terms(i):
                for a in terms(n - i): r.append((f, a))
    _c[n] = r
    return r

def show(t):
    if t == X or t == Z: return t
    f, a = t
    return show(f) + (" " + a if not isinstance(a, tuple) else " (" + show(a) + ")")

def search(x, cap, szcap):
    start = (x, Z)
    seen = {start}; frontier = [start]
    if contains(start, bZ): return "yes", 0
    steps = 0
    while frontier:
        nxt = []
        steps += 1
        for t in frontier:
            for r in reducts(t):
                if r in seen: continue
                if size(r) > szcap: return "undecided", steps
                seen.add(r)
                if contains(r, bZ): return "yes", steps
                nxt.append(r)
                if len(seen) > cap: return "undecided", steps
        frontier = nxt
    return "no", steps

def main():
    N = int(sys.argv[1]); cap = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    for n in range(1, N + 1):
        yes = []; und = 0; no = 0
        for x in terms(n):
            res, st = search(x, cap, 120)
            if res == "yes": yes.append((x, st))
            elif res == "undecided": und += 1
            else: no += 1
        print(f"|x|={n}: terms {len(terms(n))} yes {len(yes)} no {no} undecided {und}", flush=True)
        for x, st in yes[:6]: print("   x =", show(x), " (reaches b Z after", st, "BFS layers)  |b x| =", 13 + n, flush=True)
main()
