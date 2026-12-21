# Independent check (plain first-order term rewriting, no use of the 'apply' recursion) of the
# infinite S3 reduction claimed in PROOF.md.
#   Terms: 'X' or a pair (f, a) meaning the application f a.
#   Rule  S3:  X x y z w v -> x y (z v) (w v), at any position.
#   Q = X X X X,   b = X (X X X) X Q Q,   t_n = b (Q^n b).
# Claims checked:
#   (L1) Q y z -> X X (X z) (y z)            (one root step; checked on symbolic y, z)
#   (L2) b x ->^3 X X (X (Q x)) (X X (X (Q x)) (x (Q x)))   (checked on a symbolic x)
#   (L3) t_n ->^{n+3} C[t_{n+1}] for n = 1..N, found by exhaustive breadth-first search over ALL
#        reduction sequences of that length (so the step count is also a minimum), and t_n is not normal.
#   (L4) b b ->^3 C[t_1].
import sys
from collections import deque

X = 'X'
def app(*ts):
    t = ts[0]
    for s in ts[1:]:
        t = (t, s)
    return t

def spine(t):
    args = []
    while isinstance(t, tuple):
        args.append(t[1]); t = t[0]
    return t, args[::-1]

def root_step(t):
    h, args = spine(t)
    if h == X and len(args) >= 5:
        x, y, z, w, v = args[:5]
        r = app(x, y, (z, v), (w, v))
        return app(r, *args[5:]) if len(args) > 5 else r
    return None

def reducts(t):
    """All one-step reducts of t (every redex position)."""
    out = []
    r = root_step(t)
    # root_step only fires on the spine of length exactly >= 5 at the head; redexes are the subterms
    # X x y z w v, i.e. spine prefixes. Enumerate them all: every node whose spine has head X and exactly 5 args.
    def go(t, rebuild):
        if not isinstance(t, tuple):
            return
        h, args = spine(t)
        if h == X and len(args) == 5:
            x, y, z, w, v = args
            out.append(rebuild(app(x, y, (z, v), (w, v))))
        f, a = t
        go(f, lambda s, rebuild=rebuild, a=a: rebuild((s, a)))
        go(a, lambda s, rebuild=rebuild, f=f: rebuild((f, s)))
    go(t, lambda s: s)
    return out

def contains(t, s):
    if t == s:
        return True
    return isinstance(t, tuple) and (contains(t[0], s) or contains(t[1], s))

def size(t):
    return 1 if t == X else size(t[0]) + size(t[1])

def show(t):
    h, args = spine(t)
    return h + "".join(a if isinstance(a, str) else "(" + show(a) + ")" for a in args)

def bfs_find(start, target, maxdepth):
    """Least d <= maxdepth such that start ->^d C[target]; None if none."""
    layer = {start}
    for d in range(0, maxdepth + 1):
        if any(contains(t, target) for t in layer) and d > 0:
            return d
        if d == maxdepth:
            break
        nxt = set()
        for t in layer:
            nxt.update(reducts(t))
        layer = nxt
    return None

Q = app(X, X, X, X)
P = app(X, X, X)
b = app(X, P, X, Q, Q)

def Qn(n, t):
    for _ in range(n):
        t = (Q, t)
    return t

ok = True
# (L1) symbolic: use distinct normal "variables" that are inert: we simulate variables by fresh constants.
y, z, xv = 'y', 'z', 'x'
# extend X-detection: constants other than 'X' never form redexes (spine head must be X)
r = root_step(app(Q, y, z))
print("L1  Q y z ->", show(r)); ok &= (r == app(X, X, (X, z), (y, z)))
# (L2)
t = (b, xv); seq = [t]
for i in range(3):
    rs = reducts(t)
    assert len(rs) == 1, (i, [show(s) for s in rs])   # the reduction of b x is deterministic for 3 steps
    t = rs[0]; seq.append(t)
expect = app(X, X, (X, (Q, xv)), app(X, X, (X, (Q, xv)), (xv, (Q, xv))))
print("L2  b x ->^3", show(t), " matches:", t == expect); ok &= (t == expect)
print("    reducts after 3 steps:", len(reducts(t)), "(0 means symbolic normal form)")
# (L4)
d = bfs_find((b, b), (b, (Q, b)), 6)
print("L4  b b ->^d C[b (Q b)] with least d =", d, "; size(b b) =", size((b, b))); ok &= (d == 3)
# (L3)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 5
for n in range(1, N + 1):
    tn = (b, Qn(n, b)); tn1 = (b, Qn(n + 1, b))
    d = bfs_find(tn, tn1, n + 3)
    print(f"L3  n={n}: size(t_n)={size(tn)}, least d with t_n ->^d C[t_(n+1)]: {d} (claimed n+3={n+3})")
    ok &= (d == n + 3)
print("b =", show(b), "  t_1 = b (Q b) =", show((b, Qn(1, b))))
print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
