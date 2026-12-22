# Validate the compositional C++ evaluator against plain tree rewriting (no sharing, no memo, no apply recursion).
# For random terms of the given sizes, normalise by repeatedly contracting the leftmost-outermost redex in the explicit
# tree, and compare the resulting normal form (printed in the evaluator's own format: X followed by its arguments)
# with the evaluator's output for the same source term.
#   python3 validate_plain.py EVALBINARY COUNT MINSIZE MAXSIZE SEED
import sys, random, subprocess
sys.setrecursionlimit(100000)
X = 'X'
def spine(t):
    args = []
    while isinstance(t, tuple): args.append(t[1]); t = t[0]
    return t, args[::-1]
def app(*ts):
    t = ts[0]
    for s in ts[1:]: t = (t, s)
    return t
def step(t):
    """contract the leftmost-outermost redex (a node whose spine is X with exactly 5 args); None if normal."""
    if not isinstance(t, tuple): return None
    h, args = spine(t)
    if h == X and len(args) == 5:
        x, y, z, w, v = args
        return app(x, y, (z, v), (w, v))
    f, a = t
    r = step(f)
    if r is not None: return (r, a)
    r = step(a)
    if r is not None: return (f, r)
    return None
def plain_nf(t, cap=2_000_000):
    n = 0
    while True:
        r = step(t)
        if r is None: return t, n
        t = r; n += 1
        if n > cap: return None, n
def fmt(t):   # evaluator's show(): X followed by arguments, nested args parenthesised
    h, args = spine(t)
    return "X" + "".join(" X" if a == X else " (" + fmt(a) + ")" for a in args)
def src(t):
    return "X" if t == X else src(t[0]) + ("X" if t[1] == X else "(" + src(t[1]) + ")")
def rand_term(n, rnd):
    if n == 1: return X
    i = rnd.randint(1, n - 1)
    return (rand_term(i, rnd), rand_term(n - i, rnd))
def rand_spine_term(n, rnd):
    """X applied to 4..7 arguments (mostly redexes) whose sizes sum to n-1, each argument again spine-shaped; produces long reductions."""
    if n == 1: return X
    k = rnd.randint(1, min(7, n - 1))
    cuts = sorted(rnd.sample(range(1, n - 1), k - 1)) if k > 1 else []
    sizes = [b - a for a, b in zip([0] + cuts, cuts + [n - 1])]
    return app(X, *[rand_spine_term(m, rnd) for m in sizes])
P = app(X, X, X); Q = app(X, X, X, X); B = app(X, P, X, Q, Q)
def main():
    exe, cnt, lo, hi, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    rnd = random.Random(seed); ok = 0; skipped = 0; maxsteps = 0
    for k in range(cnt):
        n = rnd.randint(lo, hi)
        if k % 3 == 2:   # b applied to a random argument, and more: long reductions (b = X (XXX) X (XXXX) (XXXX))
            m = rnd.randint(1, max(1, n - 13)); a = rand_spine_term(m, rnd) if k % 2 else rand_term(m, rnd)
            t = (B, a) if rnd.random() < 0.7 else (a, B) if rnd.random() < 0.5 else (B, (Q, a))
        else:
            t = rand_spine_term(n, rnd) if k % 2 else rand_term(n, rnd)
        nf, st = plain_nf(t)
        if nf is None: skipped += 1; continue
        out = subprocess.run([exe, "eval", src(t), "100000", "1000000", "1000000"], capture_output=True, text=True).stdout
        line = [l for l in out.splitlines() if l.startswith("nf: ")]
        assert line, ("evaluator did not normalise", src(t), out)
        assert line[0][4:] == fmt(nf), ("MISMATCH", src(t))
        ok += 1; maxsteps = max(maxsteps, st)
    print(f"validated {ok} random terms of {lo}..{hi} leaves (plain-rewriting step counts up to {maxsteps}), {skipped} skipped (plain rewriting over cap); all normal forms identical")
main()
