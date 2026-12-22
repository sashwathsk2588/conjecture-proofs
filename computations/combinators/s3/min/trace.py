# Look at the in-progress call stack of the apply recursion when an over-budget pair runs out of budget: a
# self-similar divergence shows up as one normal form R recurring as the function, with arguments s_0, s_1, ...
# (Diagnostic only; the proofs are the certificates of cert_schema.py.)
#   python3 trace.py BUDGET LOG [LOG...]
import sys, threading
from collections import Counter
sys.setrecursionlimit(1_000_000)
threading.stack_size(512 * 1024 * 1024)
from cert_check import parse, spine, show
from sources_over_lib import read_pairs

def nf_tuple(t):
    h, args = spine(t)
    return tuple(nf_tuple(a) for a in args)

def term(u):
    t = 'X'
    for c in u: t = (t, term(c))
    return t

def main():
    B = int(sys.argv[1])
    for k, (n, w, i, u, b) in enumerate(read_pairs(sys.argv[2:])):
        stack = []; memo = {}; steps = [0]; best = []
        class Out(Exception): pass
        def apply(f, a):
            if len(f) < 4: return f + (a,)
            key = (f, a)
            if key in memo: return memo[key]
            steps[0] += 1
            if steps[0] > B: raise Out()
            stack.append(key)
            c1, c2, c3, c4 = f
            r = apply(apply(apply(c1, c2), apply(c3, a)), apply(c4, a))
            stack.pop(); memo[key] = r
            return r
        try:
            apply(nf_tuple(parse(u)), nf_tuple(parse(b)))
            print(k, "terminated"); continue
        except Out:
            pass
        cnt = Counter(f for f, a in stack)
        cands = sorted([f for f, c in cnt.items() if c >= 4], key=lambda f: len(show(term(f))))
        print(f"pair {k}: stack depth {len(stack)}, {len(cands)} recurring functions")
        for R in cands[:3]:
            args = [a for f, a in stack if f == R][:4]
            print("   R =", show(term(R)), " occurrences", cnt[R])
            for a in args: print("        s =", show(term(a))[:260])

t = threading.Thread(target=main); t.start(); t.join()
