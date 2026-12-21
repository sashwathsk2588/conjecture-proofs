# Checks, on the 'apply' recursion over normal forms (the formulation in the brief), that the
# call graph from (b, b) contains the infinite descending chain claimed in PROOF.md, section 4:
#   apply(b, a)        calls apply(a, Q a)      for every normal a        (Lemma R1)
#   apply(Q c, d)      calls apply(c, d)        for all normal c, d       (Lemma R2)
# hence apply(b, Q^n b) ->* apply(b, Q^{n+1} b) for every n >= 0.
# Normal forms are tuples of arguments (see s3lib.py):  Q = X X X X = (X,X,X),  Q a = (X,X,X,a).
import sys, threading
sys.setrecursionlimit(1_000_000); threading.stack_size(512 * 1024 * 1024)
import s3lib as L
X = ()
Q = (X, X, X); P = (X, X)
b = (P, X, Q, Q)
def Qa(a): return Q + (a,)
def Qn(n, t):
    for _ in range(n): t = Qa(t)
    return t

def direct_calls(u, a):
    """The five recursive calls made by one firing apply(u, a), as (function, argument) pairs,
    computed with the reference apply for the inner results. Only calls whose function has 4 args fire."""
    c1, c2, c3, c4 = u
    r1 = L.apply(c1, c2); r2 = L.apply(c3, a); r4 = L.apply(c4, a)
    r3 = L.apply(r1, r2)
    return [(c1, c2), (c3, a), (r1, r2), (c4, a), (r3, r4)]

def calls_closure(u, a, depth):
    """All firing calls reachable from (u, a) within 'depth' levels (inner results computed only for
    calls that are themselves finite -- each is checked under a step budget)."""
    seen = set(); frontier = [(u, a)]
    for _ in range(depth):
        nxt = []
        for (f, x) in frontier:
            if len(f) < 4 or (f, x) in seen: continue
            seen.add((f, x))
            c1, c2, c3, c4 = f
            subs = [(c1, c2), (c3, x), (c4, x)]
            res = {}
            for k, (g, y) in enumerate(subs):
                L._steps[0] = 0; L.BUDGET[0] = 10**5
                try: res[k] = L.apply(g, y)
                except (L.Budget, RecursionError): res[k] = None
            nxt += subs
            if res[0] is not None and res[1] is not None:
                r1, r2 = res[0], res[1]; nxt.append((r1, r2))
                L._steps[0] = 0
                try: r3 = L.apply(r1, r2)
                except (L.Budget, RecursionError): r3 = None
                if r3 is not None and res[2] is not None: nxt.append((r3, res[2]))
        frontier = nxt
    return seen

def main():
    ok = True
    # R1 / R2 on all normal forms a, c, d up to size 9 (exhaustive), by inspecting the call tree.
    def reaches(u, a, target, depth=4):
        return target in calls_closure(u, a, depth)
    cnt = 0
    for n in range(1, 10):
        for a in L.nfs(n):
            cnt += 1
            if not reaches(b, a, (a, Qa(a))) and len(a) == 4:
                print("R1 FAILED for a =", L.show(a)); ok = False
    print(f"R1 apply(b,a) reaches the call apply(a, Q a): checked all {cnt} normal a of size <= 9 (asserted for the 4-argument ones; for the others that call is the trivial non-firing case)")
    cnt = 0
    for n in range(1, 8):
        for c in L.nfs(n):
            if len(c) != 4: continue
            for m in range(1, 6):
                for d in L.nfs(m):
                    cnt += 1
                    if not reaches(Qa(c), d, (c, d), 2):
                        print("R2 FAILED", L.show(c), L.show(d)); ok = False
    print(f"R2 apply(Q c, d) calls apply(c, d): checked {cnt} pairs (c with 4 args, size<=7; d size<=5)")
    # the chain itself
    for n in range(0, 6):
        tgt = (b, Qn(n + 1, b))
        if not reaches(b, Qn(n, b), tgt, n + 4):
            print("chain FAILED at n =", n); ok = False
        else:
            print(f"chain: apply(b, Q^{n} b) reaches apply(b, Q^{n+1} b)")
    # and the reference recursion on (b, b) indeed does not terminate within a large budget
    L._steps[0] = 0; L.BUDGET[0] = 10**6; L._memo.clear()
    try:
        L.apply(b, b); print("apply(b,b) TERMINATED -- contradiction"); ok = False
    except (L.Budget, RecursionError) as e:
        print("apply(b,b): no result,", type(e).__name__, "after", L._steps[0], "firing calls")
    print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")

threading.Thread(target=main).start()
