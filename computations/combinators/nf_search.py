# Sole combinatory calculus over one combinator X of arity 5, both orthogonal and non-erasing:
#   S3 x y z w v -> x y (z v) (w v)        S4 x y z w v -> z (x w v) (y w v)
# For orthogonal non-erasing systems, weak normalisation = strong normalisation, so the calculus terminates
# iff every term has a normal form. Normal forms are computed compositionally: nf(f a) = apply(nf f, nf a),
# where apply(u, b) for normal u, b is either the application itself (u has < 4 arguments) or the contractum
# evaluated innermost. A call apply(u, b) that re-enters itself is a genuine loop  u b ->+ C[u b].
import sys, time
sys.setrecursionlimit(1_000_000)
import threading
threading.stack_size(512 * 1024 * 1024)

class Budget(Exception): pass
class Loop(Exception):
    def __init__(self, key): self.key = key

def run(which, N, budget):
    left = [-1]; right = [-1]; nargs = [0]; size = [1]      # node 0 is the combinator
    cons = {}
    def mk(u, b):
        k = (u, b); i = cons.get(k)
        if i is None:
            i = len(left); cons[k] = i; left.append(u); right.append(b); nargs.append(nargs[u] + 1); size.append(size[u] + size[b])
        return i
    memo = {}; steps = [0]; INP = -2
    def apply(u, b):
        if nargs[u] < 4: return mk(u, b)
        k = (u, b); r = memo.get(k)
        if r is not None:
            if r == INP: raise Loop(k)
            return r
        steps[0] += 1
        if steps[0] > budget: raise Budget()
        memo[k] = INP
        c4 = right[u]; t = left[u]; c3 = right[t]; t = left[t]; c2 = right[t]; t = left[t]; c1 = right[t]
        try:
            if which == "S3":   # c1 c2 (c3 b) (c4 b)
                r = apply(apply(apply(c1, c2), apply(c3, b)), apply(c4, b))
            else:               # c3 (c1 c4 b) (c2 c4 b)
                r = apply(apply(c3, apply(apply(c1, c4), b)), apply(apply(c2, c4), b))
        except (Loop, Budget):
            del memo[k]; raise
        memo[k] = r
        return r
    def show(i):
        return "X" if i == 0 else (show(left[i]) + (show(right[i]) if right[i] == 0 else "(" + show(right[i]) + ")"))
    NF = {1: {0}}
    report = {"loops": [], "blown": [], "max_nf_size": 1}
    t0 = time.time()
    for n in range(2, N + 1):
        cur = set(); pairs = 0
        for i in range(1, n):
            for u in NF[i]:
                for b in NF[n - i]:
                    pairs += 1; steps[0] = 0
                    try:
                        r = apply(u, b); cur.add(r)
                        if size[r] > report["max_nf_size"]: report["max_nf_size"] = size[r]
                    except Loop as e:
                        if len(report["loops"]) < 3: report["loops"].append((n, show(u), show(b), show(e.key[0]), show(e.key[1])))
                        else: report["loops"].append(None)
                    except Budget:
                        if len(report["blown"]) < 3: report["blown"].append((n, show(u), show(b)))
                        else: report["blown"].append(None)
        NF[n] = cur
        print(f"  {which} size {n:2d}: pairs {pairs:9d}, distinct normal forms {len(cur):8d}, largest nf so far {report['max_nf_size']}, loops {len(report['loops'])}, over budget {len(report['blown'])}, {time.time()-t0:5.1f}s", flush=True)
        if report["loops"] or len(report["blown"]) > 50 or time.time() - t0 > 150: break
    return report

def main():
    N = int(sys.argv[1]); budget = int(sys.argv[2])
    for which in ("S3", "S4"):
        rep = run(which, N, budget)
        print(which, "first loops:", [x for x in rep["loops"] if x][:2])
        print(which, "first over-budget:", [x for x in rep["blown"] if x][:3])
t = threading.Thread(target=main); t.start(); t.join()
