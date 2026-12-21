# Search for the smallest S3 term without normal form, by size (number of X leaves).
# Complete for terms: NF[n] = set of normal forms of ALL terms with n leaves (a term of size n>1 is f a with
# sizes i, n-i, and nf(f a) = apply(nf f, nf a)). A pair whose apply recursion re-enters itself (Loop)
# or exceeds the step budget (Budget) is reported; Budget is NOT a proof of non-termination, only a flag.
# Usage: python3 search_min.py MAXSIZE BUDGET
import sys, time, threading
sys.setrecursionlimit(1_000_000)
threading.stack_size(512 * 1024 * 1024)

class Budget(Exception): pass
class Loop(Exception): pass

def main():
    N = int(sys.argv[1]); budget = int(sys.argv[2])
    left = [-1]; right = [-1]; nargs = [0]; size = [1]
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
            if r == INP: raise Loop()
            return r
        steps[0] += 1
        if steps[0] > budget: raise Budget()
        memo[k] = INP
        c4 = right[u]; t = left[u]; c3 = right[t]; t = left[t]; c2 = right[t]; t = left[t]; c1 = right[t]
        try:
            r = apply(apply(apply(c1, c2), apply(c3, b)), apply(c4, b))
        except (Loop, Budget, RecursionError):
            del memo[k]; raise
        memo[k] = r
        return r
    def show(i):
        return "X" if i == 0 else (show(left[i]) + (show(right[i]) if right[i] == 0 else "(" + show(right[i]) + ")"))
    NF = {1: {0}}
    t0 = time.time()
    for n in range(2, N + 1):
        cur = set(); pairs = 0; bad = []
        for i in range(1, n):
            for u in NF[i]:
                for b in NF[n - i]:
                    pairs += 1; steps[0] = 0
                    try:
                        cur.add(apply(u, b))
                    except (Loop, Budget, RecursionError) as e:
                        bad.append((type(e).__name__, show(u), show(b)))
        NF[n] = cur
        print(f"size {n:2d}: pairs {pairs:10d}, distinct nfs {len(cur):9d}, non-normalising pairs {len(bad)}, {time.time()-t0:6.1f}s", flush=True)
        for x in bad[:10]:
            print("   ", x, flush=True)
        if bad:
            break

t = threading.Thread(target=main); t.start(); t.join()
