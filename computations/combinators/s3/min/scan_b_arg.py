# For which normal forms y (normal forms of terms with <= L leaves) does  b y  fail to normalise within a budget?
# |b y| = 13 + |source of y|, so L = 12 covers every term  b t  with at most 25 leaves.
# NF[n] is built exactly as in ../search_min.py:  NF[n] = { apply(u, a) : u in NF[i], a in NF[n-i] }.
# Normal forms are tuples of their (normal) arguments: X = (), X c1..ck = (c1,..,ck).
# Usage: python3 scan_b_arg.py L BUDGET
import sys, threading
sys.path.insert(0, "..")
sys.setrecursionlimit(1_000_000)
threading.stack_size(512 * 1024 * 1024)
import s3lib
from s3lib import apply, Budget, show

def main():
    L = int(sys.argv[1]); B = int(sys.argv[2])
    P = ((), ()); Q = ((), (), ()); b = (P, (), Q, Q)   # P = X X X, Q = X X X X as normal forms (X with 2 / 3 arguments)
    NF = {1: {()}}
    for n in range(2, L + 1):
        cur = set()
        for i in range(1, n):
            for u in NF[i]:
                for a in NF[n - i]:
                    cur.add(apply(u, a))
        NF[n] = cur
    ys = set()
    for n in range(1, L + 1): ys |= NF[n]
    print(f"normal forms of terms with <= {L} leaves: {len(ys)}", flush=True)
    bad = []
    s3lib.BUDGET[0] = B
    for y in ys:
        s3lib._steps[0] = 0
        try:
            apply(b, y)
        except Budget:
            s3lib._memo.clear()
            bad.append(y)
    print(f"b y over budget {B}: {len(bad)} of {len(ys)}")
    for y in sorted(bad, key=lambda t: len(show(t)))[:20]:
        print("   y =", show(y))
t = threading.Thread(target=main); t.start(); t.join()
