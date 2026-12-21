# Core library for S3:  X x y z w v -> x y (z v) (w v).
# A normal form is represented as a Python tuple of its (normal) arguments:  X = (),  X c1 .. ck = (c1, .., ck), k <= 4.
# size = number of X leaves.
import sys
from functools import lru_cache
sys.setrecursionlimit(100000)

X = ()

def size(u):
    return 1 + sum(size(c) for c in u)

class Budget(Exception):
    pass

_memo = {}
_steps = [0]
BUDGET = [10**7]

def apply(u, b):
    """nf(u b) for normal u, b (the 'apply' recursion of the brief)."""
    if len(u) < 4:
        return u + (b,)
    key = (u, b)
    r = _memo.get(key)
    if r is not None:
        return r
    _steps[0] += 1
    if _steps[0] > BUDGET[0]:
        raise Budget()
    c1, c2, c3, c4 = u
    r = apply(apply(apply(c1, c2), apply(c3, b)), apply(c4, b))
    _memo[key] = r
    return r

_nf_by_size = {1: [X]}
def nfs(n):
    """All normal forms with exactly n leaves."""
    if n in _nf_by_size:
        return _nf_by_size[n]
    out = []
    # X c1..ck, sizes s1+..+sk = n-1, k in 1..4
    def rec(prefix, remaining):
        if remaining == 0:
            if prefix:
                out.append(tuple(prefix))
            return
        if len(prefix) == 4:
            return
        for s in range(1, remaining + 1):
            for c in nfs(s):
                prefix.append(c)
                rec(prefix, remaining - s)
                prefix.pop()
    rec([], n - 1)
    _nf_by_size[n] = out
    return out

def show(u):
    if not u:
        return "X"
    return "X" + "".join(show(c) if not c else "(" + show(c) + ")" for c in u)

def pairs_upto(N):
    """All pairs (u,b) of normal forms with size(u)+size(b) <= N."""
    for n in range(2, N + 1):
        for i in range(1, n):
            for u in nfs(i):
                for b in nfs(n - i):
                    yield n, u, b
