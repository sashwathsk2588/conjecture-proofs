"""Exhaustive test of candidate increasing measures for S3 and S4.

For every term with at most MAXL leaves (all shapes) and every one-step reduct at every position,
check mu(t) < mu(t'). Terms are nested tuples: 'X' or (f, a).

    python3 test_measure.py 12
"""
import sys
from functools import lru_cache

def terms(n, memo={}):
    if n in memo: return memo[n]
    if n == 1: r = ['X']
    else: r = [(f, a) for i in range(1, n) for f in terms(i) for a in terms(n - i)]
    memo[n] = r
    return r

def leaves(t): return 1 if t == 'X' else leaves(t[0]) + leaves(t[1])
def ldsum(t): return 0 if t == 'X' else ldsum(t[0]) + leaves(t[0]) + ldsum(t[1])

def spine(t):
    args = []
    while t != 'X':
        args.append(t[1]); t = t[0]
    return args[::-1]

def ap(*ts):
    r = ts[0]
    for a in ts[1:]: r = (r, a)
    return r

def root(rule, t):
    if t == 'X': return None
    a = spine(t)
    if len(a) != 5: return None
    x, y, z, w, v = a
    return ap(x, y, ap(z, v), ap(w, v)) if rule == 3 else ap(z, ap(x, w, v), ap(y, w, v))

def reducts(rule, t):
    if t == 'X': return
    r = root(rule, t)
    if r is not None: yield r
    for f in reducts(rule, t[0]): yield (f, t[1])
    for a in reducts(rule, t[1]): yield (t[0], a)

CANDIDATES = {
    3: {'leaves': leaves, '-ldSum': lambda t: -ldsum(t), 'leaves^3 - ldSum': lambda t: leaves(t) ** 3 - ldsum(t)},
    4: {'leaves': leaves},
}

def main():
    maxl = int(sys.argv[1]) if len(sys.argv) > 1 else 11
    for rule in (3, 4):
        steps = 0; fails = {k: 0 for k in CANDIDATES[rule]}; first = {}
        eqleaf = 0
        for n in range(1, maxl + 1):
            for t in terms(n):
                for u in reducts(rule, t):
                    steps += 1
                    if leaves(u) == leaves(t): eqleaf += 1
                    for k, mu in CANDIDATES[rule].items():
                        if not mu(t) < mu(u):
                            fails[k] += 1; first.setdefault(k, (t, u))
        print(f"S{rule}: terms<= {maxl} leaves, {steps} steps tested ({eqleaf} leaf-preserving)")
        for k in CANDIDATES[rule]:
            print(f"   {k:18s} failures {fails[k]:8d}" + (f"   e.g. {first[k]}" if k in first else ""))

main()
