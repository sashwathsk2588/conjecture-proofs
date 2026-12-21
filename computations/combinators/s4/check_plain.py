#!/usr/bin/env python3
"""Plain rewriting on trees (no memoisation, no sharing, no hash-consing) for S4:  X x y z w v -> z (x w v) (y w v).
Used to cross-check the C++ evaluator on terms that normalise, and (with --cert) to check a loop certificate.
Terms: nested tuples; 'X' is the leaf.  Usage:
   check_plain.py TERM [MAXSTEPS]          normalise TERM (e.g. 'X(XX)X'), leftmost-outermost, report steps and nf leaf count
"""
import sys
sys.setrecursionlimit(10**7)
def parse(s):
    s = s.replace(" ", ""); pos = 0
    def atom():
        nonlocal pos
        if s[pos] == 'X': pos += 1; return 'X'
        assert s[pos] == '('; pos += 1; t = term(); assert s[pos] == ')'; pos += 1; return t
    def term():
        nonlocal pos
        t = atom()
        while pos < len(s) and s[pos] in 'X(': t = (t, atom())
        return t
    t = term(); assert pos == len(s); return t
def spine(t):
    args = []
    while t != 'X': t, a = t; args.append(a)
    return args[::-1]            # head is always X
def build(args):
    t = 'X'
    for a in args: t = (t, a)
    return t
def leaves(t):
    n = 0; st = [t]
    while st:
        x = st.pop()
        if x == 'X': n += 1
        else: st.append(x[0]); st.append(x[1])
    return n
def step(t):
    """one leftmost-outermost step; returns (new_term, True) or (t, False) if t is normal"""
    args = spine(t)
    if len(args) >= 5:
        x, y, z, w, v = args[:5]
        return build_app(z, app(x, w, v), app(y, w, v), args[5:]), True
    for i, a in enumerate(args):
        na, ok = step(a)
        if ok: return build(args[:i] + [na] + args[i+1:]), True
    return t, False
def app(*ts):
    r = ts[0]
    for a in ts[1:]: r = (r, a)
    return r
def build_app(z, p, q, rest):
    r = ((z, p), q)
    for a in rest: r = (r, a)
    return r
def normalise(t, maxsteps):
    n = 0
    while True:
        t, ok = step(t)
        if not ok: return t, n
        n += 1
        if n > maxsteps: return None, n
if __name__ == "__main__":
    t = parse(sys.argv[1]); mx = int(sys.argv[2]) if len(sys.argv) > 2 else 10**6
    r, n = normalise(t, mx)
    print("leaves in:", leaves(t))
    print("NORMALISES in %d leftmost-outermost steps; nf leaves %d" % (n, leaves(r)) if r is not None else "not normal after %d steps" % n)
