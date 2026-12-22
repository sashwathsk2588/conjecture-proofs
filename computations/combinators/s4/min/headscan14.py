#!/usr/bin/env python3
"""Search aid: other reduction strategies for T14.  Single rewrite steps on hash-consed
terms (each step = one genuine tree step at one position), strategy:
  head   : contract the head redex (spine X with >= 5 args) only; if none, contract the
           leftmost-outermost redex.
Every new node is tested against U a b c and the base-path frames of U a b c (a, b, c
pattern variables) and Sigma.

usage: python3 headscan14.py STEPS
"""
import os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'audit'))
sys.path.insert(0, HERE)
import engine as E
from engine import ap, leaf, nf, match, spine, FF, AA, NAME, app2
from explore14 import X, P, U, SD, has_U

sys.setrecursionlimit(1000000)


def lo_step(t):
    """one leftmost-outermost step; returns new term or None if normal"""
    if E.is_normal(t):
        return None
    if E.frozen_is_redex(t):
        h, a = spine(t)
        x, y, z, w, v = a[:5]
        return ap(z, ap(x, w, v), ap(y, w, v))
    f, a = FF[t], AA[t]
    r = lo_step(f)
    if r is not None:
        return app2(r, a)
    r = lo_step(a)
    return app2(f, r)


def head_step(t):
    h, args = spine(t)
    if FF[h] < 0 and NAME[h] == 'X' and len(args) >= 5:
        x, y, z, w, v = args[:5]
        return ap(ap(z, ap(x, w, v), ap(y, w, v)), *args[5:])
    return lo_step(t)


def main():
    steps = int(sys.argv[1])
    a_, b_, c_ = leaf('a'), leaf('b'), leaf('c')
    ABC = {a_, b_, c_}
    m, _ = nf(ap(U, a_, b_))
    f = ap(m, c_)
    pats = [f]
    for ch in SD['base']:
        f, _ = E.next_digit(f, int(ch)); pats.append(f)
    def key(t):
        h, a = spine(t)
        if not (FF[h] < 0 and NAME[h] == 'X' and len(a) == 5):
            return None
        return len(spine(a[0])[1]), len(spine(a[1])[1])
    byk = {}
    for j, p in enumerate(pats):
        byk.setdefault(key(p), []).append((j, p))
    t = ap(X, X, X, P, X, X, X, X, X, X, X, X)
    tested = set()
    for i in range(steps):
        for x in E.subterms(t):
            if x in tested:
                continue
            tested.add(x)
            h, a = spine(x)
            if FF[h] < 0 and NAME[h] == 'X' and len(a) >= 7 and a[:4] == [X, P, N_, V_]:
                print('HIT U at step', i, flush=True); return
            k = key(x)
            for j, p in byk.get(k, []):
                if match(p, x, lambda q: q in ABC) is not None:
                    print('HIT base[%d] at step %d' % (j, i), flush=True); return
        t2 = head_step(t)
        if t2 is None:
            print('normal form after', i, 'steps'); return
        t = t2
        if i % 200 == 0:
            h, a = spine(t)
            print('step', i, 'spine', len(a), 'dag', len(E.subterms(t)), 'tested', len(tested), flush=True)
    print('no hit in', steps, 'steps')


N_ = ap(X, P, X)
V_ = ap(X, X, X, N_, N_)

if __name__ == '__main__':
    main()
