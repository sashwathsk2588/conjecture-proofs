#!/usr/bin/env python3
"""Exploration (search aid only, not the certificate): follow the innermost-evaluation
descent of T14 = X X X (X X X) X X X X X X X X and, at every frame, look for
  (a) a subterm whose spine is  X X P N V a b c ...   (an instance of U a b c),
  (b) a match of the frame against one of the 1309 frames f_0..f_1308 of the
      schematic base path of U a b c (pattern variables a, b, c),
  (c) a match against Sigma (pattern variables z1..z24 and a, b, c).
Uses ../audit/engine.py read-only.  Digits are chosen greedily: the first digit (in
innermost-evaluation order 1,2,3,4,5,6) whose subcomputation exceeds a step budget.

usage: python3 explore14.py MAXFRAMES BUDGET
"""
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'audit'))
import engine as E
from engine import ap, leaf, nf, spine, match, FF, AA, NAME, subst

X = E.XL
P = ap(X, X, X); N = ap(X, P, X); V = ap(X, X, X, N, N); U = ap(X, X, P, N, V)
SD = json.load(open(os.path.join(HERE, '..', 'fresh', 'sigma_data.json')))


def budget_nf(t, budget):
    """nf with a step budget; None if over budget"""
    E.LIMIT[0] = E.STEPS[0] + budget
    try:
        return nf(t)
    except E.Diverge:
        return None
    finally:
        E.LIMIT[0] = 10 ** 18


def is_frame(t):
    h, a = spine(t)
    return FF[h] < 0 and NAME[h] == 'X' and len(a) == 5


def greedy_digit(t, budget):
    """first digit whose computation does not finish within budget, and its next frame"""
    c1, c2, c3, c4, b = E.frame_parts(t)
    s14 = ap(c1, c4)
    r = budget_nf(s14, budget)
    if r is None:
        return 1
    m1 = r[0]
    r = budget_nf(ap(m1, b), budget)
    if r is None:
        return 2
    m = r[0]
    r = budget_nf(ap(c3, m), budget)
    if r is None:
        return 3
    m2 = r[0]
    r = budget_nf(ap(c2, c4), budget)
    if r is None:
        return 4
    r = budget_nf(ap(r[0], b), budget)
    if r is None:
        return 5
    m3 = r[0]
    r = budget_nf(ap(m2, m3), budget)
    if r is None:
        return 6
    return 0


def has_U(t):
    for x in E.subterms(t):
        h, a = spine(x)
        if FF[h] < 0 and NAME[h] == 'X' and len(a) >= 7 and a[:4] == [X, P, N, V]:
            return x
    return None


def main():
    maxf = int(sys.argv[1]); budget = int(sys.argv[2])
    a_, b_, c_ = leaf('a'), leaf('b'), leaf('c')
    ABC = {a_, b_, c_}
    # base path frames of U a b c
    m, _ = nf(ap(U, a_, b_))
    f = ap(m, c_)
    basef = [f]
    for ch in SD['base']:
        f, _ = E.next_digit(f, int(ch)); basef.append(f)
    ids = []
    for hd, ch in SD['sigma_nodes']:
        ids.append(ap(leaf(hd), *[ids[c] for c in ch]))
    Sig = ids[SD['sigma_root']]
    ZV = {leaf(hd) for hd, ch in SD['sigma_nodes'] if hd.startswith('z')}
    isv = lambda p: p in ZV or p in ABC
    isabc = lambda p: p in ABC

    pre = ap(X, X, X, P, X, X, X, X, X, X, X)       # 13-leaf prefix
    m13, k13 = nf(pre)
    t = ap(m13, X)
    print('T14 leaves', E.leaves_count(ap(pre, X)), ' prefix nf steps', k13,
          ' prefix nf leaves', E.leaves_count(m13), 'dag', len(E.subterms(m13)), flush=True)
    digits = ''
    for i in range(maxf):
        u = has_U(t)
        hit = []
        if u is not None:
            hit.append('U-subterm')
        for j, bf in enumerate(basef):
            e = match(bf, t, isabc)
            if e is not None:
                hit.append('base[%d]' % j); break
        if match(Sig, t, isv) is not None:
            hit.append('Sigma')
        if hit or i % 50 == 0:
            print('frame %d digits=%s dag=%d hits=%s' % (i, digits[-30:], len(E.subterms(t)), hit),
                  flush=True)
        if hit:
            print('FOUND at frame', i, 'digits', digits)
            return
        d = greedy_digit(t, budget)
        if d == 0:
            print('frame %d: all six digits finish within budget -> frame normalises?' % i)
            return
        digits += str(d)
        t, _ = E.next_digit(t, d)
    print('no hit; digits', digits)


if __name__ == '__main__':
    main()
