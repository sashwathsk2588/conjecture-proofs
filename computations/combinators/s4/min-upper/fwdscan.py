#!/usr/bin/env python3
"""Forward scan of undecided small terms: innermost fold to the first frame (X with 5 args whose
evaluation exceeds the budget), then greedy innermost frame descent (min/explore14.py machinery);
every visited frame is tested for a subterm  X X P N V _ _ _  (an instance of U a b c).
Uses ../audit/engine.py and ../min/explore14.py read-only.
usage: fwdscan.py "TERM" MAXFRAMES BUDGET
"""
import os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'audit'))
sys.path.insert(0, os.path.join(HERE, '..', 'min'))
import engine as E
from engine import ap
from explore14 import X, greedy_digit, has_U, budget_nf, is_frame


def parse_flat(s):
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split()
    pos = [0]

    def p():
        items = []
        while pos[0] < len(toks) and toks[pos[0]] != ')':
            if toks[pos[0]] == '(':
                pos[0] += 1
                items.append(p())
                pos[0] += 1
            else:
                items.append('X')
                pos[0] += 1
        return items
    return p()


def build(it):
    if it == 'X':
        return X
    r = build(it[0])
    for a in it[1:]:
        r = ap(r, build(a))
    return r


def main():
    term = sys.argv[1]
    maxf = int(sys.argv[2])
    budget = int(sys.argv[3])
    items = parse_flat(term)
    args = [build(i) for i in items]
    cur = args[0]
    cand = None
    k = 0
    for k, a in enumerate(args[1:], 1):
        cand = ap(cur, a)
        r = budget_nf(cand, 20000)
        if r is None:
            break
        cur = r[0]
    else:
        print('RESULT normalises in fold; leaves', E.leaves_count(cur))
        return
    t = cand
    if not is_frame(t):
        print('RESULT first overflow term is not a frame (arg %d)' % k)
        return
    print('first frame at arg', k, 'dag', len(E.subterms(t)), flush=True)
    digits = ''
    T0 = time.time()
    for i in range(maxf):
        u = has_U(t)
        if u is not None:
            print('FOUND U-subterm at frame', i, 'digits', digits)
            return
        d = greedy_digit(t, budget)
        if d == 0:
            print('RESULT all digits finish: frame', i, 'normalises?')
            return
        digits += str(d)
        t, _ = E.next_digit(t, d)
        if i % 50 == 0:
            print('frame', i, 'dag', len(E.subterms(t)), 't', round(time.time() - T0), flush=True)
    print('RESULT no U hit in', maxf, 'frames; digits', digits[:60])


main()
