#!/usr/bin/env python3
"""Variant of fwdscan.py: at each frame the descent chooses at random between the two independent
digit chains (digits 1,2,3,6 via c1 c4 / c3, and digits 4,5 via c2 c4), taking in each chain the
first digit whose subcomputation exceeds the budget.  Several seeds give several descents.
Every visited frame is tested for a subterm  X X P N V _ _ _.
usage: fwdscan2.py "TERM" MAXFRAMES BUDGET SEED
"""
import os, sys, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'audit'))
sys.path.insert(0, os.path.join(HERE, '..', 'min'))
import engine as E
from engine import ap
from explore14 import X, has_U, budget_nf, is_frame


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


def options(t, budget):
    """digits (at most one per chain) whose computation exceeds the budget"""
    c1, c2, c3, c4, b = E.frame_parts(t)
    opts = []
    r = budget_nf(ap(c1, c4), budget)
    if r is None:
        opts.append(1)
    else:
        r2 = budget_nf(ap(r[0], b), budget)
        if r2 is None:
            opts.append(2)
        else:
            r3 = budget_nf(ap(c3, r2[0]), budget)
            if r3 is None:
                opts.append(3)
    r = budget_nf(ap(c2, c4), budget)
    if r is None:
        opts.append(4)
    else:
        r2 = budget_nf(ap(r[0], b), budget)
        if r2 is None:
            opts.append(5)
    if not opts:
        opts.append(6)   # digits 1-5 all finish within the budget; digit 6 is the remaining step
    return opts


def main():
    term, maxf, budget, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    rnd = random.Random(seed)
    args = [build(i) for i in parse_flat(term)]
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
        print('RESULT normalises in fold')
        return
    t = cand
    if not is_frame(t):
        print('RESULT not a frame')
        return
    digits = ''
    for i in range(maxf):
        if has_U(t) is not None:
            print('FOUND U-subterm at frame', i, 'digits', digits)
            return
        opts = options(t, budget)
        if not opts:
            print('RESULT no digit exceeds budget at frame', i)
            return
        d = rnd.choice(opts)
        digits += str(d)
        t, _ = E.next_digit(t, d)
    print('RESULT no U hit in %d frames (seed %d, dag %d); digits %s' % (maxf, seed, len(E.subterms(t)), digits[:60]))


main()
