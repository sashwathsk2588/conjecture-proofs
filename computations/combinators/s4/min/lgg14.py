#!/usr/bin/env python3
"""Search aid: replay a digit file of T14's descent, collect the frames at the start of
every occurrence of a given digit block, and anti-unify them (least general generalisation).
Prints the lgg's size and number of variables, and which registers vary.

usage: python3 lgg14.py DIGITFILE BLOCK [MAXOCC]
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'audit'))
sys.path.insert(0, HERE)
import engine as E
from engine import ap, leaf, nf, FF, AA, app2
from explore14 import X, P


def lgg2(s, t, table, memo):
    """anti-unifier of s and t; table maps (s,t) pairs to shared variables"""
    st = [(s, t)]
    while st:
        p = st[-1]
        if p in memo:
            st.pop(); continue
        a, b = p
        if a == b:
            memo[p] = a; st.pop(); continue
        if p in table:
            memo[p] = table[p]; st.pop(); continue
        if FF[a] >= 0 and FF[b] >= 0 and not E.NAME[a] and not E.NAME[b] and \
                not (a in VARS or b in VARS):
            ch = [(FF[a], FF[b]), (AA[a], AA[b])]
            pend = [c for c in ch if c not in memo]
            if pend:
                st.extend(pend); continue
            memo[p] = app2(memo[ch[0]], memo[ch[1]]); st.pop(); continue
        v = leaf('g%d' % len(table)); VARS.add(v); table[p] = v
        memo[p] = v; st.pop()
    return memo[(s, t)]


VARS = set()


def frames_at(digits, positions):
    pre = ap(X, X, X, P, X, X, X, X, X, X, X)
    m13, _ = nf(pre)
    t = ap(m13, X)
    want = set(positions); out = {}
    for i in range(max(positions) + 1):
        if i in want:
            out[i] = t
        if i < len(digits):
            t, _ = E.next_digit(t, int(digits[i]))
    return [out[p] for p in positions]


def main():
    digits = open(sys.argv[1]).read().strip()
    block = sys.argv[2]
    maxocc = int(sys.argv[3]) if len(sys.argv) > 3 else 50
    pos = []; i = digits.find(block)
    while i >= 0 and len(pos) < maxocc:
        pos.append(i); i = digits.find(block, i + 1)
    print('occurrences', pos)
    fr = frames_at(digits, pos)
    g = fr[0]
    for f in fr[1:]:
        table = {}
        g = lgg2(g, f, table, {})
    vs = [x for x in E.subterms(g) if x in VARS]
    regs = E.frame_parts(g)
    print('lgg dag', len(E.subterms(g)), 'vars', len(vs))
    for k, r in enumerate(regs):
        print(' reg', k + 1, 'dag', len(E.subterms(r)), 'vars', len([x for x in E.subterms(r) if x in VARS]))


if __name__ == '__main__':
    main()
