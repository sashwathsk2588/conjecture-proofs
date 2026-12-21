#!/usr/bin/env python3
"""Numerical EVIDENCE (not proof) for PROOF.md section 4.  Uses the memoised normal-form
evaluator in evlib.py (apply recursion with symbolic variables).  Runtime about 1-2 minutes."""
import itertools, re
from evlib import *

class BEv(Ev):
    """records, for each in-progress apply call, which of its 6 sub-calls is running"""
    def __init__(s, B): super().__init__(B); s.path = []
    def apply(s, u, b):
        h, args = NODES[u]
        if h != 'X' or len(args) < 4: return mk(h, args + (b,))
        r = s.memo.get((u, b))
        if r is not None: return r
        s.steps += 1
        if s.steps > s.budget: raise Budget('budget')
        c1, c2, c3, c4 = args
        s.path.append(0); L = len(s.path) - 1
        s.path[L] = 1; r1 = s.apply(c1, c4)
        s.path[L] = 2; r2 = s.apply(r1, b)
        s.path[L] = 3; r3 = s.apply(c3, r2)
        s.path[L] = 4; r4 = s.apply(c2, c4)
        s.path[L] = 5; r5 = s.apply(r4, b)
        s.path[L] = 6; r = s.apply(r3, r5)
        s.path.pop(); s.memo[(u, b)] = r
        return r

Usrc = 'XX(XXX)(X(XXX)X)(XXX(X(XXX)X)(X(XXX)X))'
U = nf_of(parse(Usrc), Ev(10**6))
print('U is normal, tree leaves', leaves(U), 'DAG nodes', len(subterms(U)))

print('\n(1) U applied to 3 arguments, each X or a fresh variable; budget 1e5 apply-misses')
for combo in itertools.product('Xv', repeat=3):
    args = [X if t == 'X' else var('v%d' % i) for i, t in enumerate(combo)]
    e = Ev(100000)
    try: e.app(U, *args); print('  ', combo, 'NORMALISES')
    except Budget: print('  ', combo, 'over budget, max depth', e.maxdepth)
for k in (1, 2):
    e = Ev(100000)
    try: e.app(U, *[var('v%d' % i) for i in range(k)]); print('   U applied to %d variable(s): normal form found' % k)
    except Budget: print('   U applied to %d variable(s): over budget' % k)

print('\n(2) branch path of the in-progress call chain of U a b c (budget 1.5e5)')
s = BEv(150000)
try: s.app(U, var('a'), var('b'), var('c'))
except Budget: pass
p = ''.join(map(str, s.path))
mark = '1235623561535335356'
segs = p.split(mark)[1:-1]
L = [len(x) for x in segs]
print('   depth', len(p), 'complete segments', len(L))
print('   segment lengths', L[:8], '...', L[-3:])
print('   all consecutive differences:', sorted(set(L[i + 1] - L[i] for i in range(len(L) - 1))))
unit = '2562562356125655615561'
pre, suf = segs[0][:72], segs[0][72:]
good = all(x == pre + unit * k + suf for k, x in enumerate(segs))
print('   segment k == A + (22-digit unit)^k + B for every complete segment:', good)

print('\n(3) the smallest undecided term T, each leaf in turn replaced by a variable (budget 3e5)')
T = 'XXX(XXX)XXXXXXXX'
for i in [j for j, ch in enumerate(T) if ch == 'X']:
    t = T[:i] + 'a' + T[i + 1:]
    e = Ev(300000)
    try: nf_of(parse(t), e); print('   ', t, 'normalises')
    except Budget: print('   ', t, 'OVER BUDGET')
