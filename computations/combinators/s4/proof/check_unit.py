#!/usr/bin/env python3
"""Independent check of the UNIT lemma (PROOF.md section 2b) by plain tree rewriting.

Rule X x y z w v -> z (x w v) (y w v); no memoisation, no sharing, no evaluator.
Terms: 'X' / variable-name leaves, pairs (f, a).  Data (the skeleton frame and the wrapper W,
both containing variables only) is read from unit_data.json; every reduction is recomputed here.

Frame replay.  A frame is a pair (u, b) of normal terms with u = X c1 c2 c3 c4, standing for the
redex u b.  One root step gives  c3 (c1 c4 b) (c2 c4 b).  A digit selects a redex occurring in a
reduct of that term, after normalising (by plain rewriting) only subterms of it:
  1: (c1, c4)          2: (nf(c1 c4), b)        3: (c3, nf(c1 c4 b))
  4: (c2, c4)          5: (nf(c2 c4), b)        6: (nf(c3 nf(c1 c4 b)), nf(c2 c4 b))
Each case is a subterm of a reduct of u b, so a digit string proves  u b ->+ C[u' b'].
"""
import json, sys
sys.setrecursionlimit(1000000)

def ap(*ts):
    r = ts[0]
    for a in ts[1:]:
        r = (r, a)
    return r

def spine(t):
    args = []
    while isinstance(t, tuple):
        t, a = t; args.append(a)
    return t, args[::-1]

def step(t):
    """one leftmost-outermost step, or None if t is normal"""
    h, args = spine(t)
    if h == 'X' and len(args) >= 5:
        x, y, z, w, v = args[:5]
        return ap(z, ap(x, w, v), ap(y, w, v), *args[5:])
    for i, a in enumerate(args):
        a2 = step(a)
        if a2 is not None:
            return ap(h, *args[:i], a2, *args[i + 1:])
    return None

def nf(t, cap=10**6):
    n = 0
    while True:
        t2 = step(t)
        if t2 is None:
            return t
        t = t2; n += 1
        if n > cap:
            raise RuntimeError('normalisation cap')

def frame_next(u, b, d):
    h, cs = spine(u)
    assert h == 'X' and len(cs) == 4, 'not a frame'
    c1, c2, c3, c4 = cs
    if d == 1: return c1, c4
    if d == 2: return nf(ap(c1, c4)), b
    if d == 3: return c3, nf(ap(c1, c4, b))
    if d == 4: return c2, c4
    if d == 5: return nf(ap(c2, c4)), b
    if d == 6: return nf(ap(c3, nf(ap(c1, c4, b)))), nf(ap(c2, c4, b))
    raise ValueError(d)

def fromjs(j):
    return j if isinstance(j, str) else (fromjs(j[0]), fromjs(j[1]))

def subst(t, env):
    if isinstance(t, tuple):
        return (subst(t[0], env), subst(t[1], env))
    return env.get(t, t)

def leaves(t):
    n, st = 0, [t]
    while st:
        x = st.pop()
        if isinstance(x, tuple): st.extend(x)
        else: n += 1
    return n

D = json.load(open(__file__.rsplit('/', 1)[0] + '/unit_data.json'))
G = fromjs(D['skeleton']); Wt = fromjs(D['W']); unit = D['unit']
F, _ = spine(G)[1]            # skeleton = v0 F v28 : the frame is (F, v28)
v = lambda i: 'v%d' % i

def W(y1, ys, ws):
    """wrapper: W(y1; y2,y3,y10..y16; w4..w9)"""
    env = {'HOLE': y1}
    for i in [2, 3] + list(range(10, 17)): env['E_' + v(i)] = ys[i]
    for i in range(4, 10): env['E_' + v(i)] = ws[i]
    return subst(Wt, env)

ok = True
# ---- schematic unit lemma: all parameters are distinct variables ----
ys = {i: 'y%d' % i for i in range(1, 17)}
ws = {i: 'w%d' % i for i in range(1, 29)}
env0 = {v(i): ws[i] for i in range(1, 29)}
env0[v(1)] = W(ys[1], ys, ws)
u, b = subst(F, env0), env0[v(28)]
for d in unit:
    u, b = frame_next(u, b, int(d))
pred = {v(i): ws[i] for i in range(4, 10)}
pred.update({v(1): ys[1], v(2): ys[2], v(3): ys[3]})
pred.update({v(i): ys[i] for i in range(10, 17)})
pred.update({v(17): ws[2], v(18): ws[3], v(19): ws[10], v(20): ws[11], v(21): ws[12],
             v(22): ws[13], v(23): ws[14], v(24): ws[15], v(25): ws[16], v(26): ws[24],
             v(27): ws[27]})
res = (u == subst(F, pred))
ok &= res
print(('PASS' if res else 'FAIL') + '  UNIT: F[v1:=W(y1;..), v_i:=w_i] w28 ->+ C[F[shifted] b\'] '
      '(22-digit unit, plain rewriting); new argument b\' has %d leaves' % leaves(b))
print('ALL PASS' if ok else 'FAILED')
sys.exit(0 if ok else 1)
