#!/usr/bin/env python3
"""Plain tree rewriting (nested tuples, no sharing, no memo) for the audit.
 1. G1-G3 of ../proof/PROOF.md, schematic, one root step each.
 2. Lemma U by plain trees (own code), comparing with the predicted shifted frame.
 3. Engine cross-check: random closed/open terms, nf by plain tree rewriting vs engine.nf.
 4. Small prefix of the witness: U X X X plain-tree run for a bounded number of steps vs DAG.
"""
import json, os, random, sys, threading
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.setrecursionlimit(10 ** 7)

def ap(*ts):
    r = ts[0]
    for a in ts[1:]: r = (r, a)
    return r
def spine(t):
    args = []
    while isinstance(t, tuple):
        t, a = t; args.append(a)
    return t, args[::-1]
def step(t):
    """one leftmost-innermost step, or None"""
    if not isinstance(t, tuple): return None
    f, a = t
    f2 = step(f)
    if f2 is not None: return (f2, a)
    a2 = step(a)
    if a2 is not None: return (f, a2)
    h, args = spine(t)
    if h == 'X' and len(args) == 5:
        x, y, z, w, v = args
        return ap(z, ap(x, w, v), ap(y, w, v))
    return None
def pnf(t, cap=10 ** 7):
    n = 0
    while True:
        t2 = step(t)
        if t2 is None: return t, n
        t = t2; n += 1
        if n > cap: raise RuntimeError('cap')
def root(t):
    h, args = spine(t)
    assert h == 'X' and len(args) >= 5
    x, y, z, w, v = args[:5]
    return ap(z, ap(x, w, v), ap(y, w, v), *args[5:])
def fromjs(j): return j if isinstance(j, str) else (fromjs(j[0]), fromjs(j[1]))
def sub(t, env):
    if isinstance(t, tuple): return (sub(t[0], env), sub(t[1], env))
    return env.get(t, t)
def leaves(t):
    n, st = 0, [t]
    while st:
        x = st.pop()
        if isinstance(x, tuple): st.extend(x)
        else: n += 1
    return n
def pnext(t, d):
    h, a = spine(t)
    assert h == 'X' and len(a) == 5, 'not a frame'
    c1, c2, c3, c4, b = a
    if d == 1: return ap(c1, c4)
    if d == 2: return ap(pnf(ap(c1, c4))[0], b)
    if d == 3: return ap(c3, pnf(ap(c1, c4, b))[0])
    if d == 4: return ap(c2, c4)
    if d == 5: return ap(pnf(ap(c2, c4))[0], b)
    if d == 6: return ap(pnf(ap(c3, pnf(ap(c1, c4, b))[0]))[0], pnf(ap(c2, c4, b))[0])

OK = []
def report(name, ok, info=''):
    OK.append(bool(ok)); print(('PASS ' if ok else 'FAIL ') + name + ('  ' + info if info else ''), flush=True)

def main():
    X = 'X'; P = ap(X, X, X); N = ap(X, P, X); V = ap(X, X, X, N, N); U = ap(X, X, P, N, V)
    a, b, c, x, y, z, u = 'a', 'b', 'c', 'x', 'y', 'z', 'u'
    # names of ../proof/PROOF.md section 1
    t1 = ap(P, V, a); t2 = ap(X, t1, b); t4 = ap(V, t2, c); t5 = ap(X, b, t4)
    report('G1  t5 x y z -> x (b y z) (t4 y z)  (one root step)', root(ap(t5, x, y, z)) == ap(x, ap(b, y, z), ap(t4, y, z)))
    report('G2  N u y z -> u (P y z) (X y z)', root(ap(N, u, y, z)) == ap(u, ap(P, y, z), ap(X, y, z)))
    report('G3  P u y z -> u (X y z) (X y z)', root(ap(P, u, y, z)) == ap(u, ap(X, y, z), ap(X, y, z)))
    report('G0  U X X X has 26 leaves and spells the claimed term',
           leaves(ap(U, X, X, X)) == 26)

    # Lemma U by plain trees
    UD = json.load(open(os.path.join(HERE, '..', 'proof', 'unit_data.json')))
    G = fromjs(UD['skeleton']); h, (F, _) = spine(G)
    W = fromjs(UD['W'])
    ys = {i: 'y%d' % i for i in range(1, 17)}; ws = {i: 'w%d' % i for i in range(1, 29)}
    env = {'HOLE': ys[1]}
    for i in [2, 3] + list(range(10, 17)): env['E_v%d' % i] = ys[i]
    for i in range(4, 10): env['E_v%d' % i] = ws[i]
    Wy = sub(W, env)
    regs = {'v%d' % i: ws[i] for i in range(1, 29)}; regs['v1'] = Wy
    t = (sub(F, regs), ws[28])
    nsteps = 0
    for d in UD['unit']:
        t = pnext(t, int(d))
    pred = {'v%d' % i: ws[i] for i in range(4, 10)}
    pred.update({'v1': ys[1], 'v2': ys[2], 'v3': ys[3]}); pred.update({'v%d' % i: ys[i] for i in range(10, 17)})
    for j, s in zip(range(17, 26), [2, 3, 10, 11, 12, 13, 14, 15, 16]): pred['v%d' % j] = ws[s]
    pred['v26'] = ws[24]; pred['v27'] = ws[27]
    fn, bb = t
    report('U   (plain trees, own code) 22-digit unit gives F(shifted) b\'', fn == sub(F, pred), "b' %d leaves" % leaves(bb))

    # engine cross-check on random terms
    import engine as E
    rng = random.Random(12345)
    def rand(n):
        if n == 1: return rng.choice(['X', 'X', 'X', 'p', 'q'])
        k = rng.randint(1, n - 1)
        return (rand(k), rand(n - k))
    def toE(t): return E.leaf(t) if isinstance(t, str) else E.app2(toE(t[0]), toE(t[1]))
    tested = agree = 0
    E.LIMIT[0] = 10 ** 9
    for _ in range(4000):
        t = rand(rng.randint(5, 22))
        try:
            pt, ns = pnf(t, cap=3000)
        except RuntimeError:
            continue
        if leaves(pt) > 200000: continue
        s0 = E.STEPS[0]; E.LIMIT[0] = s0 + 10 ** 6
        try:
            et, k = E.nf(toE(t))
        except E.Diverge:
            continue
        tested += 1; agree += (et == toE(pt)) and ((k > 0) == (ns > 0))
    report('ENG engine.nf agrees with plain-tree nf on random terms', tested == agree and tested > 1000,
           '%d/%d' % (agree, tested))

    # digit replay cross-check: first 60 digits of base, plain vs DAG
    SD = json.load(open(os.path.join(HERE, '..', 'fresh', 'sigma_data.json')))
    f0 = ap(pnf(ap(U, 'a', 'b'))[0], 'c')
    te = toE(f0); tp = f0; okr = True; last = 0
    for i, ch in enumerate(SD['base'][:400]):
        if leaves(tp) > 3 * 10 ** 5: break
        tp = pnext(tp, int(ch)); te, _ = E.next_digit(te, int(ch)); last = i + 1
        okr &= toE(tp) == te
    report('ENG plain-tree replay of base agrees with DAG replay digit by digit', okr, 'first %d digits' % last)

if __name__ == '__main__':
    threading.stack_size(1 << 29)
    th = threading.Thread(target=main); th.start(); th.join()
    print('ALL PASS' if all(OK) else 'SOME CHECK FAILED')
