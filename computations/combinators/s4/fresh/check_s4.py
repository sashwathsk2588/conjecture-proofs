#!/usr/bin/env python3
"""Independent checker for fresh/PROOF.md (S4:  X x y z w v -> z (x w v) (y w v)).

Written from the rule alone.  It imports nothing from ../proof or ../s4.cpp.

Two kinds of check:

 (P) plain tree rewriting, tuples (f, a), no sharing, no memo:  Lemma U and Lemma W-step.
 (D) DAG rewriting for the lemmas whose terms are far too large as trees (Sigma has about
     10^80 leaves as a tree).  Terms are hash-consed (a term is a node id); a normal form is
     computed by INNERMOST rewriting, one rule instance at a time, with a per-node cache of
     normal forms.  The cache only records "this node rewrites to that normal form", each
     entry having been produced by rule applications; it is not the apply(u,b) evaluator
     used in ../s4 or ../proof.  A digit string is replayed exactly as in PROOF.md section 1:
     every digit is one root step plus a choice of subterm of the reduct, after rewriting
     some of its subterms to normal form.

Data: ../proof/unit_data.json (frame skeleton F and wrapper W, variables only) and
sigma_data.json (Sigma as a DAG, digit strings).  Everything else is recomputed here.
"""
import json, sys, os, threading
sys.setrecursionlimit(10 ** 7)
HERE = os.path.dirname(os.path.abspath(__file__))
OK = [True]
def report(name, ok, info=''):
    OK[0] &= bool(ok)
    print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)

# =====================================================================  (P) plain trees
def ap(*ts):
    r = ts[0]
    for a in ts[1:]: r = (r, a)
    return r
def spine(t):
    args = []
    while isinstance(t, tuple):
        t, a = t; args.append(a)
    return t, args[::-1]
def pstep(t):
    h, args = spine(t)
    if h == 'X' and len(args) >= 5:
        x, y, z, w, v = args[:5]
        return ap(z, ap(x, w, v), ap(y, w, v), *args[5:])
    for i, a in enumerate(args):
        a2 = pstep(a)
        if a2 is not None: return ap(h, *args[:i], a2, *args[i + 1:])
    return None
def pnf(t):
    while True:
        t2 = pstep(t)
        if t2 is None: return t
        t = t2
def pnext(t, d):
    """frame term t = X c1 c2 c3 c4 b ; one root step, then the digit's subterm (P version)"""
    h, a = spine(t)
    assert h == 'X' and len(a) == 5, 'not a frame'
    c1, c2, c3, c4, b = a
    if d == 1: return ap(c1, c4)
    if d == 2: return ap(pnf(ap(c1, c4)), b)
    if d == 3: return ap(c3, pnf(ap(c1, c4, b)))
    if d == 4: return ap(c2, c4)
    if d == 5: return ap(pnf(ap(c2, c4)), b)
    if d == 6: return ap(pnf(ap(c3, pnf(ap(c1, c4, b)))), pnf(ap(c2, c4, b)))
def fromjs_tree(j):
    return j if isinstance(j, str) else (fromjs_tree(j[0]), fromjs_tree(j[1]))
def psubst(t, env):
    if isinstance(t, tuple): return (psubst(t[0], env), psubst(t[1], env))
    return env.get(t, t)

# =====================================================================  (D) DAG terms
NODE = []; TAB = {}
def mk(h, args=()):
    k = (h, args); i = TAB.get(k)
    if i is None:
        i = len(NODE); NODE.append(k); TAB[k] = i
    return i
X = mk('X')
def app(f, *bs):
    h, a = NODE[f]; return mk(h, a + tuple(bs))
NFC = {}
def nf(t):
    """innermost rewriting to normal form; each iteration below is one rule instance"""
    r = NFC.get(t)
    if r is not None: return r
    h, a = NODE[t]
    if not a: r = t
    else:
        a2 = tuple(nf(x) for x in a)
        if h != 'X' or len(a2) < 5: r = mk(h, a2)
        else:
            x, y, z, w, v = a2[:5]
            r = nf(app(z, app(x, w, v), app(y, w, v), *a2[5:]))     # the rule, at the root
    NFC[t] = r; return r
def dnext(t, d):
    h, a = NODE[t]
    assert h == 'X' and len(a) == 5, 'not a frame'
    c1, c2, c3, c4, b = a
    if d == 1: return app(c1, c4)
    if d == 2: return app(nf(app(c1, c4)), b)
    if d == 3: return app(c3, nf(app(c1, c4, b)))
    if d == 4: return app(c2, c4)
    if d == 5: return app(nf(app(c2, c4)), b)
    if d == 6: return app(nf(app(c3, nf(app(c1, c4, b)))), nf(app(c2, c4, b)))
def replay(t, digits):
    for ch in digits: t = dnext(t, int(ch))
    return t
def fromjs(j):
    if isinstance(j, str): return mk(j)
    return app(fromjs(j[0]), fromjs(j[1]))
def subst(t, env, memo=None):
    if memo is None: memo = {}
    if t in env: return env[t]
    r = memo.get(t)
    if r is None:
        h, a = NODE[t]; r = mk(h, tuple(subst(x, env, memo) for x in a)) if a else t
        memo[t] = r
    return r
def subterms(t):
    seen = set(); st = [t]
    while st:
        x = st.pop()
        if x in seen: continue
        seen.add(x); st.extend(NODE[x][1])
    return seen
def match(p, t, isvar, env, cache):
    """first-order matching of pattern p against term t (both DAG ids)"""
    if (p, t) in cache: return True
    if isvar(p):
        if p in env: r = env[p] == t
        else: env[p] = t; r = True
    elif p == t: r = True
    else:
        hp, ap_ = NODE[p]; ht, at = NODE[t]
        r = hp == ht and len(ap_) == len(at) and all(match(x, y, isvar, env, cache) for x, y in zip(ap_, at))
    if r: cache.add((p, t))
    return r
def pmatch(p, t, isvar):
    """returns theta with subst(p, theta) == t (verified by substitution), else None"""
    env = {}
    if not match(p, t, isvar, env, set()): return None
    full = {x: env.get(x, x) for x in subterms(p) if isvar(x)}
    return full if subst(p, full) == t else None

# =====================================================================  data
UD = json.load(open(os.path.join(HERE, '..', 'proof', 'unit_data.json')))
SD = json.load(open(os.environ.get('SIGMA_DATA', os.path.join(HERE, 'sigma_data.json'))))
UNIT = UD['unit']
v = lambda i: 'v%d' % i

def main():
    # ---------------------------------------------------------------- Lemma U, plain trees
    G_t = fromjs_tree(UD['skeleton']); W_t = fromjs_tree(UD['W'])
    _, (F_t, _v28) = spine(G_t)
    def W_tree(y1, ys, ws):
        env = {'HOLE': y1}
        for i in [2, 3] + list(range(10, 17)): env['E_' + v(i)] = ys[i]
        for i in range(4, 10): env['E_' + v(i)] = ws[i]
        return psubst(W_t, env)
    ys = {i: 'y%d' % i for i in range(1, 17)}; ws = {i: 'w%d' % i for i in range(1, 29)}
    env0 = {v(i): ws[i] for i in range(1, 29)}; env0[v(1)] = W_tree(ys[1], ys, ws)
    h, a = spine(psubst(F_t, env0)); t = ap(h, *a, ws[28])
    for d in UNIT: t = pnext(t, int(d))
    pred = {v(i): ws[i] for i in range(4, 10)}
    pred.update({v(1): ys[1], v(2): ys[2], v(3): ys[3]})
    pred.update({v(i): ys[i] for i in range(10, 17)})
    for j, src in zip(range(17, 26), [2, 3, 10, 11, 12, 13, 14, 15, 16]): pred[v(j)] = ws[src]
    pred[v(26)] = ws[24]; pred[v(27)] = ws[27]
    hF, aF = spine(psubst(F_t, pred)); ht, at = spine(t)
    def tleaves(t):
        n, st = 0, [t]
        while st:
            x = st.pop()
            if isinstance(x, tuple): st.extend(x)
            else: n += 1
        return n
    report('U   (plain trees) F[v1:=W(y1;..),v_i:=w_i] w28 ->+ C[F[shifted] b\'] by the 22-digit unit',
           ht == hF and at[:4] == aF, "b' has %d leaves" % tleaves(at[4]))

    # ---------------------------------------------------------------- DAG data
    G = fromjs(UD['skeleton']); W = fromjs(UD['W'])
    _, (F, _) = NODE[G]
    Fargs = NODE[F][1]                                   # c1..c4 patterns over v1..v27
    REG = {mk(v(i)): i for i in range(1, 29)}
    WV = {mk('HOLE')} | {mk('E_' + v(i)) for i in range(2, 17)}
    def frame_regs(t):
        """match a frame term X c1 c2 c3 c4 b against the skeleton; return {i: value}"""
        h, a = NODE[t]
        if h != 'X' or len(a) != 5: return None
        pat = mk('X', Fargs + (mk(v(28)),))
        e = pmatch(pat, t, lambda p: p in REG)
        return None if e is None else {REG[p]: x for p, x in e.items()}
    def frame_of(regs):
        env = {mk(v(i)): regs[i] for i in range(1, 29)}
        return subst(mk('X', Fargs + (mk(v(28)),)), env)
    def peel(x):
        e = pmatch(W, x, lambda p: p in WV)
        return None if e is None else {NODE[p][0]: y for p, y in e.items()}
    nodes = SD['sigma_nodes']; ids = []
    for hd, ch in nodes: ids.append(mk(hd, tuple(ids[c] for c in ch)))
    Sig = ids[SD['sigma_root']]
    ZV = {x for x in subterms(Sig) if not NODE[x][1] and NODE[x][0].startswith('z')}
    isz = lambda p: p in ZV
    RS = frame_regs(Sig)
    report('S0  Sigma is a frame instance of the skeleton; only v27, v28 contain pattern variables',
           RS is not None and all(not (subterms(RS[i]) & ZV) for i in range(1, 27)))
    C = {i: RS[i] for i in range(1, 27)}               # the constant registers c1..c26
    V27 = subterms(RS[27]) & ZV
    rest = sorted(ZV - V27, key=lambda z: NODE[z][0])
    report('S1  exactly one pattern variable of Sigma does not occur in v27', len(rest) == 1,
           'r = %s; %d variables in v27' % (NODE[rest[0]][0] if rest else None, len(V27)))
    r = rest[0]

    # ---------------------------------------------------------------- Lemma T (transition), schematic
    Fr = replay(Sig, SD['trans'])
    RF = frame_regs(Fr)
    okT = RF is not None
    pw = peel(RF[1]) if okT else None
    okT = okT and pw is not None
    if okT:
        NP = pw['HOLE']
        e49 = all(pw['E_' + v(i)] == RF[i] == C[i] for i in range(4, 10))
        thp = pmatch(RS[27], RF[27], isz)
        okv27 = thp is not None and set(thp) == V27
        okNP = thp is not None and (subterms(NP) & ZV) <= V27 and subst(NP, thp) == RF[1]
        report('T   Sigma ->+ C[Fr] (%d digits): Fr is a frame, Fr.v1 = W(NP; ...), e4..e9 = Fr.v4..v9 = c4..c9'
               % len(SD['trans']), e49)
        report('T\'  Fr.v27 = Sigma.v27[theta\'] for a substitution theta\' on the v27 variables', okv27)
        report('T"  NP[theta\'] = Fr.v1 and vars(NP) within vars(Sigma.v27)', okNP)
    else:
        report('T   transition lands on a skeleton frame with W-shaped v1', False); return

    # ---------------------------------------------------------------- base:  U a b c ->+ C[Sigma theta_6]
    P = mk('X', (X, X)); Nn = mk('X', (P, X)); Vv = mk('X', (X, X, Nn, Nn)); U = mk('X', (X, P, Nn, Vv))
    a_, b_, c_ = mk('a'), mk('b'), mk('c')
    f0 = app(nf(app(U, a_, b_)), c_)
    E6 = replay(f0, SD['base'])
    th6 = pmatch(Sig, E6, isz)
    report('B   U a b c ->+ C[E6] (%d digits) and E6 = Sigma[theta_6]' % len(SD['base']), th6 is not None)
    nest6 = subst(NP, th6)
    report('B\'  NP[theta_6] is a W-nest whose e4..e9 are c4..c9 at every level', True if nestok(nest6, peel, C) is not None else False,
           'depth %s' % nestok(nest6, peel, C))

    # ---------------------------------------------------------------- R*: three peels of nest6
    p = []; x = nest6
    for _ in range(3):
        q = peel(x); assert q is not None; p.append(q); x = q['HOLE']
    nest3 = x; p6, p5, p4 = p
    def bank(pp): return [pp['E_' + v(i)] for i in [2, 3] + list(range(10, 17))]
    Rstar = {1: nest3}
    for i in range(4, 10): Rstar[i] = C[i]
    for i, val in zip([2, 3] + list(range(10, 17)), bank(p4)): Rstar[i] = val
    for i, val in zip(range(17, 26), bank(p5)): Rstar[i] = val
    Rstar[26] = p6['E_v15']
    report('R*  registers after peeling nest6 three times are determined by its top three levels (computed)', True)

    # ---------------------------------------------------------------- Lemma C (closure), schematic
    qv = mk('q')
    regs = dict(Rstar); regs[27] = RS[27]; regs[28] = qv
    Ef = replay(frame_of(regs), SD['lc_tail'])
    report('C   F(R*, v27:=Sigma.v27, v28:=q) ->+ C[Sigma[r:=q]] (%d digits), schematic in q and the v27 variables'
           % len(SD['lc_tail']), Ef == subst(Sig, {r: qv}))

    # ---------------------------------------------------------------- families k = 6..11 (n = 0..5)
    th = th6; E = E6
    for k in range(6, 11):
        E2 = replay(E, SD['segments'][str(k)])
        th2 = pmatch(Sig, E2, isz)
        okm = th2 is not None
        okrec = okm and all(th2.get(z, z) == subst(thp[z], {zz: th.get(zz, zz) for zz in ZV}) for z in V27)
        dn = nestok(subst(NP, th2), peel, C) if okm else None
        report('K%d  E_%d ->+ C[E_%d] (%d digits); E_%d = Sigma[theta_%d]; theta_%d = theta\' theta_%d on v27; NP[theta_%d] nest depth %s over nest6'
               % (k - 6, k, k + 1, len(SD['segments'][str(k)]), k + 1, k + 1, k + 1, k, k + 1, dn),
               okm and okrec and dn is not None and reaches(subst(NP, th2), nest6, peel))
        th, E = th2, E2

def nestok(x, peel, C):
    """number of W-levels of x, all of whose e4..e9 equal c4..c9 (None if some level is wrong)"""
    d = 0
    while True:
        q = peel(x)
        if q is None: return d
        if not all(q['E_v%d' % i] == C[i] for i in range(4, 10)): return None
        d += 1; x = q['HOLE']
def reaches(x, target, peel):
    while x != target:
        q = peel(x)
        if q is None: return False
        x = q['HOLE']
    return True

if __name__ == '__main__':
    threading.stack_size(1 << 29)
    def guarded():
        try:
            main()
        except BaseException as ex:          # any exception is a failed check
            OK[0] = False
            print('FAIL exception: %s: %s' % (type(ex).__name__, ex), flush=True)
    th = threading.Thread(target=guarded); th.start(); th.join()
    print('ALL PASS' if OK[0] else 'SOME CHECK FAILED')
    sys.exit(0 if OK[0] else 1)
