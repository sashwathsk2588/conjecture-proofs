#!/usr/bin/env python3
"""Referee re-verification of fresh/PROOF.md with an independent engine (engine.py).
Inputs read as DATA only: ../proof/unit_data.json (F, W, unit digits) and
../fresh/sigma_data.json (Sigma, digit strings).  No author code is imported.

usage: python3 audit.py [extra_cycles]
"""
import json, os, sys, threading, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import engine as E
from engine import ap, leaf, app2, subst, match, nf, replay, spine, FF, AA, NAME

RES = []
def report(name, ok, info=''):
    RES.append(bool(ok))
    print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)

def main():
    extra = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    UD = json.load(open(os.path.join(HERE, '..', 'proof', 'unit_data.json')))
    SD = json.load(open(os.path.join(HERE, '..', 'fresh', 'sigma_data.json')))
    UNIT = UD['unit']
    T0 = time.time()

    # ---------------- skeleton: JSON is  v0 F v28 ;  a frame is  F(v1..v27) v28
    G = E.fromjson_tree(UD['skeleton'])
    h, args = spine(G)
    assert NAME[h] == 'v0' and len(args) == 2 and NAME[args[1]] == 'v28'
    Fsk = args[0]
    hF, aF = spine(Fsk)
    report('F   skeleton F is X with exactly 4 arguments (so F v28 is a frame)',
           NAME[hF] == 'X' and len(aF) == 4)
    REGV = {leaf('v%d' % i): i for i in range(1, 29)}
    fvars = {NAME[x] for x in E.subterms(Fsk) if FF[x] < 0} - {'X', 'a', 'b', 'c'}
    report('F   skeleton variables are exactly v1..v27', fvars == {'v%d' % i for i in range(1, 28)},
           str(sorted(fvars - {'v%d' % i for i in range(1, 28)})))
    FRAMEPAT = app2(Fsk, leaf('v28'))
    def regs_of(t):
        e = match(FRAMEPAT, t, lambda p: p in REGV)
        return None if e is None else {REGV[p]: x for p, x in e.items()}
    def frame_of(regs):
        return subst(FRAMEPAT, {leaf('v%d' % i): regs[i] for i in range(1, 29)})

    Wt = E.fromjson_tree(UD['W'])
    WV = {leaf('HOLE')} | {leaf('E_v%d' % i) for i in range(2, 17)}
    wvars = {NAME[x] for x in E.subterms(Wt) if FF[x] < 0} - {'X', 'a', 'b', 'c'}
    report('W   wrapper variables are exactly HOLE, E_v2..E_v16', wvars == {NAME[x] for x in WV})
    def peel(x):
        e = match(Wt, x, lambda p: p in WV)
        return None if e is None else {NAME[p]: y for p, y in e.items()}

    # ---------------- Lemma U with the DAG engine (schematic) -- cross-check of the plain-tree run
    y = {i: leaf('y%d' % i) for i in range(1, 17)}
    w = {i: leaf('w%d' % i) for i in range(1, 29)}
    def Wof(hole, ys, e49):
        env = {leaf('HOLE'): hole}
        for i in [2, 3] + list(range(10, 17)): env[leaf('E_v%d' % i)] = ys[i]
        for i in range(4, 10): env[leaf('E_v%d' % i)] = e49[i]
        return subst(Wt, env)
    regs0 = dict(w); regs0[1] = Wof(y[1], y, w)
    t, ksteps = replay(frame_of(regs0), UNIT)
    R1 = regs_of(t)
    pred = {i: w[i] for i in range(4, 10)}
    pred.update({1: y[1], 2: y[2], 3: y[3]}); pred.update({i: y[i] for i in range(10, 17)})
    for j, src in zip(range(17, 26), [2, 3, 10, 11, 12, 13, 14, 15, 16]): pred[j] = w[src]
    pred[26] = w[24]; pred[27] = w[27]
    okU = R1 is not None and all(R1[i] == pred[i] for i in range(1, 28))
    report('U   (DAG engine) unit maps F(W(y1;..),w2..w27) w28 ->+ C[F(shifted) b\']', okU,
           'graph steps %d; b\' has %d leaves; w28 in b\': %s' % (ksteps, E.leaves_count(R1[28]) if R1 else -1,
                                                                 R1 is not None and w[28] in E.subterms(R1[28])))

    # ---------------- Sigma
    ids = []
    for hd, ch in SD['sigma_nodes']:
        ids.append(ap(leaf(hd), *[ids[c] for c in ch]))
    Sig = ids[SD['sigma_root']]
    heads = {hd for hd, ch in SD['sigma_nodes']}
    ZV = {leaf(hd) for hd, ch in SD['sigma_nodes'] if hd.startswith('z')}
    report('S   Sigma leaves are X,a,b,c and z-variables; z-variables only as leaves',
           heads <= {'X', 'a', 'b', 'c'} | {NAME[z] for z in ZV} and
           all(not ch for hd, ch in SD['sigma_nodes'] if hd.startswith('z')),
           '%d z-vars; DAG %d nodes; tree leaves %.3e' % (len(ZV), len(E.subterms(Sig)), E.leaves_count(Sig)))
    isz = lambda p: p in ZV
    RS = regs_of(Sig)
    report('S0  Sigma = F(c1..c26, v27, v28) with c1..c26 closed', RS is not None and
           all(not (E.subterms(RS[i]) & ZV) for i in range(1, 27)))
    C = {i: RS[i] for i in range(1, 27)}
    V27 = E.subterms(RS[27]) & ZV
    rest = ZV - V27
    report('S1  exactly one z-variable outside Sigma.v27', len(rest) == 1,
           'r=%s, |V27|=%d' % ([NAME[x] for x in rest], len(V27)))
    r = next(iter(rest))
    v28vars = E.subterms(RS[28]) & ZV
    print('     Sigma.v28 variables: %s' % sorted(NAME[x] for x in v28vars))

    # ---------------- Lemma T
    Fr, kT = replay(Sig, SD['trans'])
    RF = regs_of(Fr)
    okT1 = RF is not None and all(RF[i] == C[i] for i in range(4, 10))
    pw = peel(RF[1]) if RF else None
    okT2 = pw is not None and all(pw['E_v%d' % i] == C[i] for i in range(4, 10))
    NP = pw['HOLE']
    thp = match(RS[27], RF[27], isz)
    okT3 = thp is not None and set(thp) == V27
    okT4 = thp is not None and (E.subterms(NP) & ZV) <= V27 and subst(NP, thp) == RF[1]
    report('T1  Sigma ->+ C[Fr] (%d digits, %d graph steps); Fr skeleton frame, Fr.v4..v9 = c4..c9'
           % (len(SD['trans']), kT), okT1)
    report('T2  Fr.v1 = W(NP; ...) with e4..e9 = c4..c9', okT2)
    report('T3  Fr.v27 = Sigma.v27 theta\' (theta\' on V27)', okT3)
    report('T4  vars(NP) within V27 and NP theta\' = Fr.v1', okT4,
           'vars(NP)=%d; theta\' ranges use r: %s' % (len(E.subterms(NP) & ZV),
                                                     any(r in E.subterms(x) for x in thp.values())))
    # which registers of Fr are other than what? informational
    print('     Fr registers equal to Sigma constants: %s' % [i for i in range(1, 27) if RF[i] == C[i]])

    # ---------------- Lemma B
    a_, b_, c_ = leaf('a'), leaf('b'), leaf('c')
    X = E.XL
    P = ap(X, X, X); N = ap(X, P, X); V = ap(X, X, X, N, N); U = ap(X, X, P, N, V)
    Uabc = ap(U, a_, b_, c_)
    report('B0  U X X X is the 26-leaf term of the claim',
           E.leaves_count(subst(Uabc, {a_: X, b_: X, c_: X})) == 26 and E.leaves_count(U) == 23)
    m, k0 = nf(ap(U, a_, b_))
    f0 = ap(m, c_)
    E.frame_parts(f0)
    E6, kB = replay(f0, SD['base'])
    th6 = match(Sig, E6, isz)
    report('B   U a b c ->* nf(U a b) c (%d steps) ->+ C[E6] (%d digits, %d graph steps), E6 = Sigma theta6'
           % (k0, len(SD['base']), kB), th6 is not None and set(th6) == ZV)
    nest6 = subst(NP, th6)
    def depth(x):
        d = 0
        while True:
            q = peel(x)
            if q is None: return d, x
            if not all(q['E_v%d' % i] == C[i] for i in range(4, 10)): return None, x
            d += 1; x = q['HOLE']
    d6, bot6 = depth(nest6)
    report('B\'  NP theta6 = nest6 has W-depth 6 with e4..e9 = c4..c9 at all levels', d6 == 6, 'depth %s' % d6)

    # ---------------- R*, Lemma C
    ps = []; x = nest6
    for _ in range(3):
        q = peel(x); ps.append(q); x = q['HOLE']
    nest3 = x; p6, p5, p4 = ps
    bank = lambda pp: [pp['E_v%d' % i] for i in [2, 3] + list(range(10, 17))]
    Rs = {1: nest3}
    for i in range(4, 10): Rs[i] = C[i]
    for i, val in zip([2, 3] + list(range(10, 17)), bank(p4)): Rs[i] = val
    for i, val in zip(range(17, 26), bank(p5)): Rs[i] = val
    Rs[26] = p6['E_v15']
    qv = leaf('q')
    regs = dict(Rs); regs[27] = RS[27]; regs[28] = qv
    Ef, kC = replay(frame_of(regs), SD['lc_tail'])
    report('C   F(R*, Sigma.v27) q ->+ C[Sigma[r:=q]] (%d digits, %d graph steps)' % (len(SD['lc_tail']), kC),
           Ef == subst(Sig, {r: qv}))
    report('C\'  lc_tail is exactly 3 units', SD['lc_tail'] == UNIT * 3)

    # ---------------- U* base-case bank-shift claim, checked concretely by running units
    # Start from Fr theta6 (the actual frame after T on E6) and run (depth-3) units, compare with R*.
    def run_units(fr):
        RR = regs_of(fr); d, _ = depth(RR[1]); n = d - 3
        t = fr
        for _ in range(n):
            t, _k = replay(t, UNIT)
        return t, n
    # ---------------- family, author's segments and own-built segments
    seg_ok = all(SD['segments'][str(k)] == SD['trans'] + UNIT * (k - 2) + SD['lc_tail'] for k in range(6, 11))
    report('K*  author segments[k] == trans + unit*(k-2) + lc_tail for k=6..10', seg_ok)
    th, Ek = th6, E6
    for k in range(6, 11 + extra):
        t0 = time.time()
        segm = SD['segments'].get(str(k)) or (SD['trans'] + UNIT * (k - 2) + SD['lc_tail'])
        src = 'author' if str(k) in SD['segments'] else 'own'
        # stage by stage
        Frk, k1 = replay(Ek, SD['trans'])
        okFr = Frk == subst(Fr, th)
        Uk, n = run_units(Frk)
        RU = regs_of(Uk)
        okUs = RU is not None and all(RU[i] == Rs[i] for i in range(1, 27)) and RU[27] == subst(RF[27], th)
        En, k3 = replay(Uk, SD['lc_tail'])
        okS = En == replay(Ek, segm)[0] if src == 'author' else True
        thn = match(Sig, En, isz)
        okm = thn is not None
        okrec = okm and all(thn[z] == subst(thp[z], th) for z in V27)
        okr = okm and thn[r] == RU[28]
        dn, bot = depth(subst(NP, thn)) if okm else (None, None)
        report('K%d  E_%d ->+ C[E_%d] [%s %d digits]: T gives Fr theta_%d; %d units give F(R*,..); C gives Sigma theta_%d;'
               ' theta_%d = theta\' theta_%d on V27; theta(r) = Z\'; depth %s over nest6'
               % (k - 6, k, k + 1, src, len(segm), k, n, k + 1, k + 1, k, dn),
               okFr and okUs and okS and okm and okrec and okr and dn == k + 1 and bot == bot6,
               '%.1fs, DAG %d nodes' % (time.time() - t0, len(E.subterms(En))))
        th, Ek = thn, En
    print('total graph steps %d; time %.1fs' % (E.STEPS[0], time.time() - T0))
    print('ALL PASS' if all(RES) else 'SOME CHECK FAILED')

if __name__ == '__main__':
    threading.stack_size(1 << 29)
    th = threading.Thread(target=main); th.start(); th.join()
