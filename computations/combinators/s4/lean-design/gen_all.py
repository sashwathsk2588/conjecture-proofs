#!/usr/bin/env python3
"""Generate ALL Lean data for the S4 formalisation (design: DESIGN.md in this directory).

Outputs (into ConjectureProofs/Combinators/S4/Data/ by default):
  Store.lean   one shared store G, the named node ids, and `G_wf : G.wf = true`
  CertU.lean   Lemma U  : reduction claims + instance equalities
  CertT.lean   Lemma T  : reduction claims + instance equalities (+ closedness)
  CertC.lean   Lemma C  : reduction claims + instance equalities
  CertB.lean   Lemma B  : reduction claims + instance equalities

Every reduction run is cross-checked against the referee engine (../audit/engine.py), and every
certificate is re-checked by a Python mirror of the Lean checkers before it is written.
Inputs are read as data: ../proof/unit_data.json and ../fresh/sigma_data.json.

usage: python3 gen_all.py [--out DIR] [--only U,T,C,B]
"""
import argparse, json, os, sys, threading, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from gen_cert import (Store, Claims, varnum, load, setup, frame_of, W_of, load_sigma, match,
                      check_claims, trie, node_text, claim_text, to_engine, S4)

REPO = os.path.normpath(os.path.join(S4, '..', '..', '..'))
DEFAULT_OUT = os.path.join(REPO, 'ConjectureProofs', 'Combinators', 'S4', 'Data')
ABC = [1, 2, 3]
BANK = [2, 3] + list(range(10, 17))          # bank 1 registers; bank 2 is 17..25

# ------------------------------------------------------------------ instance equalities
class IEq:
    """claims (p, t, rule) with rule ('var',) | ('x',) | ('app', c1, c2)"""
    def __init__(self, S, theta):
        self.S = S
        self.theta = dict(theta)
        self.cl = []
        self.memo = {}

    def prove(self, p, t):
        S = self.S
        st = [(p, t)]
        while st:
            pp, tt = st[-1]
            if (pp, tt) in self.memo:
                st.pop(); continue
            n = S.nodes[pp]
            if n[0] == 'var':
                assert self.theta.get(n[1]) == tt, ('var', n[1])
                self.memo[(pp, tt)] = len(self.cl); self.cl.append((pp, tt, ('var',))); st.pop(); continue
            if n[0] == 'x':
                assert S.nodes[tt][0] == 'x'
                self.memo[(pp, tt)] = len(self.cl); self.cl.append((pp, tt, ('x',))); st.pop(); continue
            m = S.nodes[tt]
            assert m[0] == 'app', 'shape'
            subs = [(n[1], m[1]), (n[2], m[2])]
            pend = [q for q in subs if q not in self.memo]
            if pend:
                st.extend(pend); continue
            self.memo[(pp, tt)] = len(self.cl)
            self.cl.append((pp, tt, ('app', self.memo[subs[0]], self.memo[subs[1]])))
            st.pop()
        return self.memo[(p, t)]

def ident(vs, S):
    return {k: S.var(k) for k in vs}

# ------------------------------------------------------------------ build everything
def build():
    UD, SD = load()
    S = Store()
    Fsk, FRAME, Wt = setup(S, UD)
    REG = lambda k: 101 <= k <= 128
    ZV = lambda k: 401 <= k <= 424
    WV = lambda k: 600 <= k <= 616
    regs_of = lambda t: {k - 100: v for k, v in match(S, FRAME, t, REG).items()}
    ids = {'FRAME': FRAME, 'WP': Wt}
    certs = {}
    info = {}

    # ---- Sigma
    Sig = load_sigma(S, SD)
    RS = regs_of(Sig)
    ids['SIG'] = Sig
    ids['SIG27'] = RS[27]; ids['SIG28'] = RS[28]
    C = {i: RS[i] for i in range(1, 27)}
    v27vars = {S.nodes[i][1] for i in S.reachable([RS[27]]) if S.nodes[i][0] == 'var'}
    V27 = sorted(v27vars - set(ABC))
    assert V27 == list(range(401, 424)), V27

    # ---- Lemma U (schematic in y1..y16, w1..w28)
    y = {i: S.var(200 + i) for i in range(1, 17)}
    w = {i: S.var(300 + i) for i in range(1, 29)}
    e = {i: (w[i] if 4 <= i <= 9 else y[i]) for i in [2, 3] + list(range(4, 17))}
    Wn = W_of(S, Wt, y[1], e)
    regs0 = dict(w); regs0[1] = Wn
    startU = frame_of(S, FRAME, regs0)
    CU = Claims(S)
    kU, finalU = CU.replay(startU, UD['unit'])
    RU = regs_of(finalU)
    pred = {i: w[i] for i in range(4, 10)}
    pred.update({1: y[1], 2: y[2], 3: y[3]}); pred.update({i: y[i] for i in range(10, 17)})
    for j, src in zip(range(17, 26), BANK): pred[j] = w[src]
    pred[26] = w[24]; pred[27] = w[27]
    assert all(RU[i] == pred[i] for i in range(1, 28)), 'Lemma U shape'
    ids['UB'] = RU[28]
    thS = {100 + i: regs0[i] for i in range(1, 29)}; thS.update(ident(ABC, S))
    thW = {600: y[1]}; thW.update({600 + i: e[i] for i in e}); thW.update(ident(ABC, S))
    thF = {100 + i: RU[i] for i in range(1, 29)}; thF.update(ident(ABC, S))
    certs['U'] = dict(red=(CU, kU, startU, finalU),
                      ieqs=[('start', FRAME, startU, thS), ('wrap', Wt, Wn, thW), ('final', FRAME, finalU, thF)])
    ids['U_START'] = startU; ids['U_W'] = Wn; ids['U_FINAL'] = finalU

    # ---- Lemma T
    CT = Claims(S)
    kT, Fr = CT.replay(Sig, SD['trans'])
    RF = regs_of(Fr)
    assert all(RF[i] == C[i] for i in range(4, 10))
    pw = match(S, Wt, RF[1], WV)
    assert all(pw[600 + i] == C[i] for i in range(4, 10))
    NP = pw[600]
    thp = match(S, RS[27], RF[27], ZV)
    assert sorted(thp) == V27
    ids['FR'] = Fr; ids['NP'] = NP
    for i in range(1, 29): ids['FRT%d' % i] = RF[i]
    for i in range(2, 17): ids['FRW%d' % i] = pw[600 + i]
    for j in V27: ids['THP%d' % (j - 400)] = thp[j]
    thFr = {100 + i: RF[i] for i in range(1, 29)}; thFr.update(ident(ABC, S))
    thW1 = {600 + i: pw[600 + i] for i in range(2, 17)}; thW1[600] = NP; thW1.update(ident(ABC, S))
    thP = dict(thp); thP.update(ident(ABC, S))
    idV27 = ident(V27 + ABC, S)
    thSig = {100 + i: RS[i] for i in range(1, 29)}; thSig.update(ident(ABC, S))
    certs['T'] = dict(red=(CT, kT, Sig, Fr),
                      ieqs=[('fr', FRAME, Fr, thFr), ('w1', Wt, RF[1], thW1), ('v27', RS[27], RF[27], thP),
                            ('np', NP, RF[1], thP), ('npvars', NP, NP, idV27)])

    # ---- Lemma B (schematic in a, b, c; used with a = b = c = X)
    a, b, c = S.var(1), S.var(2), S.var(3)
    X = S.X
    P = S.ap(X, X, X); N = S.ap(X, P, X); V = S.ap(X, X, X, N, N); U = S.ap(X, X, P, N, V)
    UAB = S.ap(U, a, b); UABC = S.app(UAB, c)
    CB = Claims(S)
    k0 = CB.nf(UAB)
    kc = CB.cong(UABC, k0, CB.refl(c))
    kB, E6 = CB.replay(CB.cl[kc][2], SD['base'])
    kB = CB.trans(kc, kB)
    th6 = match(S, Sig, E6, ZV)
    assert sorted(th6) == list(range(401, 425))
    nest = [S.subst(NP, th6)]
    lv = []
    for _ in range(3):
        q = match(S, Wt, nest[-1], WV)
        assert all(q[600 + i] == C[i] for i in range(4, 10))
        lv.append(q); nest.append(q[600])
    nest6, nest5, nest4, nest3 = nest
    p6, p5, p4 = lv
    ids.update(UABC=UABC, E6=E6, NEST6=nest6, NEST5=nest5, NEST4=nest4, NEST3=nest3)
    for j in range(1, 25): ids['TH6_%d' % j] = th6[400 + j]
    for k, pk in ((4, p4), (5, p5), (6, p6)):
        for i in range(2, 17): ids['PE%d_%d' % (k, i)] = pk[600 + i]
    th6d = dict(th6); th6d.update(ident(ABC, S))
    def lvl(hole, pk):
        d = {600 + i: pk[600 + i] for i in range(2, 17)}; d[600] = hole; d.update(ident(ABC, S)); return d
    certs['B'] = dict(red=(CB, kB, UABC, E6),
                      ieqs=[('e6', Sig, E6, th6d), ('nest6', NP, nest6, th6d), ('lvl6', Wt, nest6, lvl(nest5, p6)),
                            ('lvl5', Wt, nest5, lvl(nest4, p5)), ('lvl4', Wt, nest4, lvl(nest3, p4))])

    # ---- R* and Lemma C (schematic in V27 and q)
    Rs = {1: nest3}
    for i in range(4, 10): Rs[i] = C[i]
    for i, src in zip(BANK, BANK): Rs[i] = p4[600 + src]
    for i, src in zip(range(17, 26), BANK): Rs[i] = p5[600 + src]
    Rs[26] = p6[615]
    for i in range(1, 27): ids['RS%d' % i] = Rs[i]
    qv = S.var(500)
    regsC = dict(Rs); regsC[27] = RS[27]; regsC[28] = qv
    startC = frame_of(S, FRAME, regsC)
    CC = Claims(S)
    kC, endC = CC.replay(startC, SD['lc_tail'])
    assert endC == S.subst(Sig, {424: qv}), 'Lemma C'
    thC = {100 + i: regsC[i] for i in range(1, 29)}; thC.update(ident(ABC, S))
    thE = ident(V27 + ABC, S); thE[424] = qv
    ids.update(C_START=startC, C_END=endC)
    certs['C'] = dict(red=(CC, kC, startC, endC),
                      ieqs=[('start', FRAME, startC, thC), ('end', Sig, endC, thE)])

    # ---- closedness: C_i and R*_i depend only on a, b, c
    for i in range(1, 27): ids['C%d' % i] = C[i]
    closed_roots = sorted({C[i] for i in C} | {Rs[i] for i in Rs})
    certs['T']['closed'] = closed_roots
    return S, ids, certs, info, (UD, SD)

# ------------------------------------------------------------------ python mirror of ICert.ok
def check_ieq(S, theta, cl):
    for k, (p, t, r) in enumerate(cl):
        n = S.nodes[p]
        if r[0] == 'var':
            assert n[0] == 'var' and theta.get(n[1]) == t
        elif r[0] == 'x':
            assert n[0] == 'x' and S.nodes[t][0] == 'x'
        else:
            c1, c2 = r[1], r[2]
            m = S.nodes[t]
            assert c1 < k and c2 < k and n[0] == 'app' and m[0] == 'app'
            assert cl[c1][:2] == (n[1], m[1]) and cl[c2][:2] == (n[2], m[2])

# ------------------------------------------------------------------ emission
def split_trie(name, typ, items, bits=5, toptype=None):
    """Emit a trie as 2^bits sub-trie defs plus a top def (keeps each literal small enough for
    the elaborator). Index i lives in sub-trie i mod 2^bits at key i >> bits."""
    m = 1 << bits
    parts = []
    out = []
    for r in range(m):
        sub = [(k >> bits, v) for k, v in items if k % m == r]
        out.append('def %s_%d : Tr %s :=\n  %s\n' % (name, r, typ, trie(sub)))
    def top(lo, w, depth):
        if depth == bits:
            return '%s_%d' % (name, lo)
        return '(node %s %s)' % (top(lo, 2 * w, depth + 1), top(lo + w, 2 * w, depth + 1))
    out.append('def %s : %s :=\n  %s\n' % (name, toptype or ('Tr ' + typ), top(0, 1, 0)))
    return '\n'.join(out) + '\n'

HEADER = '/-! Generated by `computations/combinators/s4/lean-design/gen_all.py`. Do not edit. -/\n\n'

def main():
    ap_ = argparse.ArgumentParser()
    ap_.add_argument('--out', default=DEFAULT_OUT)
    a = ap_.parse_args()
    t0 = time.time()
    S, ids, certs, info, (UD, SD) = build()

    # claims per lemma (compacted), instance equalities per lemma
    red = {}
    keep_nodes = set(ids.values())
    for L, cd in certs.items():
        Cl, k, s, f = cd['red']
        check_claims(S, Cl.cl)
        need = set(); st = [k]
        while st:
            j = st.pop()
            if j in need: continue
            need.add(j)
            r = Cl.cl[j][3]
            if r[0] in ('cong', 'trans'): st += [r[1], r[2]]
            elif r[0] == 'sub': st.append(r[1])
        order = sorted(need); cmap = {j: i for i, j in enumerate(order)}
        out = []
        for j in order:
            rel, s_, d_, r = Cl.cl[j]
            if r[0] in ('cong', 'trans'): r = (r[0], cmap[r[1]], cmap[r[2]])
            elif r[0] == 'sub': r = ('sub', cmap[r[1]], r[2])
            out.append((rel, s_, d_, r)); keep_nodes.add(s_); keep_nodes.add(d_)
        red[L] = (out, cmap[k], Cl.cl[k][0], s, f, Cl.roots)
        ie = []
        for name, p, t, th in cd['ieqs']:
            I = IEq(S, th); kk = I.prove(p, t); check_ieq(S, I.theta, I.cl)
            ie.append((name, I, kk, p, t)); keep_nodes |= set(th.values())
        if 'closed' in cd:
            I = IEq(S, ident(ABC, S))
            tops = [(r, I.prove(r, r)) for r in cd['closed']]
            check_ieq(S, I.theta, I.cl)
            ie.append(('closed', I, tops, None, None))
        cd['ie'] = ie
    # renumber nodes globally (children before parents is preserved by sorting old ids)
    used = S.reachable(keep_nodes)
    norder = sorted(used); nmap = {i: j for j, i in enumerate(norder)}
    nodes = [S.nodes[i] if S.nodes[i][0] != 'app' else ('app', nmap[S.nodes[i][1]], nmap[S.nodes[i][2]])
             for i in norder]
    os.makedirs(a.out, exist_ok=True)

    with open(os.path.join(a.out, 'Store.lean'), 'w') as f:
        f.write('import ConjectureProofs.Combinators.S4.Store\n\n' + HEADER)
        f.write('namespace SoleCombinator.S4.Data\nopen SoleCombinator.S4 Tr Node\n\n')
        f.write('set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n')
        f.write('/-! The shared store `G`: %d nodes. -/\n\n' % len(nodes))
        f.write(split_trie('G', 'Node', [(i, node_text(n)) for i, n in enumerate(nodes)], toptype='Store'))
        f.write('/-- Kernel-checked: children come before parents. -/\n')
        f.write('theorem G_wf : G.wf = true := by decide +kernel\n\n')
        f.write('/-! Named node ids. -/\n\n')
        for name in sorted(ids, key=lambda s: (''.join(ch for ch in s if not ch.isdigit()), len(s), s)):
            f.write('def id%s : ℕ := %d\n' % (name, nmap[ids[name]]))
        f.write('\n/-! Id tables. -/\n\n')
        tables = [('C', 'C%d', range(1, 27)), ('FRT', 'FRT%d', range(1, 29)), ('FRW', 'FRW%d', range(2, 17)),
                  ('THP', 'THP%d', range(1, 24)), ('TH6', 'TH6_%d', range(1, 25)), ('RS', 'RS%d', range(1, 27))]
        for tn, pat, rng in tables:
            f.write('def id%sTab : ℕ → ℕ\n' % tn)
            for i in rng:
                f.write('  | %d => %d\n' % (i, nmap[ids[pat % i]]))
            f.write('  | _ => 0\n\n')
        f.write('def idPETab : ℕ → ℕ → ℕ\n')
        for k in (4, 5, 6):
            for i in range(2, 17):
                f.write('  | %d, %d => %d\n' % (k, i, nmap[ids['PE%d_%d' % (k, i)]]))
        f.write('  | _, _ => 0\n')
        f.write('\nend SoleCombinator.S4.Data\n')

    stats = {}
    for L, cd in certs.items():
        out, top, rel, s, fin, roots = red[L]
        with open(os.path.join(a.out, 'Cert%s.lean' % L), 'w') as f:
            f.write('import ConjectureProofs.Combinators.S4.Data.Store\nimport ConjectureProofs.Combinators.S4.Claims\n'
                    'import ConjectureProofs.Combinators.S4.InstEq\n\n' + HEADER)
            f.write('namespace SoleCombinator.S4.Data.Cert%s\nopen SoleCombinator.S4 SoleCombinator.S4.Data Tr Node\n\n' % L)
            f.write('set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n')
            txt = [(i, claim_text((r_, nmap[s_], nmap[d_], rr))) for i, (r_, s_, d_, rr) in enumerate(out)]
            f.write('/-- Reduction claims: %d (%d root steps). -/\n' % (len(out), roots))
            f.write(split_trie('claims', 'Claim', txt, 4 if len(txt) > 4000 else 0))
            f.write('def red : Cert := ⟨G, claims⟩\n\n')
            f.write('/-- Kernel-checked. -/\ntheorem red_ok : red.ok = true := by decide +kernel\n\n')
            f.write('/-- Kernel-checked: claim %d is `%s %d %d`. -/\n' % (top, rel, nmap[s], nmap[fin]))
            f.write('theorem red_top : red.asserts %d .%s %d %d = true := by decide +kernel\n\n'
                    % (top, rel, nmap[s], nmap[fin]))
            n_ie = 0
            for name, I, kk, p, t in cd['ie']:
                th = sorted(I.theta.items())
                ctext = []
                for i, (pp, tt, r) in enumerate(I.cl):
                    rt = {'var': 'IRule.var', 'x': 'IRule.x'}.get(r[0]) or '(IRule.app %d %d)' % (r[1], r[2])
                    ctext.append((i, '(IClaim.mk %d %d %s)' % (nmap[pp], nmap[tt], rt)))
                n_ie += len(I.cl)
                f.write('/-- Instance equality `%s`: %d claims. -/\n' % (name, len(I.cl)))
                f.write(split_trie('iec_%s' % name, 'IClaim', ctext, 4 if len(ctext) > 4000 else 0))
                f.write('def ie_%s : ICert :=\n  ⟨[%s], iec_%s⟩\n\n' % (
                    name, ', '.join('(%d, %d)' % (k, nmap[v]) for k, v in th), name))
                f.write('theorem ie_%s_ok : ie_%s.ok G = true := by decide +kernel\n\n' % (name, name))
                if name == 'closed':
                    for r, k2 in kk:
                        f.write('theorem ie_closed_%d : ie_closed.asserts %d %d %d = true := by decide +kernel\n'
                                % (nmap[r], k2, nmap[r], nmap[r]))
                    f.write('\n')
                else:
                    f.write('theorem ie_%s_top : ie_%s.asserts %d %d %d = true := by decide +kernel\n\n'
                            % (name, name, kk, nmap[p], nmap[t]))
            f.write('end SoleCombinator.S4.Data.Cert%s\n' % L)
        stats[L] = dict(red_claims=len(out), root_steps=roots, ieq_claims=n_ie)
    print(json.dumps(dict(store_nodes=len(nodes), seconds=round(time.time() - t0, 2), lemmas=stats)))

if __name__ == '__main__':
    threading.stack_size(1 << 29)
    th = threading.Thread(target=main); th.start(); th.join()
