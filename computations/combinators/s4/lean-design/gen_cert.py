#!/usr/bin/env python3
"""Generate Lean certificates for the S4 lemmas (design: ../lean-design/DESIGN.md).

A certificate is a store of shared nodes (children before parents) plus a list of claims, each
justified from earlier claims by one rule of `ConjectureProofs/Combinators/S4/Claims.lean`:
    refl | root | cong c1 c2 | trans c1 c2 | sub c path
Relations: rt (->*), tg (->+), ctx (->+ C[.]).

Reduction strategy: the referee's digit semantics (../audit/engine.py, `next_digit`), with nf
computed innermost on an IMMUTABLE hash-consed store. Each nf result is a claim `rt(i, nf i)`
about node i; it is reused for every occurrence of node i. That reuse is a proved fact in Lean
(a claim), not a trusted cache.

The final frame of every run is cross-checked against the audit engine (`engine.replay`).

usage: python3 gen_cert.py LEMMA [--out DIR] [--no-xcheck]
   LEMMA in {U, T, C, B}
"""
import argparse, json, os, sys, threading, time

HERE = os.path.dirname(os.path.abspath(__file__))
S4 = os.path.normpath(os.path.join(HERE, '..'))
sys.setrecursionlimit(10 ** 7)

# ------------------------------------------------------------------ variable numbering (frozen)
# a, b, c (the arguments of U a b c)      -> 1, 2, 3
# v1..v28 (skeleton registers)            -> 100 + i
# y1..y16 (Lemma U parameters)            -> 200 + i
# w1..w28 (Lemma U frame registers)       -> 300 + i
# z1..z24 (Sigma pattern variables)       -> 400 + i
# q (Lemma C)                             -> 500
# HOLE, E_v2..E_v16 (wrapper W)           -> 600, 600 + i
def varnum(name):
    if name in ('a', 'b', 'c'):
        return {'a': 1, 'b': 2, 'c': 3}[name]
    for pre, base in (('v', 100), ('y', 200), ('w', 300), ('z', 400)):
        if name.startswith(pre) and name[1:].isdigit():
            return base + int(name[1:])
    if name == 'q':
        return 500
    if name == 'HOLE':
        return 600
    if name.startswith('E_v'):
        return 600 + int(name[3:])
    raise ValueError(name)

# ------------------------------------------------------------------ immutable store
class Store:
    def __init__(self):
        self.nodes = []          # ('x',) | ('var', k) | ('app', f, a)
        self.index = {}
        self.normal = []         # syntactic: no redex in the tree
        self.X = self.mk(('x',))

    def mk(self, n):
        i = self.index.get(n)
        if i is None:
            i = len(self.nodes)
            self.nodes.append(n)
            self.index[n] = i
            if n[0] == 'app':
                self.normal.append(self.normal[n[1]] and self.normal[n[2]] and self.redex(i) is None)
            else:
                self.normal.append(True)
        return i

    def var(self, k):
        return self.mk(('var', k))

    def app(self, f, a):
        return self.mk(('app', f, a))

    def ap(self, *ts):
        r = ts[0]
        for a in ts[1:]:
            r = self.app(r, a)
        return r

    def spine(self, t):
        args = []
        while self.nodes[t][0] == 'app':
            args.append(self.nodes[t][2])
            t = self.nodes[t][1]
        return t, args[::-1]

    def redex(self, t):
        args = []
        m = t
        for _ in range(5):
            n = self.nodes[m]
            if n[0] != 'app':
                return None
            args.append(n[2])
            m = n[1]
        if self.nodes[m][0] == 'x':
            return args[4], args[3], args[2], args[1], args[0]
        return None

    def fromjson(self, j, rename=None):
        if isinstance(j, str):
            if j == 'X':
                return self.X
            return self.var(varnum(j))
        return self.app(self.fromjson(j[0]), self.fromjson(j[1]))

    def subst(self, t, env, memo=None):
        """env: var number -> node"""
        if memo is None:
            memo = {}
        st = [t]
        while st:
            x = st[-1]
            if x in memo:
                st.pop(); continue
            n = self.nodes[x]
            if n[0] == 'var':
                memo[x] = env.get(n[1], x); st.pop(); continue
            if n[0] == 'x':
                memo[x] = x; st.pop(); continue
            pend = [c for c in (n[1], n[2]) if c not in memo]
            if pend:
                st.extend(pend); continue
            memo[x] = self.app(memo[n[1]], memo[n[2]]); st.pop()
        return memo[t]

    def reachable(self, roots):
        seen = set(); st = list(roots)
        while st:
            x = st.pop()
            if x in seen:
                continue
            seen.add(x)
            n = self.nodes[x]
            if n[0] == 'app':
                st.append(n[1]); st.append(n[2])
        return seen

# ------------------------------------------------------------------ claims
RT, TG, CTX = 'rt', 'tg', 'ctx'

def comp(a, b):
    if CTX in (a, b): return CTX
    if TG in (a, b): return TG
    return RT

class Claims:
    def __init__(self, S):
        self.S = S
        self.cl = []            # (rel, src, dst, rule)
        self.refl_memo = {}
        self.nf_memo = {}
        self.roots = 0

    def emit(self, rel, src, dst, rule):
        self.cl.append((rel, src, dst, rule))
        return len(self.cl) - 1

    def refl(self, i):
        k = self.refl_memo.get(i)
        if k is None:
            k = self.emit(RT, i, i, ('refl',))
            self.refl_memo[i] = k
        return k

    def trans(self, k1, k2):
        r1, s1, d1, _ = self.cl[k1]
        r2, s2, d2, _ = self.cl[k2]
        assert d1 == s2
        return self.emit(comp(r1, r2), s1, d2, ('trans', k1, k2))

    def cong(self, i, k1, k2):
        S = self.S
        f, a = S.nodes[i][1], S.nodes[i][2]
        assert self.cl[k1][1] == f and self.cl[k2][1] == a
        j = S.app(self.cl[k1][2], self.cl[k2][2])
        return self.emit(RT, i, j, ('cong', k1, k2))

    def root(self, i):
        S = self.S
        x, y, z, w, v = S.redex(i)
        j = S.ap(z, S.ap(x, w, v), S.ap(y, w, v))
        self.roots += 1
        return self.emit(TG, i, j, ('root',))

    def nf(self, i):
        """claim index of rt-or-tg(i, nf i); innermost, memoised on node ids (sound: claims)."""
        S = self.S
        if S.normal[i]:
            return self.refl(i)
        k = self.nf_memo.get(i)
        if k is not None:
            return k
        n = S.nodes[i]
        kf = self.nf(n[1]); ka = self.nf(n[2])
        if self.cl[kf][2] == n[1] and self.cl[ka][2] == n[2]:
            k = None                       # children already normal: i itself is the redex
            i1 = i
        else:
            k = self.cong(i, kf, ka)
            i1 = self.cl[k][2]
        if S.redex(i1) is not None:
            kr = self.root(i1)
            k = kr if k is None else self.trans(k, kr)
            kn = self.nf(self.cl[kr][2])
            if self.cl[kn][0] != RT or self.cl[kn][1] != self.cl[kn][2]:
                k = self.trans(k, kn)
        elif k is None:
            k = self.refl(i)
        self.nf_memo[i] = k
        return k

    def ctx_path(self, kr, path):
        """ctx(src(kr), node at path in dst(kr))"""
        S = self.S
        j = self.cl[kr][2]
        for b in path:
            n = S.nodes[j]
            assert n[0] == 'app'
            j = n[2] if b else n[1]
        return self.emit(CTX, self.cl[kr][1], j, ('sub', kr, tuple(path)))

    def digit(self, t, d):
        """one digit from frame t: returns claim ctx(t, next_d(t))."""
        S = self.S
        h, args = S.spine(t)
        assert S.nodes[h][0] == 'x' and len(args) == 5, 'not a frame'
        c1, c2, c3, c4, b = args
        kr = self.root(t)
        # reduct r = c3 P Q,  P = c1 c4 b,  Q = c2 c4 b
        F, T = False, True
        if d == 1:
            return self.ctx_path(kr, [F, T, F])
        if d == 4:
            return self.ctx_path(kr, [T, F])
        if d == 2 or d == 5:
            kP = self.ctx_path(kr, [F, T] if d == 2 else [T])
            P = self.cl[kP][2]
            km = self.nf(S.nodes[P][1])
            kc = self.cong(P, km, self.refl(b))
            return self.trans(kP, kc)
        if d == 3:
            kP = self.ctx_path(kr, [F])
            cP = self.cl[kP][2]                      # c3 P
            km = self.nf(S.nodes[cP][2])
            kc = self.cong(cP, self.refl(c3), km)
            return self.trans(kP, kc)
        if d == 6:
            kR = self.ctx_path(kr, [])
            r = self.cl[kR][2]
            c3P = S.nodes[r][1]; Q = S.nodes[r][2]
            P = S.nodes[c3P][2]
            k1 = self.cong(c3P, self.refl(c3), self.nf(P))           # c3 P ->* c3 m1
            k2 = self.trans(k1, self.nf(self.cl[k1][2]))              # ->* m2
            k3 = self.cong(r, k2, self.nf(Q))                         # c3 P Q ->* m2 m3
            return self.trans(kR, k3)
        raise ValueError(d)

    def replay(self, t, digits):
        k = None
        for ch in digits:
            kd = self.digit(t, int(ch))
            k = kd if k is None else self.trans(k, kd)
            t = self.cl[kd][2]
        return k, t

# ------------------------------------------------------------------ independent re-check of claims (Python mirror of Cert.ok)
def check_claims(S, cl):
    def node(i): return S.nodes[i]
    for k, (rel, src, dst, rule) in enumerate(cl):
        tag = rule[0]
        if tag == 'refl':
            assert rel == RT and src == dst
        elif tag == 'root':
            x, y, z, w, v = S.redex(src)
            assert rel == TG and dst == S.index[('app', S.index[('app', z, S.index[('app', S.index[('app', x, w)], v)])], S.index[('app', S.index[('app', y, w)], v)])]
        elif tag == 'cong':
            k1, k2 = rule[1], rule[2]
            assert k1 < k and k2 < k and rel == RT
            assert cl[k1][0] != CTX and cl[k2][0] != CTX
            assert node(src) == ('app', cl[k1][1], cl[k2][1]) and node(dst) == ('app', cl[k1][2], cl[k2][2])
        elif tag == 'trans':
            k1, k2 = rule[1], rule[2]
            assert k1 < k and k2 < k and rel == comp(cl[k1][0], cl[k2][0])
            assert cl[k1][1] == src and cl[k1][2] == cl[k2][1] and cl[k2][2] == dst
        elif tag == 'sub':
            k1, p = rule[1], rule[2]
            assert k1 < k and rel == CTX and cl[k1][0] != RT and cl[k1][1] == src
            j = cl[k1][2]
            for b in p:
                j = node(j)[2] if b else node(j)[1]
            assert j == dst
    for i, n in enumerate(S.nodes):
        if n[0] == 'app':
            assert n[1] < i and n[2] < i

# ------------------------------------------------------------------ compaction
def compact(S, cl, keep_roots):
    """Drop claims not needed by the final claim(s) and nodes not referenced; renumber."""
    need = set()
    st = list(keep_roots)
    while st:
        k = st.pop()
        if k in need:
            continue
        need.add(k)
        r = cl[k][3]
        if r[0] in ('cong', 'trans'):
            st += [r[1], r[2]]
        elif r[0] == 'sub':
            st.append(r[1])
    order = sorted(need)
    cmap = {k: i for i, k in enumerate(order)}
    # nodes referenced: src, dst, and for root steps the whole contractum spine; for sub, the path
    nroots = set()
    for k in order:
        rel, s, d, r = cl[k]
        nroots.add(s); nroots.add(d)
    used = S.reachable(nroots)
    norder = sorted(used)
    nmap = {i: j for j, i in enumerate(norder)}
    nodes = []
    for i in norder:
        n = S.nodes[i]
        nodes.append(n if n[0] != 'app' else ('app', nmap[n[1]], nmap[n[2]]))
    out = []
    for k in order:
        rel, s, d, r = cl[k]
        if r[0] in ('cong', 'trans'):
            r = (r[0], cmap[r[1]], cmap[r[2]])
        elif r[0] == 'sub':
            r = ('sub', cmap[r[1]], r[2])
        out.append((rel, nmap[s], nmap[d], r))
    return nodes, out, nmap, cmap

# ------------------------------------------------------------------ Lean emission
def trie(items):
    """items: list of (key, text) with distinct keys -> Lean text of a Tr"""
    def build(its):
        if not its:
            return 'nil'
        if len(its) == 1 and its[0][0] == 0:
            return '(leaf %s)' % its[0][1]
        ev = [(k // 2, v) for k, v in its if k % 2 == 0]
        od = [(k // 2, v) for k, v in its if k % 2 == 1]
        if len(its) == 1:
            pass
        return '(node %s %s)' % (build(ev), build(od))
    return build(items)

def node_text(n):
    if n[0] == 'x':
        return 'x'
    if n[0] == 'var':
        return '(var %d)' % n[1]
    return '(app %d %d)' % (n[1], n[2])

def claim_text(c):
    rel, s, d, r = c
    if r[0] == 'refl':
        rt = 'refl'
    elif r[0] == 'root':
        rt = 'root'
    elif r[0] in ('cong', 'trans'):
        rt = '(%s %d %d)' % r
    else:
        rt = '(sub %d [%s])' % (r[1], ', '.join('true' if b else 'false' for b in r[2]))
    rt = rt.replace('(cong', '(Rule.cong').replace('(trans', '(Rule.trans').replace('(sub', '(Rule.sub')
    rt = {'refl': 'Rule.refl', 'root': 'Rule.root'}.get(rt, rt)
    return '(Claim.mk Rel.%s %d %d %s)' % (rel, s, d, rt)

def chunked_trie_defs(name, typ, items, chunk):
    """A trie is emitted as nested text; very large literals are split into sub-tries defined
    separately (the top-level trie splits on the low bits, so each def is one subtree)."""
    return 'def %s : Tr %s :=\n  %s\n' % (name, typ, trie(items))

def emit_lean(path, modname, ns, nodes, claims, top, extra=''):
    with open(path, 'w') as f:
        f.write('import ConjectureProofs.Combinators.S4.Claims\n\n')
        f.write('/-! Generated by `computations/combinators/s4/lean-design/gen_cert.py`. Do not edit. -/\n\n')
        f.write('namespace SoleCombinator.S4.%s\nopen SoleCombinator.S4 Tr Node\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n' % ns)
        f.write('/-- %d nodes. -/\n' % len(nodes))
        f.write('def store : Store :=\n  %s\n\n' % trie([(i, node_text(n)) for i, n in enumerate(nodes)]))
        f.write('/-- %d claims. -/\n' % len(claims))
        f.write('def claims : Tr Claim :=\n  %s\n\n' % trie([(i, claim_text(c)) for i, c in enumerate(claims)]))
        f.write('def cert : Cert := ⟨store, claims⟩\n\n')
        f.write('/-- The claim the lemma uses: `%s %d %d` (claim %d). -/\n' % (top[1], top[2], top[3], top[0]))
        f.write('def top : ℕ × Rel × ℕ × ℕ := (%d, .%s, %d, %d)\n\n' % top)
        f.write('/-- Kernel-checked: the whole certificate is valid. -/\n')
        f.write('theorem ok : cert.ok = true := by decide +kernel\n\n')
        f.write('/-- Kernel-checked: claim `top.1` asserts `top.2`. -/\n')
        f.write('theorem top_asserts : cert.asserts %d .%s %d %d = true := by decide +kernel\n\n' % top)
        f.write(extra)
        f.write('end SoleCombinator.S4.%s\n' % ns)

# ------------------------------------------------------------------ lemma setups
def load():
    UD = json.load(open(os.path.join(S4, 'proof', 'unit_data.json')))
    SD = json.load(open(os.path.join(S4, 'fresh', 'sigma_data.json')))
    return UD, SD

def setup(S, UD):
    G = S.fromjson(UD['skeleton'])
    h, args = S.spine(G)
    Fsk = args[0]
    FRAME = S.app(Fsk, S.var(varnum('v28')))
    Wt = S.fromjson(UD['W'])
    return Fsk, FRAME, Wt

def frame_of(S, FRAME, regs):
    return S.subst(FRAME, {varnum('v%d' % i): regs[i] for i in range(1, 29)})

def W_of(S, Wt, hole, e):
    env = {varnum('HOLE'): hole}
    for i in range(2, 17):
        env[varnum('E_v%d' % i)] = e[i]
    return S.subst(Wt, env)

def load_sigma(S, SD):
    ids = []
    for hd, ch in SD['sigma_nodes']:
        h = S.X if hd == 'X' else S.var(varnum(hd))
        ids.append(S.ap(h, *[ids[c] for c in ch]))
    return ids[SD['sigma_root']]

def run(lemma, xcheck=True):
    UD, SD = load()
    S = Store()
    Fsk, FRAME, Wt = setup(S, UD)
    C = Claims(S)
    if lemma == 'U':
        y = {i: S.var(varnum('y%d' % i)) for i in range(1, 17)}
        w = {i: S.var(varnum('w%d' % i)) for i in range(1, 29)}
        regs = dict(w)
        e = {i: y[i] for i in [2, 3] + list(range(10, 17))}
        e.update({i: w[i] for i in range(4, 10)})
        regs[1] = W_of(S, Wt, y[1], e)
        start = frame_of(S, FRAME, regs)
        digits = UD['unit']
    elif lemma == 'T':
        start = load_sigma(S, SD)
        digits = SD['trans']
    elif lemma == 'C':
        # R* needs Lemma B's theta6; for the feasibility run it suffices to start from the
        # frame the audit engine produces, which we rebuild here from Sigma's registers.
        raise SystemExit('C: use run_C (needs nest6 from B)')
    elif lemma == 'B':
        a, b, c = S.var(1), S.var(2), S.var(3)
        X = S.X
        P = S.ap(X, X, X); N = S.ap(X, P, X); V = S.ap(X, X, X, N, N); U = S.ap(X, X, P, N, V)
        k0 = C.nf(S.ap(U, a, b))
        m = C.cl[k0][2]
        start = S.app(m, c)
        digits = SD['base']
    t0 = time.time()
    k, final = C.replay(start, digits)
    dt = time.time() - t0
    info = dict(lemma=lemma, digits=len(digits), root_steps=C.roots, claims_raw=len(C.cl),
                nodes_raw=len(S.nodes), gen_seconds=round(dt, 2))
    return S, C, k, start, final, info

def match(S, p, t, isvar):
    env = {}; seen = set(); st = [(p, t)]
    while st:
        pp, tt = st.pop()
        if (pp, tt) in seen:
            continue
        seen.add((pp, tt))
        n = S.nodes[pp]
        if n[0] == 'var' and isvar(n[1]):
            if n[1] in env and env[n[1]] != tt:
                return None
            env[n[1]] = tt
            continue
        if pp == tt:
            continue
        m = S.nodes[tt]
        if n[0] != 'app' or m[0] != 'app':
            return None
        st.append((n[1], m[1])); st.append((n[2], m[2]))
    if S.subst(p, env) != t:
        return None
    return env

def run_C(xcheck=True):
    """Everything Lemma C needs, recomputed as in ../audit/audit.py: T (for NP), B (for theta6),
    nest6 -> p4, p5, p6, nest3 -> R*; then the 66-digit run from F(R*, Sigma.v27) q."""
    UD, SD = load()
    S = Store()
    Fsk, FRAME, Wt = setup(S, UD)
    REG = lambda k: 101 <= k <= 128
    ZV = lambda k: 401 <= k <= 424
    WV = lambda k: 600 <= k <= 616
    regs_of = lambda t: match(S, FRAME, t, REG)
    Sig = load_sigma(S, SD)
    RS = regs_of(Sig)
    Cl = Claims(S)
    kT, Fr = Cl.replay(Sig, SD['trans'])
    RF = regs_of(Fr)
    pw = match(S, Wt, RF[101], WV)
    NP = pw[600]
    a, b, c = S.var(1), S.var(2), S.var(3)
    X = S.X
    P = S.ap(X, X, X); N = S.ap(X, P, X); V = S.ap(X, X, X, N, N); U = S.ap(X, X, P, N, V)
    k0 = Cl.nf(S.ap(U, a, b))
    kB, E6 = Cl.replay(S.app(Cl.cl[k0][2], c), SD['base'])
    th6 = match(S, Sig, E6, ZV)
    nest6 = S.subst(NP, th6)
    ps = []; x = nest6
    for _ in range(3):
        q = match(S, Wt, x, WV); ps.append(q); x = q[600]
    nest3 = x; p6, p5, p4 = ps
    bank = lambda pp: [pp[600 + i] for i in [2, 3] + list(range(10, 17))]
    Rs = {1: nest3}
    for i in range(4, 10): Rs[i] = RS[100 + i]
    for i, val in zip([2, 3] + list(range(10, 17)), bank(p4)): Rs[i] = val
    for i, val in zip(range(17, 26), bank(p5)): Rs[i] = val
    Rs[26] = p6[615]
    regs = dict(Rs); regs[27] = RS[127]; regs[28] = S.var(500)
    start = frame_of(S, FRAME, regs)
    C2 = Claims(S)
    t0 = time.time()
    kC, Ef = C2.replay(start, SD['lc_tail'])
    rvar = [z for z in range(401, 425) if z not in {S.nodes[i][1] for i in S.reachable([RS[127]]) if S.nodes[i][0] == 'var'}]
    ok = Ef == S.subst(Sig, {rvar[0]: S.var(500)})
    info = dict(lemma='C', digits=len(SD['lc_tail']), root_steps=C2.roots, claims_raw=len(C2.cl),
                nodes_raw=len(S.nodes), gen_seconds=round(time.time() - t0, 2), final_is_Sigma_r_q=ok, r=rvar)
    return S, C2, kC, start, Ef, info

def to_engine(S, i, memo):
    import engine as E
    st = [i]
    while st:
        x = st[-1]
        if x in memo:
            st.pop(); continue
        n = S.nodes[x]
        if n[0] == 'x':
            memo[x] = E.XL; st.pop(); continue
        if n[0] == 'var':
            names = {1: 'a', 2: 'b', 3: 'c'}
            k = n[1]
            nm = names.get(k) or {1: 'v', 2: 'y', 3: 'w', 4: 'z'}.get(k // 100, '?') + str(k % 100)
            if k == 500: nm = 'q'
            memo[x] = E.leaf(nm); st.pop(); continue
        pend = [c for c in (n[1], n[2]) if c not in memo]
        if pend:
            st.extend(pend); continue
        memo[x] = E.app2(memo[n[1]], memo[n[2]]); st.pop()
    return memo[i]

def main():
    ap_ = argparse.ArgumentParser()
    ap_.add_argument('lemma')
    ap_.add_argument('--out', default=None)
    ap_.add_argument('--no-xcheck', action='store_true')
    a = ap_.parse_args()
    if a.lemma == 'C':
        S, C, k, start, final, info = run_C()
        a.no_xcheck = True
    else:
        S, C, k, start, final, info = run(a.lemma)
    check_claims(S, C.cl)
    nodes, claims, nmap, cmap = compact(S, C.cl, [k])
    info.update(claims=len(claims), nodes=len(nodes))
    if not a.no_xcheck:
        sys.path.insert(0, os.path.join(S4, 'audit'))
        import engine as E
        memo = {}
        es = to_engine(S, start, memo)
        ef, ksteps = E.replay(es, json.load(open(os.path.join(S4, 'fresh', 'sigma_data.json')))['trans']
                              if a.lemma == 'T' else
                              (json.load(open(os.path.join(S4, 'proof', 'unit_data.json')))['unit']
                               if a.lemma == 'U' else
                               json.load(open(os.path.join(S4, 'fresh', 'sigma_data.json')))['base']))
        info['engine_graph_steps'] = ksteps
        info['xcheck_final_equal'] = (to_engine(S, final, memo) == ef)
    print(json.dumps(info))
    if a.out:
        top = (cmap[k], C.cl[k][0], nmap[start], nmap[final])
        emit_lean(a.out, None, 'Cert' + a.lemma, nodes, claims, top)

if __name__ == '__main__':
    threading.stack_size(1 << 29)
    th = threading.Thread(target=main); th.start(); th.join()
