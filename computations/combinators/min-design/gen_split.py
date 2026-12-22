"""Split generator for the S3 and S4 weak-normalisation certificates (format of Min/Cert.lean).

    python3 gen_split.py gen N [--small=600] [--piece=3000] [--file=900000] [--modcost=12000]
                              [--mutate=KIND] [--rule=4|3] [--out=DIR]
    python3 gen_split.py build N [--rule=4|3]          # build the generated modules one by one, measuring each

`gen` computes the certificate as gen_wn.py does (same search, same Python mirror check) and writes,
under ConjectureProofs/Combinators/Min/Data/:
  S4/Part<k>.lean   `noncomputable def`s only, each file at most --file bytes of source; Part k
                    imports Part k-1 (Part 0 imports S4/Glue), so Lake builds them in sequence.
  S4/Def.lean       `bound` and `cert`.
  S4/Check<m>.lean  `decide +kernel` pieces, each about --piece objects at most (nodes, claims,
                    pair entries); Check m imports Check m-1 (Check 0 imports Def).
  S4.lean           assembles the pieces with `allAux_node_of`, `pairOK_of`, `pairsOK_of`,
                    `check_of` into `check_ok : cert.check .s4 = true`.

Every trie is a static binary tree. A node whose expression would be longer than --small characters
is a named `noncomputable def`; the pieces are subtrees of those trees chosen by cost.
`build` runs `lake build` per module, in dependency order, under `/usr/bin/time -l`, and kills the
build if a Lean process passes 2.6 GB of physical footprint.

The layout above is that of --rule=4 (the default). --rule=3 writes S3/ and S3.lean instead; S3/Part0
imports S4.lean, so Lake builds the S3 chain after the S4 chain and never beside it (and S3 reuses
S4/Glue). --out=DIR writes everything under DIR instead of the source tree (to compare outputs).
"""
import sys, os, re, json, time, subprocess, threading, glob

sys.setrecursionlimit(1_000_000)

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
DATA = os.path.join(ROOT, "ConjectureProofs", "Combinators", "Min", "Data")
LOGS = os.path.join(HERE, "logs")
BASE = "ConjectureProofs.Combinators.Min.Data"

def set_rule(rule, out=None):
    """Select the output directory, module prefix and namespace for S3 or S4."""
    global RULE, DATA, SUB, LOGS, MODPFX, NS
    assert rule in (3, 4)
    RULE = rule
    if out:
        DATA = out; LOGS = out
    SUB = os.path.join(DATA, f"S{rule}")
    MODPFX = f"{BASE}.S{rule}"
    NS = f"SoleCombinator.Min.Data.S{rule}"

def modfile():
    return os.path.join(LOGS, "modules.txt" if RULE == 4 else "modules_S3.txt")

# ---------------------------------------------------------------- certificate (as in gen_wn.py)

def build(rule, N):
    L = [-1]; R = [-1]; tag = [0]; cons = {}
    def mk(u, b):
        k = (u, b); i = cons.get(k)
        if i is None:
            i = len(L); cons[k] = i; L.append(u); R.append(b)
            tag.append(tag[u] + 1 if (tag[u] < 4 and tag[b] <= 4) else 5)
        return i
    claims = []
    memo = {}
    def apply(u, b):
        key = (u, b); k = memo.get(key)
        if k is not None:
            if k < 0: raise RuntimeError("loop")
            return k
        memo[key] = -1
        if tag[u] < 4:
            r = mk(u, b); claims.append(('t', u, b, r, None))
        else:
            assert tag[u] == 4 and tag[b] <= 4
            c4 = R[u]; t = L[u]; c3 = R[t]; t = L[t]; c2 = R[t]; t = L[t]; c1 = R[t]; assert L[t] == 0
            rr = lambda k: claims[k][3]
            if rule == 4:
                k1 = apply(c1, c4); k2 = apply(rr(k1), b); k3 = apply(c2, c4); k4 = apply(rr(k3), b)
                k5 = apply(c3, rr(k2)); k6 = apply(rr(k5), rr(k4)); ks = [k1, k2, k3, k4, k5, k6]
            else:
                k1 = apply(c1, c2); k2 = apply(c3, b); k3 = apply(rr(k1), rr(k2)); k4 = apply(c4, b)
                k5 = apply(rr(k3), rr(k4)); ks = [k1, k2, k3, k4, k5]
            claims.append(('r', u, b, rr(ks[-1]), ks))
        k = len(claims) - 1; memo[key] = k
        return k
    relevant = lambda i, t: 5 + i <= N + t
    tabs = {1: [0]}; res = {}
    for i in range(2, N + 1):
        tab = []; p = {}; res[i] = {}
        for j in range(1, i):
            rows = {}
            for pU, U in enumerate(tabs[j]):
                if tag[U] < 4 and not relevant(i, tag[U] + 1): continue
                assert i - j <= N - 5
                row = []
                for B in tabs[i - j]:
                    k = apply(U, B); r = claims[k][3]
                    if relevant(i, tag[r]):
                        if r not in p: p[r] = len(tab); tab.append(r)
                        row.append((k, p[r]))
                    else:
                        row.append((k, 0))
                rows[pU] = row
            res[i][j] = rows
        tabs[i] = tab
    return dict(L=L, R=R, tag=tag, claims=claims, tabs=tabs, res=res, N=N)

def pycheck(rule, d):
    """Mirror of Cert.check."""
    L, R, tag, claims = d['L'], d['R'], d['tag'], d['claims']
    n = len(L)
    for i in range(1, n):
        f, a = L[i], R[i]
        assert f < i and a < i
        want = tag[f] + 1 if (tag[f] < 4 and tag[a] <= 4) else 5
        assert tag[i] == want
    def spine4(u):
        args = []
        for _ in range(4):
            if u == 0: return None
            args.append(R[u]); u = L[u]
        return None if u != 0 else args[::-1]
    for k, (kind, u, b, r, ks) in enumerate(claims):
        if kind == 't':
            assert r != 0 and L[r] == u and R[r] == b
        else:
            c = spine4(u); assert c is not None
            def sub(kk, uu, bb):
                assert kk < k and claims[kk][1] == uu and claims[kk][2] == bb
                return claims[kk][3]
            c1, c2, c3, c4 = c
            if rule == 4:
                assert len(ks) == 6
                r1 = sub(ks[0], c1, c4); r2 = sub(ks[1], r1, b); r3 = sub(ks[2], c2, c4); r4 = sub(ks[3], r3, b)
                r5 = sub(ks[4], c3, r2); r6 = sub(ks[5], r5, r4)
            else:
                assert len(ks) == 5
                r1 = sub(ks[0], c1, c2); r2 = sub(ks[1], c3, b); r3 = sub(ks[2], r1, r2); r4 = sub(ks[3], c4, b)
                r6 = sub(ks[4], r3, r4)
            assert r6 == r
    N = d['N']; relevant = lambda i, t: 5 + i <= N + t
    assert d['tabs'][1][0] == 0
    for i in range(2, N + 1):
        for j in range(1, i):
            for pU, U in enumerate(d['tabs'][j]):
                if tag[U] < 4 and not relevant(i, tag[U] + 1): continue
                for pB, B in enumerate(d['tabs'][i - j]):
                    k, pR = d['res'][i][j][pU][pB]
                    r = claims[k][3]
                    assert claims[k][1] == U and claims[k][2] == B and tag[r] <= 4
                    assert not relevant(i, tag[r]) or d['tabs'][i][pR] == r
    return True

# ---------------------------------------------------------------- static tries

class Nd:
    """A node of a static trie: expr (a name or short inline text), cost, (base, w), children."""
    __slots__ = ('expr', 'cnt', 'base', 'w', 'kids', 'leaves')
    def __init__(s, expr, cnt, base, w, kids, leaves):
        s.expr = expr; s.cnt = cnt; s.base = base; s.w = w; s.kids = kids; s.leaves = leaves

class Emitter:
    def __init__(self, small):
        self.defs = []          # (name, typ, expr) in dependency order
        self.small = small
        self.counters = {}
    def fresh(self, kind):
        n = self.counters.get(kind, 0); self.counters[kind] = n + 1
        return f"{kind}{n}"
    def define(self, name, typ, expr):
        self.defs.append((name, typ, expr))
        return name
    def trie(self, items, typ, kind, base=0, w=1, track=False, force=None):
        """items: list of (local index, value expr, global index). Returns Nd."""
        nd = self._trie(items, typ, kind, base, w, track)
        if force is not None:
            self.define(force, typ, nd.expr)
            nd.expr = force
        return nd
    def _trie(self, items, typ, kind, base, w, track):
        if not items:
            return Nd("nil", 0, base, w, None, [])
        if len(items) == 1 and items[0][0] == 0:
            return Nd(f"(leaf {items[0][1]})", 1, base, w, None, [items[0][2]] if track else [])
        ev = [(i // 2, v, g) for i, v, g in items if i % 2 == 0]
        od = [(i // 2, v, g) for i, v, g in items if i % 2 == 1]
        l = self._trie(ev, typ, kind, base, 2 * w, track)
        r = self._trie(od, typ, kind, base + w, 2 * w, track)
        expr = f"(node {l.expr} {r.expr})"
        leaves = (l.leaves + r.leaves) if track else []
        cnt = l.cnt + r.cnt
        if len(expr) > self.small:
            expr = self.define(self.fresh(kind), typ, expr)
        return Nd(expr, cnt, base, w, (l, r), leaves)

# ---------------------------------------------------------------- generation

class Gen:
    def __init__(self, d, a):
        self.d = d; self.a = a
        self.em = Emitter(a['small'])
        self.pieces = []     # (name, cost, statement)
        self.assembs = []    # (name, statement, proof)
        self.npc = 0; self.nas = 0

    def plan(self, nd, P, costf):
        """Return a proof term (name or `rfl`) of `Tr.allAux P nd.expr nd.base nd.w = true`."""
        c = costf(nd)
        ty = f"Tr.allAux {P} {nd.expr} {nd.base} {nd.w} = true"
        if nd.cnt == 0:
            return "rfl"
        if c <= self.a['piece'] or nd.kids is None:
            name = f"pc{self.npc}"; self.npc += 1
            self.pieces.append((name, c, f"theorem {name} : {ty} := by decide +kernel"))
            return name
        pl = self.plan(nd.kids[0], P, costf); pr = self.plan(nd.kids[1], P, costf)
        name = f"as{self.nas}"; self.nas += 1
        self.assembs.append((name, f"theorem {name} : {ty} :=\n  allAux_node_of (l := {nd.kids[0].expr}) (r := {nd.kids[1].expr}) {pl} {pr}"))
        return name

    def run(self):
        d = self.d; a = self.a; em = self.em
        L, R, tag, claims, N = d['L'], d['R'], d['tag'], d['claims'], d['N']
        mut = a['mutate']
        # ---- store, claims
        store_items = [(i, "MNode.x" if i == 0 else f"(MNode.app {L[i]} {R[i]} {tag[i]})", i) for i in range(len(L))]
        if mut == 'tag':        # a store node with a wrong tag
            i = len(L) // 2
            store_items[i] = (i, f"(MNode.app {L[i]} {R[i]} {(tag[i] + 1) % 6})", i)
        store = em.trie(store_items, "MNode", "st", force="storeRoot")
        def cl(c):
            kind, u, b, r, ks = c
            return f"(Claim.triv {u} {b} {r})" if kind == 't' else f"(Claim.red {u} {b} {r} [{', '.join(map(str, ks))}])"
        claim_items = [(k, cl(c), k) for k, c in enumerate(claims)]
        if mut == 'claim':      # a wrong claim result
            k = next(k for k, c in enumerate(claims) if c[0] == 'r')
            kind, u, b, r, ks = claims[k]
            claim_items[k] = (k, cl((kind, u, b, r + 1, ks)), k)
        cls = em.trie(claim_items, "Claim", "cl", force="claimsRoot")
        # ---- tables
        tabn = {}
        for i, t in d['tabs'].items():
            tabn[i] = em.trie([(p, str(v), p) for p, v in enumerate(t)], "ℕ", f"tb{i}_", track=True, force=f"tab{i}")
        tabs_root = em.trie([(i, f"tab{i}", i) for i in sorted(d['tabs'])], "Tr ℕ", "tbs", force="tabsRoot")
        # ---- res
        res_i = []; mutated = False
        for i in range(2, N + 1):
            rj = []
            for j in range(1, i):
                rows = []
                for pU, row in d['res'][i][j].items():
                    ent = [(pB, f"({k}, {pR})", pB) for pB, (k, pR) in enumerate(row)]
                    if mut == 'pair' and i == N and row and not mutated:     # a pair entry naming the wrong claim
                        k, pR = row[0]; ent[0] = (0, f"({k + 1}, {pR})", 0); mutated = True
                    nd = em.trie(ent, "ℕ × ℕ", f"rw{i}_{j}_")
                    rows.append((pU, nd.expr, pU))
                em.trie(rows, "Tr (ℕ × ℕ)", f"rs{i}_{j}_", force=f"res{i}_{j}")
                rj.append((j, f"res{i}_{j}", j))
            em.trie(rj, "Tr (Tr (ℕ × ℕ))", f"rj{i}_", force=f"res{i}")
            res_i.append((i, f"res{i}", i))
        em.trie(res_i, "Tr (Tr (Tr (ℕ × ℕ)))", "rt", force="resRoot")
        # ---- pieces
        unit = lambda nd: nd.cnt
        self.store_proof = self.plan(store, "(wfP cert.store)" if RULE == 4 else "(Data.S4.wfP cert.store)", unit)
        self.claims_proof = self.plan(cls, f"(cert.checkClaim Rl.s{RULE})", unit)
        self.pair_proofs = {}
        relevant = lambda i, t: 5 + i <= N + t
        for i in range(2, N + 1):
            for j in range(1, i):
                rows = d['res'][i][j]
                tj = d['tabs'][j]
                hc = {}
                for p, U in enumerate(tj):
                    hc[p] = (1 + len(rows[p])) if p in rows else 1
                P = f"(cert.pairBody {i} tab{i - j} tab{i} res{i}_{j})"
                costf = lambda nd, hc=hc: sum(hc[g] for g in nd.leaves)
                self.pair_proofs[(i, j)] = self.plan(tabn[j], P, costf)
        # ---- statistics
        tot = lambda ts: sum(len(x) for x in ts)
        self.stats = dict(N=N, nodes=len(L), claims=len(claims),
                          pairs=sum(len(r) for i in d['res'] for j in d['res'][i] for r in d['res'][i][j].values()),
                          pieces=len(self.pieces), max_piece=max(c for _, c, _ in self.pieces),
                          sum_piece=sum(c for _, c, _ in self.pieces), defs=len(em.defs),
                          tab_sizes={i: len(t) for i, t in d['tabs'].items()})

def header(N):
    flag = "" if RULE == 4 else " --rule=3"
    return f"/-! Generated by `computations/combinators/min-design/gen_split.py gen {N}{flag}`. Do not edit. -/\n\n"

def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f: f.write(text)

def emit(g, a):
    d = g.d; N = d['N']
    for f in glob.glob(os.path.join(SUB, "Part*.lean")) + glob.glob(os.path.join(SUB, "Check*.lean")) + [os.path.join(SUB, "Def.lean")]:
        if os.path.exists(f): os.remove(f)
    opts = "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n"
    mods = [f"{MODPFX}.Glue"] if RULE == 4 else []
    # data parts
    parts = []; cur = []; cursize = 0
    for name, typ, expr in g.em.defs:
        text = f"noncomputable def {name} : Tr ({typ}) :=\n  {expr}\n\n"
        if cur and cursize + len(text) > a['file']:
            parts.append(cur); cur = []; cursize = 0
        cur.append(text); cursize += len(text)
    if cur: parts.append(cur)
    for k, texts in enumerate(parts):
        prev = (f"{MODPFX}.Glue" if RULE == 4 else f"{BASE}.S4") if k == 0 else f"{MODPFX}.Part{k - 1}"
        body = (f"import {prev}\nimport ConjectureProofs.Combinators.Min.Cert\n\n" + header(N) +
                f"namespace {NS}\nopen SoleCombinator.Min SoleCombinator.S4 SoleCombinator.S4.Tr\n\n" + opts + "".join(texts) + f"end {NS}\n")
        write(os.path.join(SUB, f"Part{k}.lean"), body); mods.append(f"{MODPFX}.Part{k}")
    # Def
    body = (f"import {mods[-1]}\n\n" + header(N) + f"namespace {NS}\nopen SoleCombinator.Min SoleCombinator.S4 SoleCombinator.S4.Tr\n\n" +
            f"/-- Every term with at most `bound` leaves is covered. -/\ndef bound : ℕ := {N}\n\n"
            "noncomputable def cert : Cert := ⟨bound, storeRoot, claimsRoot, tabsRoot, resRoot⟩\n\n" + f"end {NS}\n")
    write(os.path.join(SUB, "Def.lean"), body); mods.append(f"{MODPFX}.Def")
    # Check modules
    groups = []; cur = []; cs = 0
    for pc in g.pieces:
        if cur and cs + pc[1] > a['modcost']:
            groups.append(cur); cur = []; cs = 0
        cur.append(pc); cs += pc[1]
    if cur: groups.append(cur)
    for m, grp in enumerate(groups):
        prev = f"{MODPFX}.Def" if m == 0 else f"{MODPFX}.Check{m - 1}"
        body = (f"import {prev}\n\n" + header(N) + f"namespace {NS}\nopen SoleCombinator.Min SoleCombinator.S4 SoleCombinator.S4.Tr\n\n" + opts +
                "\n\n".join(p[2] for p in grp) + f"\n\nend {NS}\n")
        write(os.path.join(SUB, f"Check{m}.lean"), body); mods.append(f"{MODPFX}.Check{m}")
    # top
    out = [f"import {mods[-1]}\n\n" + header(N) +
           f"namespace {NS}\nopen SoleCombinator.Min SoleCombinator.S4 SoleCombinator.S4.Tr\n\n" + opts]
    for name, stmt in g.assembs: out.append(stmt + "\n")
    wf_eq = "wf_eq" if RULE == 4 else "Data.S4.wf_eq"
    out.append(f"theorem store_ok : cert.store.wf = true := by\n  rw [{wf_eq}]\n  exact {g.store_proof}\n")
    out.append(f"theorem claims_ok : cert.claims.all (cert.checkClaim Rl.s{RULE}) = true :=\n  {g.claims_proof}\n")
    for (i, j), pr in g.pair_proofs.items():
        out.append(f"theorem pk_{i}_{j} : cert.pairOK {i} {j} = true :=\n"
                   f"  Cert.pairOK_of (tj := tab{j}) (tk := tab{i - j}) (ti := tab{i}) (rij := res{i}_{j})\n"
                   f"    (by rfl) (by rfl) (by rfl) (by rfl) {pr}\n")
    # pairs_all: case split
    s = [f"theorem pairs_all (i j : ℕ) (h2 : 2 ≤ i) (hi : i ≤ {N}) (hj : 1 ≤ j) (hji : j < i) :\n    cert.pairOK i j = true := by"]
    s.append(f"  have hi' : {' ∨ '.join(f'i = {x}' for x in range(2, N + 1))} := by omega")
    s.append(f"  rcases hi' with {' | '.join('rfl' for _ in range(2, N + 1))}")
    for i in range(2, N + 1):
        if i == 2:
            s.append(f"  · have : j = 1 := by omega\n    subst this; exact pk_2_1")
        else:
            s.append(f"  · have hj' : {' ∨ '.join(f'j = {x}' for x in range(1, i))} := by omega")
            s.append(f"    rcases hj' with {' | '.join('rfl' for _ in range(1, i))}")
            for j in range(1, i): s.append(f"    · exact pk_{i}_{j}")
    out.append("\n".join(s) + "\n")
    out.append("theorem pairs_ok : cert.pairsOK = true :=\n  Cert.pairsOK_of fun i j h2 hi hj hji => pairs_all i j h2 hi hj hji\n")
    out.append("theorem tab1_ok : cert.tab1OK = true := by decide +kernel\n")
    out.append("/-- Kernel-checked, piece by piece. -/\n"
               f"theorem check_ok : cert.check .s{RULE} = true :=\n  Cert.check_of store_ok claims_ok tab1_ok pairs_ok\n")
    out.append(f"end {NS}\n")
    write(os.path.join(DATA, f"S{RULE}.lean"), "\n".join(out))
    mods.append(MODPFX)
    write(modfile(), "\n".join(mods) + "\n")
    return mods, [sum(p[1] for p in grp) for grp in groups]

def gen(args):
    N = int(args[0])
    a = dict(small=600, piece=3000, file=900000, modcost=12000, mutate=None, rule=4, out=None)
    for x in args[1:]:
        k, v = x[2:].split("=")
        a[k] = v if k in ('mutate', 'out') else int(v)
    set_rule(a['rule'], a['out'])
    t0 = time.time(); d = build(RULE, N); t1 = time.time(); pycheck(RULE, d); t2 = time.time()
    g = Gen(d, a); g.run()
    mods, gc = emit(g, a)
    path = lambda m: os.path.join(DATA, m[len(BASE) + 1:].replace(".", "/") + ".lean")
    sizes = {m: os.path.getsize(path(m)) for m in mods if m != f"{MODPFX}.Glue"}
    g.stats.update(build_s=round(t1 - t0, 2), pycheck_s=round(t2 - t1, 2), modules=len(mods), check_group_costs=gc,
                   total_bytes=sum(sizes.values()), max_part_bytes=max(v for m, v in sizes.items() if '.Part' in m))
    print(json.dumps(g.stats))

# ---------------------------------------------------------------- build driver

def footprint_kb(pid):
    """Physical footprint of a process (what the OS charges it), via `footprint`; mapped olean files are not counted."""
    r = subprocess.run(["footprint", "-p", str(pid)], capture_output=True, text=True).stdout
    m = re.search(r"Footprint:\s+([\d.]+)\s+(KB|MB|GB|bytes?)", r)
    if not m: return 0
    return float(m.group(1)) * {"KB": 1, "MB": 1024, "GB": 1024 * 1024}.get(m.group(2), 1 / 1024)

def tree_rss(pid):
    """Largest physical footprint (KB) among the lean processes below pid, and every pid of the tree."""
    out = subprocess.run(["ps", "-axo", "pid=,ppid=,comm="], capture_output=True, text=True).stdout
    kids = {}; comm = {}
    for ln in out.splitlines():
        p = ln.split(None, 2)
        if len(p) < 3: continue
        a_, b_ = int(p[0]), int(p[1]); kids.setdefault(b_, []).append(a_); comm[a_] = p[2]
    seen = []; st = [pid]
    while st:
        x = st.pop(); seen.append(x); st += kids.get(x, [])
    return max((footprint_kb(x) for x in seen if comm.get(x, "").endswith("lean")), default=0), seen

def build_cmd(args):
    N = args[0]; limit_gb = 2.6
    set_rule(3 if "--rule=3" in args else 4)
    args = [x for x in args if not x.startswith("--rule=")]
    mods = [m.strip() for m in open(modfile()) if m.strip()]
    if len(args) > 1: mods = mods[mods.index(args[1]):] if args[1] in mods else mods
    logf = os.path.join(LOGS, f"build_N{N}.log" if RULE == 4 else f"build_S3_N{N}.log")
    summary = []
    with open(logf, "a") as lf:
        for m in mods:
            t0 = time.time()
            p = subprocess.Popen(["/usr/bin/time", "-l", "lake", "build", m], cwd=ROOT, stdout=subprocess.PIPE,
                                 stderr=subprocess.PIPE, text=True)
            peak = 0; killed = False
            def watch():
                nonlocal peak, killed
                while p.poll() is None:
                    r, pids = tree_rss(p.pid); peak = max(peak, r)
                    if r > limit_gb * 1024 * 1024:
                        killed = True
                        for x in pids:
                            try: os.kill(x, 9)
                            except OSError: pass
                        return
                    time.sleep(0.1)
            th = threading.Thread(target=watch); th.start()
            so, se = p.communicate(); th.join()
            wall = time.time() - t0
            def num(pat):
                mm = re.search(pat, se); return float(mm.group(1)) if mm else None
            rec = dict(module=m.replace(MODPFX, f"S{RULE}"), rc=p.returncode, killed=killed, wall=round(wall, 1),
                       user=num(r"([\d.]+)\s+user"), sys=num(r"([\d.]+)\s+sys"),
                       maxrss_gb=round((num(r"(\d+)\s+maximum resident set size") or 0) / 2**30, 2),
                       peak_footprint_gb=round((num(r"(\d+)\s+peak memory footprint") or 0) / 2**30, 2),
                       polled_peak_footprint_gb=round(peak / 2**20, 2))
            errs = [ln for ln in (so + se).splitlines() if "error" in ln.lower()][:5]
            if errs: rec['errors'] = [e.replace(ROOT, ".") for e in errs]
            lf.write(json.dumps(rec) + "\n"); lf.flush(); print(json.dumps(rec), flush=True)
            summary.append(rec)
            if p.returncode != 0: break
    return summary

if __name__ == "__main__":
    cmd = sys.argv[1]
    t = threading.Thread(target=lambda: (gen if cmd == "gen" else build_cmd)(sys.argv[2:]))
    if cmd == "gen":
        threading.stack_size(512 * 1024 * 1024)
        t = threading.Thread(target=lambda: gen(sys.argv[2:]))
    t.start(); t.join()
