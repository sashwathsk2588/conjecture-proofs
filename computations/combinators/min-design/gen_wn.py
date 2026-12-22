"""Generate a weak-normalisation certificate (Min/Cert.lean format) for S3 or S4, all terms <= N leaves.

    python3 gen_wn.py RULE N OUT.lean [MODULE_NAMESPACE] [--no-check] [--stats]

RULE is 3 or 4. The certificate is computed compositionally, as in ../nf_search.py:
nf(u b) = apply(nf u, nf b), where apply(U, B) for normal U, B is the application itself when U has
< 4 arguments (a `triv` claim) and otherwise the contractum evaluated innermost (a `red` claim whose
sub-claims come first). Every apply call is memoised and becomes one claim; tables hold, per size i,
the distinct normal forms of i-leaf terms; res[i][j][pU][pB] = (claim, position in table i).

A Python mirror of `Cert.check` re-checks the certificate before writing it.
"""
import sys, json, time
sys.setrecursionlimit(1_000_000)
import threading
threading.stack_size(512 * 1024 * 1024)

def build(rule, N):
    L = [-1]; R = [-1]; tag = [0]; cons = {}
    def mk(u, b):
        k = (u, b); i = cons.get(k)
        if i is None:
            i = len(L); cons[k] = i; L.append(u); R.append(b)
            tag.append(tag[u] + 1 if (tag[u] < 4 and tag[b] <= 4) else 5)
        return i
    claims = []          # (kind, u, b, r, ks)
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
                if tag[U] < 4 and not relevant(i, tag[U] + 1): continue      # U B normal, irrelevant
                assert i - j <= N - 5                                         # argument tables are complete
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

# ---------------------------------------------------------------- Lean emission

class Emitter:
    def __init__(self, prefix, limit):
        self.defs = []; self.prefix = prefix; self.limit = limit; self.count = 0
    def newdef(self, typ, expr):
        name = f"{self.prefix}{self.count}"; self.count += 1
        # `noncomputable`: no compiled code; the .olean is ~17x smaller and the kernel is unaffected.
        self.defs.append(f"noncomputable def {name} : Tr ({typ}) :=\n  {expr}\n")
        return name
    def trie(self, items, typ):
        """items: list of (index, value-string). Returns an expression of type Tr typ."""
        size = sum(len(v) + 12 for _, v in items)
        if size > self.limit and len(items) > 1:
            ev = [(i // 2, v) for i, v in items if i % 2 == 0]
            od = [(i // 2, v) for i, v in items if i % 2 == 1]
            l = self.trie(ev, typ); r = self.trie(od, typ)
            l = l if len(l) < 64 else self.newdef(typ, l)
            r = r if len(r) < 64 else self.newdef(typ, r)
            return f"(node {l} {r})"
        return self.inline(items)
    def inline(self, items):
        if not items: return "nil"
        if len(items) == 1 and items[0][0] == 0: return f"(leaf {items[0][1]})"
        ev = [(i // 2, v) for i, v in items if i % 2 == 0]
        od = [(i // 2, v) for i, v in items if i % 2 == 1]
        return f"(node {self.inline(ev)} {self.inline(od)})"

def emit(rule, d, out, ns, check=True, limit=40000):
    em = Emitter("d", limit)
    L, R, tag = d['L'], d['R'], d['tag']
    store_items = [(i, "MNode.x" if i == 0 else f"(MNode.app {L[i]} {R[i]} {tag[i]})") for i in range(len(L))]
    store = em.newdef("MNode", em.trie(store_items, "MNode"))
    def cl(c):
        kind, u, b, r, ks = c
        return f"(Claim.triv {u} {b} {r})" if kind == 't' else f"(Claim.red {u} {b} {r} [{', '.join(map(str, ks))}])"
    claims = em.newdef("Claim", em.trie([(k, cl(c)) for k, c in enumerate(d['claims'])], "Claim"))
    tab_items = []
    for i, t in d['tabs'].items():
        e = em.trie(list(enumerate(map(str, t))), "ℕ")
        tab_items.append((i, e if len(e) < 64 else em.newdef("ℕ", e)))
    tabs = em.newdef("Tr ℕ", em.trie(tab_items, "Tr ℕ"))
    res_items = []
    for i in range(2, d['N'] + 1):
        j_items = []
        for j in range(1, i):
            rows = []
            for pU, row in d['res'][i][j].items():
                e = em.trie([(pB, f"({k}, {pR})") for pB, (k, pR) in enumerate(row)], "ℕ × ℕ")
                rows.append((pU, e if len(e) < 64 else em.newdef("ℕ × ℕ", e)))
            e = em.trie(rows, "Tr (ℕ × ℕ)")
            j_items.append((j, e if len(e) < 64 else em.newdef("Tr (ℕ × ℕ)", e)))
        e = em.trie(j_items, "Tr (Tr (ℕ × ℕ))")
        res_items.append((i, e if len(e) < 64 else em.newdef("Tr (Tr (ℕ × ℕ))", e)))
    res = em.newdef("Tr (Tr (Tr (ℕ × ℕ)))", em.trie(res_items, "Tr (Tr (Tr (ℕ × ℕ)))"))
    rl = ".s4" if rule == 4 else ".s3"
    with open(out, "w") as f:
        f.write("import ConjectureProofs.Combinators.Min.Cert\n\n")
        f.write(f"/-! Generated by `computations/combinators/min-design/gen_wn.py {rule} {d['N']}`. Do not edit.\n")
        f.write(f"S{rule}, all terms with at most {d['N']} leaves: {len(L)} store nodes, {len(d['claims'])} claims. -/\n\n")
        f.write(f"namespace {ns}\nopen SoleCombinator.Min SoleCombinator.S4 SoleCombinator.S4.Tr\n\n")
        f.write("set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n")
        for x in em.defs: f.write(x + "\n")
        f.write(f"/-- Every term with at most `bound` leaves is covered. -/\ndef bound : ℕ := {d['N']}\n\n")
        f.write(f"noncomputable def cert : Cert := ⟨bound, {store}, {claims}, {tabs}, {res}⟩\n\n")
        if check:
            f.write(f"/-- Kernel-checked. -/\ntheorem check_ok : cert.check {rl} = true := by decide +kernel\n\n")
        f.write(f"end {ns}\n")
    return em.count

def stats(d):
    claims = d['claims']
    triv = sum(1 for c in claims if c[0] == 't')
    pairs = sum(len(row) for i in range(2, d['N'] + 1) for j in range(1, i) for row in d['res'][i][j].values())
    return dict(N=d['N'], nodes=len(d['L']), claims=len(claims), triv=triv, red=len(claims) - triv, pairs=pairs,
                tab_sizes={i: len(t) for i, t in d['tabs'].items()})

def main():
    rule = int(sys.argv[1]); N = int(sys.argv[2]); out = sys.argv[3]
    ns = sys.argv[4] if len(sys.argv) > 4 and not sys.argv[4].startswith("--") else f"SoleCombinator.Min.Data.S{rule}N{N}"
    t0 = time.time(); d = build(rule, N); t1 = time.time()
    pycheck(rule, d); t2 = time.time()
    st = stats(d); st.update(build_s=round(t1 - t0, 2), pycheck_s=round(t2 - t1, 2))
    limit = next((int(a.split("=")[1]) for a in sys.argv if a.startswith("--limit=")), 40000)
    if out != "-":
        st['defs'] = emit(rule, d, out, ns, check="--no-check" not in sys.argv, limit=limit)
    print(json.dumps(st))

t = threading.Thread(target=main); t.start(); t.join()
