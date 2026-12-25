#!/usr/bin/env python3
"""Independent check (exact integers, no SAT, no code shared with sat_search.py)
of a model_*.json file.  Recomputes every inequality and tests random steps."""
import itertools, json, random, sys

NEG = None

def main(path):
    S = json.load(open(path))
    method, d, rev = S["method"], S["d"], S["reversed"]
    arctic = method == "arctic_dp"
    if arctic:
        plus = lambda a, b: NEG if a is NEG or b is NEG else a + b
        join = lambda xs: max([x for x in xs if x is not NEG], default=NEG)
        ge = lambda a, b: b is NEG or (a is not NEG and a >= b)
        gg = lambda a, b: (a is NEG and b is NEG) or (a is not NEG and (b is NEG or a > b))
    else:
        plus = lambda a, b: a * b
        join = lambda xs: sum(xs)
        ge = lambda a, b: a >= b
        gg = lambda a, b: a > b
    F = {a: (f["M"], f["v"]) for a, f in S["F"].items()}

    def comp(x, y):
        (A, a), (B, b) = x, y
        M = [[join([plus(A[i][k], B[k][j]) for k in range(d)]) for j in range(d)] for i in range(d)]
        v = [join([a[i]] + [plus(A[i][k], b[k]) for k in range(d)]) for i in range(d)]
        return M, v

    def interp(w):
        r = F[w[-1]]
        for ch in reversed(w[:-1]):
            r = comp(F[ch], r)
        return r

    for a, (M, v) in F.items():
        for x in [e for row in M for e in row] + v:
            assert (x is NEG and arctic) or (isinstance(x, int) and x >= 0), "bad entry"

    base = [("1321", "23130"), ("1322", "23131"), ("1323", "23132")]
    if len(S["rules"]) == 4:
        base.append(("1324", "23134"))
    if len(S["rules"][1][0]) == 5:
        base = [("1323", "23132"), ("13223", "231313"), ("13213", "231303")]
    if rev:
        base = [(l[::-1], r[::-1]) for l, r in base]
    assert [list(x) for x in base] == S["rules"], "unexpected rule set"

    strict_rules = []
    for l, r in base:
        (A, a), (B, b) = interp(l), interp(r)
        assert all(ge(A[i][j], B[i][j]) for i in range(d) for j in range(d)), "matrix " + l
        assert all(ge(a[i], b[i]) for i in range(d)), "vector " + l
        if method == "direct":
            strict_rules.append(any(a[i] > b[i] for i in S["I"]))

    if method == "direct":
        I = S["I"]
        assert I
        for a, (M, v) in F.items():
            assert all(any(M[i][j] >= 1 for i in I) for j in I), "not monotone " + a
        print("monotone, all weakly decreasing; strict rules:",
              [l for (l, r), s in zip(base, strict_rules) if s])
        print("removes all of k=1,2,3:", all(strict_rules[:3]))
        random.seed(0)
        alpha = sorted(F)
        bad = tested = 0
        for _ in range(100000):
            w = "".join(random.choice(alpha) for _ in range(random.randint(0, 20)))
            l, r = random.choice(base)
            p = random.randint(0, len(w))
            u, t = w[:p] + l + w[p:], w[:p] + r + w[p:]
            (A, a), (B, b) = interp(u), interp(t)
            k = base.index((l, r))
            ok = all(a[i] >= b[i] for i in range(d)) and (not strict_rules[k] or any(a[i] > b[i] for i in I))
            bad += not ok
            tested += 1
        print("random steps tested:", tested, "violations:", bad)
        assert bad == 0
    else:
        defined = {l[0] for l, _ in base}
        allP = {(l, r[i:]) for l, r in base for i in range(len(r)) if r[i] in defined}
        P = [tuple(p) for p in S["pairs"]]
        assert set(P) <= allP
        print("pairs used:", P)
        print("pairs omitted (dependency graph argument, check by hand):", sorted(allP - set(P)))
        if arctic:
            for a, (M, v) in F.items():
                assert M[0][0] is not NEG or v[0] is not NEG, "not somewhere finite " + a
        mk = {m: (x["row"], x["const"]) for m, x in S["marked"].items()}
        if arctic:
            for m, (row, c) in mk.items():
                assert row[0] is not NEG or c is not NEG

        def marked(w):
            row, c = mk[w[0]]
            if len(w) == 1:
                return row, c
            B, b = interp(w[1:])
            return ([join([plus(row[i], B[i][j]) for i in range(d)]) for j in range(d)],
                    join([c] + [plus(row[i], b[i]) for i in range(d)]))

        st = []
        for l, s in P:
            (A, a), (B, b) = marked(l), marked(s)
            assert all(ge(A[j], B[j]) for j in range(d)) and ge(a, b), "pair " + l
            st.append(gg(a, b) and (not arctic or all(gg(A[j], B[j]) for j in range(d))))
        assert any(st)
        print("strict pairs:", [p for p, s in zip(P, st) if s])
        print("remaining pairs:", [p for p, s in zip(P, st) if not s])

    print("CHECK PASSED")

if __name__ == "__main__":
    main(sys.argv[1])
