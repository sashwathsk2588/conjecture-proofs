#!/usr/bin/env python3
"""Independent exact check of a termination proof of T:
    u 1 3 2 k v -> u 2 3 1 3 (k-1) v   (k >= 1)
by the lexicographic tuple (M1, M2, M3, mu_1, mu_2, ...), mu_i being the matrix
measures of a kissat_direct_*.json file.  No SAT solver, no shared code.
(Dependency-pair files are not handled here: use check_chain.py logic.)"""
import itertools, json, random, sys
from check_counters import M1, M2, M3

R2 = [("1323", "23132"), ("13223", "231313"), ("13213", "231303")]

def main(path, maxlen=8, nrandom=100000):
    C = json.load(open(path))
    assert C["stages"] and not C["remaining"], "not a complete proof"
    rev = C["stages"][0]["reading"] == "reversed"
    alive = [(l[::-1], r[::-1]) if rev else (l, r) for l, r in R2]
    stages = []
    for S in C["stages"]:
        assert S["method"] == "direct" and (S["reading"] == "reversed") == rev
        d, I = S["d"], S["I"]
        F = {int(a): (f["M"], f["v"]) for a, f in S["F"].items()}
        used = set(map(int, "".join(x + y for x, y in alive)))
        assert set(F) == used
        for a in range(4):   # a letter absent from the live rules acts as identity
            F.setdefault(a, ([[int(i == j) for j in range(d)] for i in range(d)], [0] * d))
        assert I and all(0 <= i < d for i in I)
        for M, v in F.values():
            assert all(isinstance(x, int) and x >= 0 for row in M for x in row)
            assert all(isinstance(x, int) and x >= 0 for x in v)
            assert all(any(M[i][j] >= 1 for i in I) for j in I), "not monotone"

        def apply(word, F=F, d=d):
            """composite affine map (M, v) of a word, leftmost letter outermost"""
            M = [[int(i == j) for j in range(d)] for i in range(d)]
            v = [0] * d
            for ch in word:
                A, a = F[int(ch)]
                v = [v[i] + sum(M[i][k] * a[k] for k in range(d)) for i in range(d)]
                M = [[sum(M[i][k] * A[k][j] for k in range(d)) for j in range(d)] for i in range(d)]
            return M, v

        strict = []
        for l, r in alive:
            (A, a), (B, b) = apply(l), apply(r)
            assert all(A[i][j] >= B[i][j] for i in range(d) for j in range(d)), l
            assert all(a[i] >= b[i] for i in range(d)), l
            if any(a[i] > b[i] for i in I):
                strict.append((l, r))
        assert strict
        print("stage %d: d=%d I=%s, rules %s, strict %s" % (len(stages), d, I, alive, strict))
        stages.append((d, I, F))
        alive = [x for x in alive if x not in strict]
    assert not alive
    print("all three shapes removed; reading:", "reversed" if rev else "forward")

    def mu(t, stage):
        """value of the list t at the zero vector; letters >= 4 act as 0"""
        d, I, F = stage
        x = [0] * d
        for tok in (t if rev else reversed(t)):
            M, v = F[tok if tok < 4 else 0]
            x = [v[i] + sum(M[i][k] * x[k] for k in range(d)) for i in range(d)]
        return x

    def decreases(t, u):
        for f in (M1, M2, M3):
            a, b = f(t), f(u)
            if a != b:
                return b < a
        for st in stages:
            d, I, _ = st
            a, b = mu(t, st), mu(u, st)
            ge = all(a[i] >= b[i] for i in range(d))
            if ge and any(a[i] > b[i] for i in I):
                return True
            if not ge or any(a[i] != b[i] for i in I):
                return False
        return False

    def steps(t):
        for i in range(len(t) - 3):
            if t[i] == 1 and t[i + 1] == 3 and t[i + 2] == 2 and t[i + 3] >= 1:
                yield t[:i] + (2, 3, 1, 3, t[i + 3] - 1) + t[i + 4:]

    n = bad = 0
    for length in range(4, maxlen + 1):
        for t in itertools.product(range(6), repeat=length):
            for u in steps(t):
                n += 1
                if not decreases(t, u):
                    bad += 1
                    if bad <= 3:
                        print("VIOLATION", t, u)
    print("exhaustive {0..5}, length <= %d: steps %d, violations %d" % (maxlen, n, bad))
    random.seed(0)
    m = bad2 = 0
    for _ in range(nrandom):
        t = [random.randint(0, 5) for _ in range(random.randint(9, 40))]
        p = random.randrange(len(t))
        t[p:p] = [1, 3, 2, random.randint(1, 5)]
        t = tuple(t)
        for u in steps(t):
            m += 1
            bad2 += not decreases(t, u)
    print("random lists %d: steps %d, violations %d" % (nrandom, m, bad2))
    assert not bad and not bad2
    print("CHECK PASSED")

if __name__ == "__main__":
    main(sys.argv[1])
