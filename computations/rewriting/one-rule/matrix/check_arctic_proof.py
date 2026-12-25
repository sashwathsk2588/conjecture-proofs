#!/usr/bin/env python3
"""Stand-alone exact checker.  Imports nothing from the SAT code.

Claim: the one-rule system  ababbbabbab -> abbabbbababbba  terminates.
Compact form:  T:  u 1 3 2 k v -> u 2 3 1 3 (k-1) v   (k >= 1).
Three counters M1, M2, M3 reduce this to
    R2:  1323 -> 23132,  13223 -> 231313,  13213 -> 231303
and R2 is shown terminating by dependency pairs with two arctic (max,+)
interpretations.

Concrete well-founded measure that is tested below:
  (M1, M2, M3, multiset of (w0(i), w1(i)) over all positions i with t_i = 1
   and t_{i+1..i+2} != (3, 0)),
where w_s(i) = F#_s( [t_{i+1} t_{i+2} ...]_s (END) ) in interpretation s,
tokens >= 4 read as 0, and END = (0, -inf, ..., -inf).  Pairs are compared
lexicographically, multisets of them by the sorted-descending list.
"""
import itertools, json, os, random, sys

NEG = float("-inf")          # -inf + a = -inf and max() behave as required
R2 = [("1323", "23132"), ("13223", "231313"), ("13213", "231303")]

def load(path):
    D = json.load(open(path))
    num = lambda x: NEG if x is None else x
    out = []
    for S in D["stages"]:
        assert S["reading"] == "forward" and S["method"] == "arctic_dp"
        F = {int(a): ([[num(e) for e in row] for row in f["M"]], [num(e) for e in f["v"]])
             for a, f in S["F"].items()}
        mark = ([num(e) for e in S["marked"]["1"]["row"]], num(S["marked"]["1"]["const"]))
        out.append((S["d"], F, mark))
    return out

def apply(stage, ch, x):
    d, F, _ = stage
    M, v = F[ch]
    return [max([v[i]] + [M[i][k] + x[k] for k in range(d)]) for i in range(d)]

def compose(stage, word):
    """affine map (M, v) of a word, leftmost letter outermost"""
    d = stage[0]
    M = [[0 if i == j else NEG for j in range(d)] for i in range(d)]
    v = [NEG] * d
    for ch in word:
        A, a = stage[1][int(ch)]
        v = [max([v[i]] + [M[i][k] + a[k] for k in range(d)]) for i in range(d)]
        M = [[max(M[i][k] + A[k][j] for k in range(d)) for j in range(d)] for i in range(d)]
    return M, v

def marked(stage, word):
    """coefficient row and constant of F#(word[1:] x) for a word starting with 1"""
    d, _, (row, c) = stage
    assert word[0] == "1"
    B, b = compose(stage, word[1:])
    return ([max(row[i] + B[i][j] for i in range(d)) for j in range(d)] +
            [max([c] + [row[i] + b[i] for i in range(d)])])

def verify_inequalities(stages):
    roots = {l[0] for l, _ in R2}
    assert roots == {"1"}
    pairs = [(l, r[i:]) for l, r in R2 for i in range(len(r)) if r[i] in roots]
    print("all dependency pairs of R2:", pairs)
    # 1303... : letters 3 and 0 behind the marked 1 are no redex roots, so they
    # never change and no left side (13 2..) can ever match again.
    frozen = [p for p in pairs if p[1].startswith("130")]
    live = [p for p in pairs if p not in frozen]
    print("pairs on no cycle (suffix 130.., frozen):", frozen)
    gt = lambda a, b: a > b or (a == NEG and b == NEG)
    status = {p: [] for p in live}
    for n, st in enumerate(stages):
        d, F, (row, c) = st
        assert sorted(F) == [0, 1, 2, 3]
        for a, (M, v) in F.items():
            for e in [x for m in M for x in m] + v:
                assert e == NEG or (isinstance(e, int) and e >= 0)
            assert M[0][0] != NEG or v[0] != NEG, "letter %d not somewhere finite" % a
        assert row[0] != NEG or c != NEG, "marked symbol not somewhere finite"
        for l, r in R2:
            (A, a), (B, b) = compose(st, l), compose(st, r)
            assert all(A[i][j] >= B[i][j] for i in range(d) for j in range(d)), ("rule", l)
            assert all(a[i] >= b[i] for i in range(d)), ("rule", l)
        for p in live:
            x, y = marked(st, p[0]), marked(st, p[1])
            status[p].append("gt" if all(map(gt, x, y)) else
                             "ge" if all(a >= b for a, b in zip(x, y)) else "no")
        print("stage %d (d=%d): all 3 rules weakly decreasing; pairs:" % (n, d),
              {"%s->%s" % p: status[p][n] for p in live})
    for p, seq in status.items():
        k = seq.index("gt")               # strictly decreasing in some stage ...
        assert all(s == "ge" for s in seq[:k]), p     # ... and weakly before it
    print("every cycle pair strictly decreases lexicographically")

# ---- counters -----------------------------------------------------------
def counters(t):
    n = len(t)
    m1 = sum(x - 3 for x in t if x >= 4)
    m2 = sum(1 for i in range(n) if t[i] == 2 and (i + 1 >= n or t[i + 1] != 3)
             and not (i >= 2 and t[i - 1] == 3 and t[i - 2] in (0, 1)))
    m3 = sum(1 for i in range(n) if t[i] == 1 and (i + 1 >= n or t[i + 1] != 3))
    return (m1, m2, m3)

def verify_counter_lemma():
    """Complete for all lengths: each counter is a sum of features reading
    t[i-2..i+1], so a step's change is fixed by 3 tokens on each side.  Tokens
    >= 4 are indistinguishable to M2 and M3, and k >= 4 is decided by M1."""
    ctx = [c for n in range(4) for c in itertools.product(range(6), repeat=n)]
    n = 0
    for u in ctx:
        for v in ctx:
            for k in range(1, 6):
                a = counters(u + (1, 3, 2, k) + v)
                b = counters(u + (2, 3, 1, 3, k - 1) + v)
                n += 1
                shape = k == 3 or (k in (1, 2) and v[:1] == (3,))
                if shape:     # one of the three rules of R2: nothing increases
                    assert all(y <= x for x, y in zip(a, b)), (u, k, v)
                else:         # every other step: lexicographic strict decrease
                    assert b < a, (u, k, v)
    print("counter lemma, all windows: %d cases verified" % n)

def multiset(stages, t):
    s = [x if x < 4 else 0 for x in t]
    xs = [[0] + [NEG] * (st[0] - 1) for st in stages]
    out = []
    for i in range(len(s) - 1, -1, -1):
        if s[i] == 1 and s[i + 1:i + 3] != [3, 0]:
            w = []
            for st, x in zip(stages, xs):
                row, c = st[2]
                val = max([c] + [row[k] + x[k] for k in range(st[0])])
                assert val != NEG
                w.append(val)
            out.append(tuple(w))
        xs = [apply(st, s[i], x) for st, x in zip(stages, xs)]
    out.sort(reverse=True)
    return out

def steps(t):
    for i in range(len(t) - 3):
        if t[i] == 1 and t[i + 1] == 3 and t[i + 2] == 2 and t[i + 3] >= 1:
            yield i, t[:i] + (2, 3, 1, 3, t[i + 3] - 1) + t[i + 4:]

def decreases(stages, t, u):
    a, b = counters(t), counters(u)
    if a != b:
        return b < a
    return multiset(stages, u) < multiset(stages, t)

def run(stages, label, lists):
    n = bad = by_matrix = 0
    for t in lists:
        for _, u in steps(t):
            n += 1
            by_matrix += counters(t) == counters(u)
            if not decreases(stages, t, u):
                bad += 1
                if bad <= 3:
                    print("VIOLATION", t, u)
    print("%s: T-steps %d (decided by the matrix part: %d), violations %d" % (label, n, by_matrix, bad))
    return bad

def random_lists(count):
    rng = random.Random(1)
    for _ in range(count):
        t = []
        while len(t) < rng.randint(9, 60):
            t += rng.choice([[0], [1], [2], [3], [3], [4], [5], [1, 3, 2], [1, 3, 2, 3],
                             [1, 3, 2, 2, 3], [1, 3, 2, 1, 3], [1, 3], [2, 3]])
        yield tuple(t)

L, Rr = "ababbbabbab", "abbabbbababbba"

def original_strings(stages, count):
    """end to end on {a,b}: rewrite with the original rule, encode, compare"""
    rng = random.Random(2)
    enc = lambda w: tuple(len(p) for p in w.split("a")[1:])
    n = bad = 0
    for _ in range(count):
        w = "".join(rng.choice(["a", "b", "ab", "abb", "abbb", L, "abbbb"])
                    for _ in range(rng.randint(1, 12)))
        for _ in range(30):               # follow a random derivation
            pos = [i for i in range(len(w)) if w.startswith(L, i)]
            if not pos:
                break
            i = rng.choice(pos)
            w2 = w[:i] + Rr + w[i + len(L):]
            n += 1
            bad += not decreases(stages, enc(w), enc(w2))
            w = w2
    print("original {a,b} strings: rewrite steps %d, violations %d" % (n, bad))
    return bad

def main():
    path = sys.argv[1]
    maxlen = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    stages = load(path)
    verify_inequalities(stages)
    verify_counter_lemma()
    bad = run(stages, "all lists over {0..5}, length <= %d" % maxlen,
              (t for n in range(4, maxlen + 1) for t in itertools.product(range(6), repeat=n)))
    bad += run(stages, "100000 random longer lists", random_lists(100000))
    bad += original_strings(stages, 20000)
    assert not bad
    print("CHECK PASSED")

if __name__ == "__main__":
    main()
