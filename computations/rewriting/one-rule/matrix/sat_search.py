#!/usr/bin/env python3
"""SAT search (pycosat) for matrix interpretations of the 3/4-rule systems.

methods
  direct     monotone natural matrix interpretation x -> Mx+v, generalised E_I
             (I nonempty; every letter keeps I positive); all rules weakly
             decreasing, at least one strict (rule removal; this subsumes
             "all strict", so UNSAT here implies UNSAT for all-strict).
  dp         dependency pairs + weakly monotone natural matrices
  arctic_dp  dependency pairs + arctic (max,+) matrices

usage: sat_search.py TAG TIMEOUT_PER_JOB GLOBAL_DEADLINE WORKERS SPEC...
  SPEC = method:orientation(f|r):rules(3|4):d:width
"""
import json, os, subprocess, sys, time
import multiprocessing as mp
import pycosat

HERE = os.path.dirname(os.path.abspath(__file__))
CHILDREN = set()

# ---------------------------------------------------------------- systems
R2 = [("1323", "23132"), ("13223", "231313"), ("13213", "231303")]

def system(rules_n, rev):
    if rules_n == "R2":
        return [(l[::-1], r[::-1]) for l, r in R2] if rev else list(R2)
    rules_n = int(rules_n)
    R = [("1321", "23130"), ("1322", "23131"), ("1323", "23132")]
    if rules_n == 4:
        R.append(("1324", "23134"))
    if rev:
        R = [(l[::-1], r[::-1]) for l, r in R]
    return R

def dependency_pairs(R, given=None):
    """pairs (l, s): l -> r a rule, s a suffix of r with defined first letter,
    restricted to non-trivial SCCs of a sound over-approximation of the graph."""
    defined = {l[0] for l, _ in R}
    P = []
    for l, r in R:
        for i in range(len(r)):
            if r[i] in defined:
                P.append((l, r[i:]))
    P = list(dict.fromkeys(P))
    if given is not None:
        P = [p for p in P if p in [tuple(g) for g in given]]
    rev = R[0][0][0] != "1"
    r2 = len(R[0][1]) == 5 and len(R) == 3 and len(R[1][0]) == 5

    def may_connect(p, q):
        s, l2 = p[1], q[0]
        if s[0] != l2[0]:
            return False
        t = s[1:]                       # must rewrite (with x) to l2[1:]...
        if not t:
            return True
        if not rev:                     # l2 = 1 3 2 k
            if t[0] != "3":             # a first letter never becomes 3
                return False
            if len(t) == 1:
                return True
            # second letter must become 2: it is 2, or a 1 rewritten at its root
            return t[1] in "12"
        if r2:                          # reversed R2: no pruning beyond roots
            return True
        # reversed: l2 = k 2 3 1, tail must reach 2 3 1; first letters only fall
        if int(t[0]) < 2:
            return False
        if t[0] == "2" and len(t) > 1 and int(t[1]) < 3:
            return False
        return True

    n = len(P)
    reach = [[may_connect(P[i], P[j]) for j in range(n)] for i in range(n)]
    for k in range(n):
        for i in range(n):
            if reach[i][k]:
                for j in range(n):
                    reach[i][j] = reach[i][j] or reach[k][j]
    return [P[i] for i in range(n) if reach[i][i]]

# ---------------------------------------------------------------- circuits
class C:
    def __init__(self):
        self.n = 1
        self.cl = [[1]]                 # var 1 = TRUE
        self.cache = {}
    T, F = 1, -1
    def var(self):
        self.n += 1
        return self.n
    def AND(self, a, b):
        if a == -1 or b == -1 or a == -b: return -1
        if a == 1 or a == b: return b
        if b == 1: return a
        k = ('a', a, b) if a < b else ('a', b, a)
        v = self.cache.get(k)
        if v is None:
            v = self.cache[k] = self.var()
            self.cl += [[-v, a], [-v, b], [v, -a, -b]]
        return v
    def OR(self, a, b):
        return -self.AND(-a, -b)
    def ORL(self, xs):
        r = -1
        for x in xs: r = self.OR(r, x)
        return r
    def XOR(self, a, b):
        if a == -1: return b
        if b == -1: return a
        if a == 1: return -b
        if b == 1: return -a
        if a == b: return -1
        if a == -b: return 1
        k = ('x', a, b) if a < b else ('x', b, a)
        v = self.cache.get(k)
        if v is None:
            v = self.cache[k] = self.var()
            self.cl += [[-v, a, b], [-v, -a, -b], [v, -a, b], [v, a, -b]]
        return v
    def imp(self, a, b):
        self.cl.append([-a, b])
    # binary numbers, LSB first
    def add(self, a, b):
        n = max(len(a), len(b))
        out, c = [], -1
        for i in range(n):
            x = a[i] if i < len(a) else -1
            y = b[i] if i < len(b) else -1
            s = self.XOR(x, y)
            out.append(self.XOR(s, c))
            c = self.OR(self.AND(x, y), self.AND(s, c))
        if c != -1: out.append(c)
        return out
    def mul(self, small, big):
        r = []
        for i, b in enumerate(small):
            r = self.add(r, [-1] * i + [self.AND(b, x) for x in big])
        return r
    def gt_ge(self, a, b):
        gt, eq = -1, 1
        for i in range(max(len(a), len(b)) - 1, -1, -1):
            x = a[i] if i < len(a) else -1
            y = b[i] if i < len(b) else -1
            gt = self.OR(gt, self.AND(eq, self.AND(x, -y)))
            eq = self.AND(eq, -self.XOR(x, y))
        return gt, self.OR(gt, eq)
    # arctic numbers: unary u[i] = "value >= i"; u = [] is -inf
    def a_new(self, top):
        u = [self.var() for _ in range(top + 1)]
        for i in range(top): self.imp(u[i + 1], u[i])
        return u
    def a_max(self, a, b):
        n = max(len(a), len(b))
        return [self.OR(a[i] if i < len(a) else -1, b[i] if i < len(b) else -1) for i in range(n)]
    def a_plus(self, a, b):
        if not a or not b: return []
        return [self.ORL([self.AND(a[i], b[s - i]) for i in range(len(a)) if 0 <= s - i < len(b)])
                for s in range(len(a) + len(b) - 1)]
    def a_ge(self, a, b):               # a >= b
        r = 1
        for i, y in enumerate(b):
            x = a[i] if i < len(a) else -1
            r = self.AND(r, self.OR(-y, x))
        return r
    def a_gg(self, a, b):               # a > b, or both -inf
        r = 1
        for i, y in enumerate(b):
            x = a[i + 1] if i + 1 < len(a) else -1
            r = self.AND(r, self.OR(-y, x))
        return r

# ---------------------------------------------------------------- encoding
def build(method, R, d, w, pairs=None, vw=None, var="A", sym=False):
    """vw: vector entry width (default w).  direct method only: var "B" fixes
    I={0} and letter 0 to its smallest monotone map (E00, 0), which loses
    nothing since 0 occurs only in right sides; var "C" is B with M[0][0]=1
    for every letter.  sym: lex-leader symmetry breaking over index swaps."""
    c = C()
    arctic = method == "arctic_dp"
    top = (1 << w) - 1
    P = [] if method == "direct" else (dependency_pairs(R) if pairs is None else pairs)
    letters = sorted({ch for l, r in R for ch in l + r})
    new = (lambda: c.a_new(top)) if arctic else (lambda: [c.var() for _ in range(w)])
    if arctic:
        add, mul, zero = c.a_max, c.a_plus, []
    else:
        add, mul, zero = c.add, c.mul, []
    vw = vw or w
    vnew = (lambda: c.a_new((1 << vw) - 1)) if arctic else (lambda: [c.var() for _ in range(vw)])
    F = {a: ([[new() for _ in range(d)] for _ in range(d)], [vnew() for _ in range(d)]) for a in letters}
    if method == "direct" and var in "BC" and "0" in F:
        F["0"] = ([[[1] if i == j == 0 else [] for j in range(d)] for i in range(d)], [[] for _ in range(d)])
    if var == "C":
        for a in letters:
            x = F[a][0][0][0]
            if x != [1]:
                c.cl.append([x[0]])
                for b in x[1:]: c.cl.append([-b])
    cache = {}

    def interp(word):
        if len(word) == 1:
            return F[word]
        if word in cache:
            return cache[word]
        A, a = F[word[0]]
        B, b = interp(word[1:])
        M = []
        for i in range(d):
            row = []
            for j in range(d):
                s = zero
                for k in range(d):
                    s = add(s, mul(A[i][k], B[k][j]))
                row.append(s)
            M.append(row)
        v = []
        for i in range(d):
            s = a[i]
            for k in range(d):
                s = add(s, mul(A[i][k], b[k]))
            v.append(s)
        cache[word] = (M, v)
        return M, v

    def nz(x):                           # value is positive / finite
        if arctic: return x[0]
        return c.ORL(x)

    def ge(x, y):
        return c.a_ge(x, y) if arctic else c.gt_ge(x, y)[1]

    meta = {"letters": letters, "F": F, "P": P}
    if method == "direct":
        I = [c.var() for _ in range(d)]
        c.cl.append(list(I))
        if var in "BC":
            for i in range(d):
                c.cl.append([I[i] if i == 0 else -I[i]])
        elif sym:                        # WLOG I is a prefix 0..m-1
            c.cl.append([I[0]])
            for i in range(d - 1):
                c.imp(I[i + 1], I[i])
        for a in letters:
            M = F[a][0]
            for j in range(d):
                c.cl.append([-I[j]] + [c.AND(I[i], nz(M[i][j])) for i in range(d)])
        strict = []
        for l, r in R:
            (A, a), (B, b) = interp(l), interp(r)
            for i in range(d):
                for j in range(d):
                    c.cl.append([ge(A[i][j], B[i][j])])
                c.cl.append([ge(a[i], b[i])])
            strict.append(c.ORL([c.AND(I[i], c.gt_ge(a[i], b[i])[0]) for i in range(d)]))
        c.cl.append(strict)
        if sym:
            for i in range(1, d - 1):
                lex_leader(c, F, {}, i, d, -c.XOR(I[i], I[i + 1]))
        meta.update(I=I, strict=strict)
        return c, meta

    # dependency pairs
    for l, r in R:
        (A, a), (B, b) = interp(l), interp(r)
        for i in range(d):
            for j in range(d):
                c.cl.append([ge(A[i][j], B[i][j])])
            c.cl.append([ge(a[i], b[i])])
    if arctic:
        for a in letters:
            c.cl.append([nz(F[a][0][0][0]), nz(F[a][1][0])])
    marks = sorted({l[0] for l, _ in P})
    mk = {m: ([new() for _ in range(d)], new()) for m in marks}
    if arctic:
        for m in marks:
            c.cl.append([nz(mk[m][0][0]), nz(mk[m][1])])

    def marked(word):
        row, k = mk[word[0]]
        if len(word) == 1:
            return row, k
        B, b = interp(word[1:])
        out = []
        for j in range(d):
            s = zero
            for i in range(d):
                s = add(s, mul(row[i], B[i][j]))
            out.append(s)
        s = k
        for i in range(d):
            s = add(s, mul(row[i], b[i]))
        return out, s

    strict = []
    for l, s in P:
        (A, a), (B, b) = marked(l), marked(s)
        for j in range(d):
            c.cl.append([ge(A[j], B[j])])
        c.cl.append([ge(a, b)])
        if arctic:
            st = c.a_gg(a, b)
            for j in range(d):
                st = c.AND(st, c.a_gg(A[j], B[j]))
        else:
            st = c.gt_ge(a, b)[0]
        strict.append(st)
    c.cl.append(strict)
    if sym:
        for i in range(1 if arctic else 0, d - 1):
            lex_leader(c, F, mk, i, d, 1)
    meta.update(mk=mk, strict=strict)
    return c, meta

def lex_leader(c, F, mk, i, d, guard):
    """guard -> X >=lex swap_{i,i+1}(X), X = all interpretation bits"""
    s = lambda k: i + 1 if k == i else i if k == i + 1 else k
    pairs = []
    for a in sorted(F):
        M, v = F[a]
        pairs += [(v[k], v[s(k)]) for k in range(d) if s(k) != k]
        pairs += [(M[k][l], M[s(k)][s(l)]) for k in range(d) for l in range(d) if (s(k), s(l)) != (k, l)]
    for m in sorted(mk):
        row = mk[m][0]
        pairs += [(row[k], row[s(k)]) for k in range(d) if s(k) != k]
    eq = guard
    for x, y in pairs:
        for p in range(max(len(x), len(y)) - 1, -1, -1):
            a = x[p] if p < len(x) else -1
            b = y[p] if p < len(y) else -1
            if a == b:
                continue
            c.cl.append([-eq, a, -b])
            eq = c.AND(eq, -c.XOR(a, b))

def kissat_solve(c, seconds, tag):
    """returns (status, model or None); status in SAT/UNSAT/TIMEOUT"""
    fn = os.path.join(HERE, "tmp_%s_%d.cnf" % (tag, os.getpid()))
    try:
        with open(fn, "w") as f:
            f.write("p cnf %d %d\n" % (c.n, len(c.cl)))
            f.writelines(" ".join(map(str, cl)) + " 0\n" for cl in c.cl)
        p = subprocess.Popen(["kissat", "--time=%d" % max(1, seconds), "-q", fn],
                             stdout=subprocess.PIPE, text=True)
        CHILDREN.add(p)
        try:
            out, _ = p.communicate(timeout=seconds + 30)
        except subprocess.TimeoutExpired:
            p.kill()
            out, _ = p.communicate()
        finally:
            CHILDREN.discard(p)
        if p.returncode == 20:
            return "UNSAT", None
        if p.returncode != 10:
            return "TIMEOUT" if p.returncode >= 0 else "KILLED", None
        model = [int(t) for line in out.splitlines() if line.startswith("v") for t in line.split()[1:]]
        true = set(model)
        assert all(any(l in true for l in cl) for cl in c.cl), "bad model"
        return "SAT", model
    finally:
        if os.path.exists(fn):
            os.remove(fn)

def decode(method, meta, model):
    val = set(x for x in model if x > 0)
    t = lambda l: (l > 0 and l in val) or (l < 0 and -l not in val)
    if method == "arctic_dp":
        num = lambda x: (sum(map(t, x)) - 1) if x and t(x[0]) else None
    else:
        num = lambda x: sum(1 << i for i, b in enumerate(x) if t(b))
    out = {"F": {a: {"M": [[num(e) for e in row] for row in M], "v": [num(e) for e in v]}
                 for a, (M, v) in meta["F"].items()}}
    if "I" in meta:
        out["I"] = [i for i, l in enumerate(meta["I"]) if t(l)]
    if "mk" in meta:
        out["marked"] = {m: {"row": [num(e) for e in r], "const": num(k)} for m, (r, k) in meta["mk"].items()}
        out["pairs"] = meta["P"]
    out["strict"] = [t(l) for l in meta["strict"]]
    return out

LADDER = [("arctic_dp", 2, 2), ("arctic_dp", 3, 2), ("dp", 2, 2), ("arctic_dp", 3, 3), ("dp", 2, 3),
          ("arctic_dp", 4, 2), ("dp", 3, 2), ("arctic_dp", 4, 3), ("dp", 3, 3), ("arctic_dp", 5, 2),
          ("dp", 4, 2), ("arctic_dp", 5, 3), ("dp", 4, 3), ("dp", 5, 2), ("arctic_dp", 6, 2), ("dp", 6, 2)]

def chain(spec, q):
    """repeated dependency-pair removal; one solver call per step, ladder of shapes.
    spec = chain:orientation:rules:start-rung:step-seconds  (run inside a job)"""
    _, o, nr, rung, step_t = spec.split(":")
    R = system(nr, o == "r")
    pairs = dependency_pairs(R)
    steps = []
    fn = os.path.join(HERE, "chain_%s_%s_%s.json" % (o, nr, rung))
    t0 = time.time()
    while pairs:
        sol = None
        for method, d, w in LADDER[int(rung):]:
            if time.time() - t0 > 420:
                break
            qq = mp.Queue()
            p = mp.Process(target=solve_one, args=(method, R, d, w, pairs, qq))
            p.start()
            try:
                sol = qq.get(timeout=max(1.0, min(float(step_t), 420 - (time.time() - t0))))
                status = "SAT" if sol else "UNSAT"
            except Exception:
                sol, status = None, "TIMEOUT"
            p.kill(); p.join()
            print("  %s remaining=%d %s d=%d w=%d %s t=%d" % (spec, len(pairs), method, d, w, status,
                  time.time() - t0), flush=True)
            if sol:
                break
        if not sol:
            break
        sol.update(method=method, reversed=(o == "r"), d=d, width=w, rules=R)
        steps.append(sol)
        left = [p for p, s in zip(pairs, sol["strict"]) if not s]
        pairs = dependency_pairs(R, left)
        with open(fn, "w") as f:
            json.dump({"chain": steps, "remaining": pairs}, f)
    q.put({"spec": spec, "result": "PROVED" if not pairs else "STUCK", "steps": len(steps),
           "remaining": pairs, "file": os.path.basename(fn)})

def solve_one(method, R, d, w, pairs, q):
    c, meta = build(method, R, d, w, pairs)
    res = pycosat.solve(c.cl)
    q.put(decode(method, meta, res) if isinstance(res, list) else None)

def job(spec, out_path, q):
    if spec.startswith("chain:"):
        return chain(spec, q)
    method, o, nr, d, w = spec.split(":")
    R = system(nr, o == "r")
    t0 = time.time()
    c, meta = build(method, R, int(d), int(w))
    res = pycosat.solve(c.cl)
    info = {"spec": spec, "vars": c.n, "clauses": len(c.cl), "seconds": round(time.time() - t0, 1),
            "pairs": len(meta["P"])}
    if isinstance(res, list):
        sol = decode(method, meta, res)
        sol.update(method=method, reversed=(o == "r"), d=int(d), width=int(w), rules=R)
        fn = os.path.join(HERE, "model_" + spec.replace(":", "_") + ".json")
        with open(fn, "w") as f:
            json.dump(sol, f)
        info.update(result="SAT", file=os.path.basename(fn), strict=sol["strict"])
    else:
        info["result"] = res
    q.put(info)

def main():
    tag, per_job, deadline, workers = sys.argv[1], float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
    specs = sys.argv[5:]
    start = time.time()
    out_path = os.path.join(HERE, "results_%s.jsonl" % tag)
    running, pending = {}, list(specs)

    def record(info):
        with open(out_path, "a") as f:
            f.write(json.dumps(info) + "\n")
        print(json.dumps(info), flush=True)

    while pending or running:
        while pending and len(running) < workers and time.time() - start < deadline - 5:
            s = pending.pop(0)
            q = mp.Queue()
            p = mp.Process(target=job, args=(s, out_path, q))
            p.start()
            running[s] = (p, q, time.time())
        time.sleep(0.5)
        for s, (p, q, t0) in list(running.items()):
            if not q.empty():
                record(q.get()); p.join(); del running[s]
            elif not p.is_alive():
                if q.empty():
                    record({"spec": s, "result": "CRASH", "code": p.exitcode}); del running[s]
            elif time.time() - t0 > per_job or time.time() - start > deadline:
                p.kill(); p.join()
                record({"spec": s, "result": "TIMEOUT", "seconds": round(time.time() - t0)}); del running[s]
        if time.time() - start >= deadline - 5 and pending:
            for s in pending:
                record({"spec": s, "result": "NOT_STARTED"})
            pending = []

if __name__ == "__main__":
    main()
