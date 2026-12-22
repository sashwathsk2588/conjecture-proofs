# Independent checker for "self-similar divergence" certificates.  Imports nothing from the other scripts.
# Plain trees only: no sharing, no memo, no apply recursion.
#   python3 schema_check.py CERTS.json                 check every certificate in the list
#   python3 schema_check.py --mutation-test CERTS.json corrupt each certificate in several ways; all must be rejected
#
# S3:  X x y z w v -> x y (z v) (w v), at any position.  S and Z are variables (inert atoms).
# A certificate gives closed terms R, G, M, a start term T and four reductions, each a list of redex positions
# (L = function part, R = argument part) followed by the position where the goal occurs:
#   reach:  T      ->*  contains  R s_k    where s_0 = M, s_(k+1) = G s_k, and k >= 0 is stated
#   L1:     R S    ->+  contains  S (G S)          (at least one step)
#   L2:     G S Z  ->*  contains  S Z
#   L3:     M Z    ->*  contains  R Z
# THEOREM.  Then T has an infinite reduction.  Proof: let s_0 = M, s_(k+1) = G s_k.  Rewriting commutes with
# substituting terms for S, Z and lifts through contexts.  By L3, and L2 with S := s_k, induction on k gives
# s_k z ->* contains R z for every term z.  By L1, R s_k ->+ contains s_k (G s_k) = s_k s_(k+1), which therefore
# ->* contains R s_(k+1).  So R s_k ->+ contains R s_(k+1) for every k, an infinite reduction; `reach` starts it
# inside a reduct of T.
import sys, json, copy

def parse(s):
    s = s.replace(" ", ""); i = [0]
    def atom():
        c = s[i[0]]; i[0] += 1
        if c in "XSZ": return c
        assert c == '(', "parse error"
        t = term(); assert s[i[0]] == ')'; i[0] += 1; return t
    def term():
        t = atom()
        while i[0] < len(s) and s[i[0]] != ')': t = (t, atom())
        return t
    t = term(); assert i[0] == len(s), "trailing input"; return t

def get(t, pos):
    for c in pos:
        assert isinstance(t, tuple) and c in "LR", "position leaves the term"
        t = t[0] if c == 'L' else t[1]
    return t

def put(t, pos, new):
    if not pos: return new
    if pos[0] == 'L': return (put(t[0], pos[1:], new), t[1])
    return (t[0], put(t[1], pos[1:], new))

def contract(t):
    args = []
    while isinstance(t, tuple): args.append(t[1]); t = t[0]
    assert t == 'X' and len(args) == 5, "no redex X x y z w v at this node"
    v, w, z, y, x = args
    return (((x, y), (z, v)), (w, v))

def replay(start, red, goal, what):
    t = start
    for p in red["steps"]:
        t = put(t, p, contract(get(t, p)))
    assert get(t, red["pos"]) == goal, what + ": goal not found at the stated position"
    return t

def leaves(t): return leaves(t[0]) + leaves(t[1]) if isinstance(t, tuple) else 1

def closed(t): return closed(t[0]) and closed(t[1]) if isinstance(t, tuple) else t == 'X'

def check(c):
    R, G, M, T = (parse(c[k]) for k in ("R", "G", "M", "start"))
    assert all(map(closed, (R, G, M, T))), "R, G, M and the start term must be closed"
    s_k = M
    for _ in range(c["k"]): s_k = (G, s_k)
    replay(T, c["reach"], (R, s_k), "reach")
    assert len(c["L1"]["steps"]) >= 1, "L1 needs at least one step"
    replay((R, 'S'), c["L1"], ('S', (G, 'S')), "L1")
    replay(((G, 'S'), 'Z'), c["L2"], ('S', 'Z'), "L2")
    replay((M, 'Z'), c["L3"], (R, 'Z'), "L3")
    return leaves(T)

def mutations(c):
    def m(f):
        d = copy.deepcopy(c); f(d); return d
    yield "start term altered", m(lambda d: d.update(start="X" + d["start"]))
    yield "R altered", m(lambda d: d.update(R=d["R"] + "X"))
    yield "G altered", m(lambda d: d.update(G=d["G"] + "X"))
    yield "M altered", m(lambda d: d.update(M=d["M"] + "X"))
    yield "k raised", m(lambda d: d.update(k=d["k"] + 1))
    yield "L1 emptied", m(lambda d: d["L1"].update(steps=[]))
    for k in ("reach", "L1", "L2", "L3"):
        yield k + " goal position moved", m(lambda d: d[k].update(pos=d[k]["pos"] + "L"))
        if c[k]["steps"]:
            yield k + " first step moved", m(lambda d: d[k]["steps"].__setitem__(0, d[k]["steps"][0] + "L"))

def main():
    mut = sys.argv[1] == "--mutation-test"
    certs = json.load(open(sys.argv[-1]))
    sizes = [check(c) for c in certs]
    if mut:
        tried = bad = 0
        for c in certs:
            for name, d in mutations(c):
                tried += 1
                try: check(d); bad += 1; print("ACCEPTED (bad):", name, c["start"])
                except (AssertionError, IndexError): pass
        print(f"mutation test: {tried} corrupted certificates, {tried - bad} rejected, {bad} accepted"); sys.exit(1 if bad else 0)
    starts = {parse(c["start"]) for c in certs}
    print(f"OK: {len(certs)} certificates, {len(starts)} distinct start terms, start sizes {sorted(set(sizes))} leaves;")
    print("    each start term has an infinite reduction (theorem in the header of this file)")
    for c, n in zip(certs, sizes): print(f"    {n} leaves  {c['start']}")

main()
