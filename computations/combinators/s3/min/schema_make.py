# Searcher for the certificates checked by schema_check.py (not trusted; the checker is).  The triples (R, G, M)
# were read off the call stacks printed by trace.py.  Reductions are found by a few fixed strategies.
#   python3 schema_make.py OUT.json LOG [LOG...]
import sys, json
sys.setrecursionlimit(100000)
from backward import size, rev_all
from cert_check import parse, spine
from schema_search import find
from sources_over_lib import closure, read_pairs

def st(t):
    if not isinstance(t, tuple): return t
    f, a = t
    return st(f) + ("(" + st(a) + ")" if isinstance(a, tuple) else a)

Q  = "XXXX"
b  = "X(XXX)X(XXXX)(XXXX)"
b2 = "X(X(XXX)X)X(XXXX)(XXXX)"
G2 = "XX(XXX)(X(XXX))"
R3 = "X(XXX)X(XXX(X(XXX)))(XX(XXX)(X(XXX)))"
R4 = "X(XXX)X(X(X(XXX))X(X(XXX)))(XX(XXX)(X(XXX)))"
SCHEMAS = [("b", b, Q, b), ("b2", b2, Q, b2),
           ("c3", R3, G2, "XX(XXX)(%s)(XX)" % R3), ("c4", R4, G2, "XX(XXX)(%s)(XX)" % R4)]

def main():
    out = sys.argv[1]; pairs = read_pairs(sys.argv[2:])
    terms = set()
    for n, w, i, u, bb in pairs:
        seen, complete = closure((parse(u), parse(bb))); assert complete
        terms |= {t for t in seen if size(t) == n}
    print("over-budget pairs", len(pairs), "total weight", sum(p[1] for p in pairs), "distinct source terms", len(terms))
    lemmas = {}
    for name, R, G, M in SCHEMAS:
        r, g, m = parse(R), parse(G), parse(M)
        ls = (find((r, 'S'), ('S', (g, 'S')), minsteps=1), find(((g, 'S'), 'Z'), ('S', 'Z')), find((m, 'Z'), (r, 'Z')))
        print("schema", name, "lemma step counts:", [None if l is None else len(l["steps"]) for l in ls])
        if all(ls): lemmas[name] = ls
    certs = []
    for t in sorted(terms, key=st):
        got = None
        for k in (0, 1):
            for name, R, G, M in SCHEMAS:
                if name not in lemmas: continue
                goal = parse(M)
                for _ in range(k): goal = (parse(G), goal)
                reach = find(t, (parse(R), goal), bfscap=0)
                if reach:
                    got = (name, R, G, M, k, reach); break
            if got: break
        if not got: print("NOT CERTIFIED:", st(t)); continue
        name, R, G, M, k, reach = got
        L1, L2, L3 = lemmas[name]
        certs.append({"schema": name, "start": st(t), "R": R, "G": G, "M": M, "k": k, "reach": reach, "L1": L1, "L2": L2, "L3": L3})
        print(name, "k =", k, "reach", len(reach["steps"]), "steps:", st(t))
    print("certified", len(certs), "of", len(terms))
    json.dump(certs, open(out, "w"))

main()
