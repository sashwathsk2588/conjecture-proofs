#!/usr/bin/env python3
"""Independent check of a chain_*.json file (repeated dependency-pair removal),
using check.py for each step's inequalities.  No SAT solver involved.

The pair sets are checked here from scratch against a sound over-approximation
of the dependency graph that only compares root letters: a pair may be dropped
without being strictly oriented only if it lies on no cycle of that graph, or
if sat_search's finer graph dropped it (those are listed for hand checking)."""
import io, json, os, sys, tempfile, contextlib
import check

def cyclic(P):
    n = len(P)
    reach = [[P[i][1][0] == P[j][0][0] for j in range(n)] for i in range(n)]
    for k in range(n):
        for i in range(n):
            for j in range(n):
                reach[i][j] = reach[i][j] or (reach[i][k] and reach[k][j])
    return {P[i] for i in range(n) if reach[i][i]}

def main(path):
    C = json.load(open(path))
    steps = C["chain"]
    R = [tuple(x) for x in steps[0]["rules"]]
    defined = {l[0] for l, _ in R}
    alive = {(l, r[i:]) for l, r in R for i in range(len(r)) if r[i] in defined}
    by_hand = set()
    for n, S in enumerate(steps):
        assert [tuple(x) for x in S["rules"]] == R
        used = {tuple(p) for p in S["pairs"]}
        by_hand |= cyclic(sorted(alive)) - used
        alive = set(used)
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
            json.dump(S, f)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            check.main(f.name)        # asserts every inequality of this step
        os.unlink(f.name)
        P = [tuple(p) for p in S["pairs"]]
        removed = []
        for (l, s), st in zip(P, S["strict"]):
            if st:
                # re-derive strictness rather than trusting the flag
                line = [x for x in buf.getvalue().splitlines() if x.startswith("strict pairs:")][0]
                assert str((l, s)) in line
                removed.append((l, s))
        assert removed
        alive -= set(removed)
        print("step %d %s d=%d: removed %s, %d pairs left" % (n, S["method"], S["d"], removed, len(alive)))
    by_hand |= cyclic(sorted(alive)) - {tuple(p) for p in C["remaining"]}
    left = [tuple(p) for p in C["remaining"]]
    print("pairs dropped only by the finer graph (need a hand argument):", sorted(by_hand))
    if not left and not by_hand:
        print("CHAIN CHECK PASSED: terminating")
    elif not left:
        print("CHAIN CHECK PASSED modulo the graph arguments listed above")
    else:
        print("CHAIN INCOMPLETE; inequalities verified; remaining:", left)

if __name__ == "__main__":
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    main(sys.argv[1])
