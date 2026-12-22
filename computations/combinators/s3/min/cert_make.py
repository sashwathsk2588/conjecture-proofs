# Builds replayable certificates (see cert_check.py for the format) by breadth-first search over ALL redex
# positions on the diverging subterm, one segment  t_k ->* C[t_{k+1}]  at a time.
#   python3 cert_make.py START_TERM N OUT.json     START_TERM must equal b b, or any term; segments are searched from START
# The search itself is not trusted: only cert_check.py is.
import sys, json
from collections import deque
sys.path.insert(0, ".")
from cert_check import parse, show, spine, get, put, contract, tn, X, app

def redex_positions(t, pos=""):
    if not isinstance(t, tuple): return
    h, args = spine(t)
    if h == X and len(args) == 5: yield pos
    yield from redex_positions(t[0], pos + "L")
    yield from redex_positions(t[1], pos + "R")

def find_sub(t, target, pos=""):
    if t == target: return pos
    if isinstance(t, tuple):
        r = find_sub(t[0], target, pos + "L")
        if r is None: r = find_sub(t[1], target, pos + "R")
        return r
    return None

def bfs_to_contain(t, target, cap=2_000_000):
    """shortest list of (pos) steps from t to a term containing `target`, and that term."""
    if find_sub(t, target) is not None: return [], t
    prev = {t: None}; dq = deque([t])
    while dq:
        u = dq.popleft()
        for p in redex_positions(u):
            v = put(u, p, contract(get(u, p)))
            if v in prev: continue
            prev[v] = (u, p)
            if find_sub(v, target) is not None:
                steps = []; w = v
                while prev[w] is not None: steps.append(prev[w][1]); w = prev[w][0]
                return steps[::-1], v
            dq.append(v)
            if len(prev) > cap: raise RuntimeError("cap")
    raise RuntimeError("target not reachable")

def main():
    start = parse(sys.argv[1]); N = int(sys.argv[2]); out = sys.argv[3]
    cur = start; steps = []; where = ""   # `where`: position of the current diverging subterm t_k
    sub = start; k0 = None
    # first segment: from START to a term containing t_1 (START = b b = t_0 is a special case: whole term is t_0)
    seg, cur = bfs_to_contain(cur, tn(1))
    t = start
    for p in seg:
        t = put(t, p, contract(get(t, p))); steps.append({"pos": p, "result": show(t)})
    where = find_sub(t, tn(1)); cur = t
    for k in range(2, N + 1):
        sub = get(cur, where)
        seg, _ = bfs_to_contain(sub, tn(k))
        for p in seg:
            cur = put(cur, where + p, contract(get(cur, where + p))); steps.append({"pos": where + p, "result": show(cur)})
        where = find_sub(cur, tn(k))
    cert = {"claim": f"the start term reduces to a term containing b (Q^{N} b), which has an infinite reduction",
            "start": show(start), "steps": steps, "final": {"pos": where, "n": N}}
    json.dump(cert, open(out, "w"), indent=1)
    print("steps:", len(steps), "final position:", where)
if __name__ == "__main__":
    main()
