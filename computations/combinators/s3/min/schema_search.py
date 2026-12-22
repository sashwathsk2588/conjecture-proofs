# find(start, goal): a reduction (list of redex positions) from `start` to a term containing `goal`, plus the
# position of the goal; None if the fixed strategies and a bounded breadth-first search do not find one.
from collections import deque
from cert_check import get, put, contract, spine, X
from cert_make import find_sub

def redexes(t, pos=""):
    if not isinstance(t, tuple): return
    h, args = spine(t)
    if h == X and len(args) == 5: yield pos
    yield from redexes(t[0], pos + "L")
    yield from redexes(t[1], pos + "R")

def size(t): return size(t[0]) + size(t[1]) if isinstance(t, tuple) else 1

def innermost(ps, last):
    c = [p for p in ps if not any(q != p and q.startswith(p) for q in ps)]
    return c[-1] if last else c[0]

STRATEGIES = [lambda ps: ps[0], lambda ps: innermost(ps, False), lambda ps: innermost(ps, True),
              lambda ps: ps[-1], lambda ps: max(ps, key=len)]

def find(start, goal, minsteps=0, maxsteps=200, maxsize=1500, bfscap=60000):
    for pick in STRATEGIES:
        t = start; steps = []
        for _ in range(maxsteps):
            w = find_sub(t, goal)
            if w is not None and len(steps) >= minsteps: return {"steps": steps, "pos": w}
            ps = list(redexes(t))
            if not ps or size(t) > maxsize: break
            p = pick(ps); t = put(t, p, contract(get(t, p))); steps.append(p)
    seen = {start}; dq = deque([(start, [])])
    while dq and len(seen) < bfscap:
        t, steps = dq.popleft()
        for p in redexes(t):
            v = put(t, p, contract(get(t, p)))
            if v in seen or size(v) > maxsize: continue
            seen.add(v)
            w = find_sub(v, goal)
            if w is not None and len(steps) + 1 >= minsteps: return {"steps": steps + [p], "pos": w}
            dq.append((v, steps + [p]))
    return None
