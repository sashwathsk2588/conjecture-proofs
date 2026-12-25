#!/usr/bin/env python3
"""Kissat campaign on the three-shape system R2: six solvers at once.

direct  monotone matrix interpretation with rule removal (recurses on the rest)
dp / arctic_dp  dependency pairs, repeated pair removal
variants (direct): A general (I free, letter 0 free); B standard I={0}, letter 0
= (E00, 0); C = B with M[0][0]=1.  All use lex-leader symmetry breaking.
UNSAT for (d,w,vw,A) implies UNSAT for every smaller size and for B and C.
"""
import json, os, signal, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
import sat_search as s

HERE = s.HERE
OUT = os.path.join(HERE, "results_kissat.jsonl")
START = time.time()
DEADLINE = float(sys.argv[1]) if len(sys.argv) > 1 else 2700
PER_CALL = 900
LOCK = threading.Lock()
UNSAT = []                      # (dir, d, w, vw, var)
RANK = {"A": 0, "B": 1, "C": 2}

def record(info):
    with LOCK:
        with open(OUT, "a") as f:
            f.write(json.dumps(info) + "\n")
        print(json.dumps(info), flush=True)

def implied(o, d, w, vw, var):
    return any(o == o2 and d <= d2 and w <= w2 and vw <= v2 and RANK[var] >= RANK[x]
               for o2, d2, w2, v2, x in UNSAT)

def run(job):
    method, o, d, w, vw, var = job
    spec = "%s:%s:d%d:w%d:v%d:%s" % job
    if method == "direct" and implied(o, d, w, vw, var):
        return record({"spec": spec, "result": "UNSAT", "how": "implied"})
    R = s.system("R2", o == "r")
    rules, pairs = list(R), None if method == "direct" else s.dependency_pairs(R)
    stages = []
    while True:
        left = DEADLINE - (time.time() - START)
        if left < 30:
            return record({"spec": spec, "result": "NOT_RUN" if not stages else "PARTIAL",
                           "stages": len(stages)})
        t0 = time.time()
        c, meta = s.build(method, rules if method == "direct" else R, d, w, pairs, vw=vw, var=var, sym=True)
        limit = int(min(PER_CALL, DEADLINE - (time.time() - START)))
        status, model = s.kissat_solve(c, limit, spec.replace(":", "_"))
        info = {"spec": spec, "stage": len(stages), "result": status, "seconds": round(time.time() - t0),
                "limit": limit, "vars": c.n, "clauses": len(c.cl),
                "remaining": len(rules) if method == "direct" else len(pairs)}
        if status != "SAT":
            record(info)
            if status == "UNSAT" and method == "direct" and not stages:
                UNSAT.append((o, d, w, vw, var))
            return
        sol = s.decode(method, meta, model)
        sol.update(method=method, reading="reversed" if o == "r" else "forward", d=d, width=w,
                   vwidth=vw, variant=var, rules=rules if method == "direct" else R)
        stages.append(sol)
        items = rules if method == "direct" else pairs
        rest = [x for x, st in zip(items, sol["strict"]) if not st]
        info["removed"] = len(items) - len(rest)
        record(info)
        if method == "direct":
            rules = rest
        else:
            pairs = s.dependency_pairs(R, rest)
        with open(os.path.join(HERE, "kissat_%s.json" % spec.replace(":", "_")), "w") as f:
            json.dump({"stages": stages, "remaining": rules if method == "direct" else pairs}, f)
        if not (rules if method == "direct" else pairs):
            return record({"spec": spec, "result": "PROVED", "stages": len(stages)})

def jobs():
    J = []
    def direct(d, w, vw, var):
        for o in "fr":
            J.append(("direct", o, d, w, vw, var))
    direct(3, 2, 2, "C")
    direct(3, 2, 3, "B")
    J += [("dp", "f", 3, 2, 3, "A"), ("arctic_dp", "f", 3, 3, 3, "A")]
    direct(4, 2, 2, "C")
    direct(2, 3, 3, "A")
    J += [("dp", "r", 3, 2, 3, "A"), ("arctic_dp", "r", 3, 2, 3, "A")]
    direct(4, 2, 3, "B")
    J += [("dp", "f", 4, 2, 3, "A"), ("arctic_dp", "f", 4, 2, 3, "A")]
    direct(3, 3, 3, "B")
    direct(5, 2, 2, "C")
    direct(3, 2, 2, "A")
    direct(5, 2, 3, "B")
    direct(4, 2, 2, "A")
    direct(6, 2, 2, "C")
    direct(4, 3, 3, "B")
    direct(5, 3, 3, "B")
    direct(2, 2, 3, "A")
    direct(3, 2, 3, "A")
    direct(3, 3, 3, "A")
    direct(4, 3, 3, "A")
    direct(5, 2, 2, "A")
    return J

def stop(*_):
    for p in list(s.CHILDREN):
        p.kill()
    os._exit(1)

if __name__ == "__main__":
    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)
    with ThreadPoolExecutor(6) as ex:
        for f in [ex.submit(run, j) for j in jobs()]:
            f.result()
    print("driver done after %d s" % (time.time() - START), flush=True)
