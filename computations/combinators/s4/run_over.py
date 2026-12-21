#!/usr/bin/env python3
"""Evaluate every over-budget source term listed in an enum *_over.log with the C++ evaluator at a larger budget.
usage: run_over.py OVERLOG NODES MEMO_ENTRIES MAXSEC PARALLEL
prints one line per distinct source: leaves, outcome, steps, nodes, reason."""
import re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
log, nodes, memo, maxsec, par = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5])
srcs = sorted({m.group(1).replace(" ", "") for l in open(log) for m in [re.search(r"src=(.*)$", l)] if m}, key=lambda s: (s.count("X"), s))
def run(t):
    o = subprocess.run(["./s4", "eval", t, "40000000000", maxsec, nodes, memo], capture_output=True, text=True).stdout
    g = lambda k: (re.search(k + r": (.*)", o) or [None, "?"])[1]
    return "%2d leaves  %-10s steps %-12s %s  src=%s" % (t.count("X"), g("outcome"), g("steps"), g("undecided reason") if "UNDECIDED" in o else "", t)
with ThreadPoolExecutor(par) as ex:
    for line in ex.map(run, srcs): print(line, flush=True)
