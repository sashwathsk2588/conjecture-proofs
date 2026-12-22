#!/usr/bin/env python3
"""Wider backward search: starts U a b c with a, b, c from a pool of small terms and variables
(pool terms up to POOLSIZE leaves, total argument size <= ARGSUM), PADS extra context leaves
added at the root, reverse steps anywhere, cap CAP leaves.  Prints the minimum leaf count
reached (variables count 1 leaf each) and the smallest terms.
usage: backwide.py CAP ARGSUM POOLSIZE PADS
"""
import sys
from backsearch import *


def terms(n):
    if n == 1:
        return [X]
    r = []
    for i in range(1, n):
        for f in terms(i):
            for a in terms(n - i):
                r.append((f, a))
    return r


cap, argsum, poolsize, pads = map(int, sys.argv[1:5])
pool = ['a', 'b', 'c']
for n in range(1, poolsize + 1):
    pool += terms(n)
starts = set()
for a in pool:
    for b in pool:
        for c in pool:
            if size(a) + size(b) + size(c) <= argsum:
                starts.add(ap(U, a, b, c))
best, out = search(list(starts), cap, pads, limit=3_000_000)
print('starts', len(starts), 'explored', len(out))
by = {}
for s, t in out:
    by.setdefault(s, []).append(t)
for s in sorted(by)[:4]:
    print(s, len(by[s]))
    for t in by[s][:4]:
        print('   ', show(t))
