# helpers shared by sources_over.py and certify_all22.py
import re
from collections import deque
from backward import rev_all

def closure(seed, cap=3_000_000):
    seen = {seed}; dq = deque([seed])
    while dq and len(seen) < cap:
        t = dq.popleft()
        for s in rev_all(t):
            if s not in seen: seen.add(s); dq.append(s)
    return seen, not dq

def read_pairs(files):
    pairs = []
    for fn in files:
        for l in open(fn):
            m = re.search(r"^n=(\d+) kind=(\S+) weight=(\d+) i=(\d+) u=(.*) \| b=(.*)$", l.strip())
            if m: pairs.append((int(m[1]), int(m[3]), int(m[4]), m[5], m[6]))
    return pairs
