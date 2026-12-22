# For every over-budget pair (u | b) of an s3enum *_over.log, find small SOURCE terms: breadth-first closure of the
# term  u b  under reverse S3 steps (which never add leaves), so every term found reduces to u b.
# Prints the smallest terms of each closure.
#   python3 sources_over.py LOG [LOG...]
import sys
sys.setrecursionlimit(100000)
from backward import X, size, show, rev_all
from cert_check import parse
from sources_over_lib import closure, read_pairs

pairs = read_pairs(sys.argv[1:])
total = 0
for k, (n, w, i, u, b) in enumerate(pairs):
    seed = (parse(u), parse(b))
    seen, complete = closure(seed)
    lo = min(size(t) for t in seen)
    mins = sorted((t for t in seen if size(t) == lo), key=show)
    atn = [t for t in seen if size(t) == n]
    total += w
    print(f"pair {k}: n={n} weight={w} closure {len(seen)} complete={complete} smallest {lo} leaves; {len(mins)} smallest, {len(atn)} of size {n}")
    for t in mins[:4]: print("    ", show(t).replace(" ", ""))
print("total weight", total)
