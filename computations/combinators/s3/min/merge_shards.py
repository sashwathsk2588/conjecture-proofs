# Merge the per-shard outputs of s3enum into one per-size table.
#   python3 merge_shards.py SHARD0.out SHARD1.out [...]
# Sizes <= K (stored levels) are identical in every shard and are read from the first file ("size n:" lines);
# sizes > K appear as "RAW shard i/P n=.. norm=.. loop=.. bud=.. other=.." lines whose counts are summed.
# unevaluated = Catalan(n-1) - normalise - loop - over_budget - other  (terms having an undecided proper subterm).
import sys, re
def cat(k):
    c = 1
    for i in range(k): c = c * 2 * (2 * i + 1) // (i + 2)
    return c
raw = {}; stored = {}
for fi, fn in enumerate(sys.argv[1:]):
    for line in open(fn):
        m = re.match(r"RAW\S* shard (\d+)/(\d+) n=(\d+) norm=(\d+) loop=(\d+) bud=(\d+) other=(\d+) evalpairs=(\d+) failpairs_loop=(\d+) failpairs_bud=(\d+)", line)
        if m:
            sh, P, n = int(m[1]), int(m[2]), int(m[3]); v = list(map(int, m.groups()[3:]))
            raw.setdefault(n, {})[sh] = v
        elif fi == 0:
            m = re.match(r"size\s+(\d+): terms (\d+) normalise (\d+) loop (\d+) over_budget (\d+) other (\d+) unevaluated (\d+) \| pairs (\d+) distinct_nf (\d+) largest_nf (\d+)", line)
            if m: stored[int(m[1])] = list(map(int, m.groups()[1:]))
print("| leaves | terms | normalise | loop | over budget | other | unevaluated | note |")
print("|---|---|---|---|---|---|---|---|")
P = len(sys.argv) - 1
for n in sorted(set(stored) | set(raw)):
    if n in raw and len(raw[n]) == P:
        s = [sum(raw[n][i][k] for i in range(P)) for k in range(7)]
        total = cat(n - 1); norm, lo, bu, ot = s[0], s[1], s[2], s[3]
        print(f"| {n} | {total} | {norm} | {lo} | {bu} | {ot} | {total - norm - lo - bu - ot} | streamed, {s[4]} apply-pairs evaluated, fail pairs loop/budget {s[5]}/{s[6]} |")
    elif n in stored:
        t, norm, lo, bu, ot, un, pairs, dn, lg = stored[n]
        print(f"| {n} | {t} | {norm} | {lo} | {bu} | {ot} | {un} | stored, {pairs} pairs, {dn} distinct normal forms, largest nf {lg} leaves |")
    elif n in raw:
        print(f"| {n} | (incomplete: shards {sorted(raw[n])}) |")
