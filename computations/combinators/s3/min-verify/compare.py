"""Compare my run log with the two shard logs of the run being checked.

usage: python3 -I compare.py MY_LOG SHARD0_LOG SHARD1_LOG
"""
import re
import sys


def read(path):
    rows = {}
    for line in open(path):
        m = re.match(r"size +(\d+):? +terms (\d+)", line)
        if not m:
            continue
        row = {"terms": int(m[2])}
        for key, name in (("normalise", "normalising"), ("normalising", "normalising"),
                          ("over_budget", "over_budget"), ("loop", "loop"),
                          ("other", "other"), ("undecided", "undecided"),
                          ("distinct_nf", "distinct_nf"), ("largest_nf", "largest_nf"),
                          ("pairs", "pairs")):
            v = re.search(rf"(?<![\w-]){key} (\d+)", line)
            if v:
                row[name] = int(v[1])
        rows[int(m[1])] = row
    return rows


mine, a, b = (read(p) for p in sys.argv[1:4])
differences = 0
for n in sorted(mine):
    if n not in a or n not in b:
        print(f"size {n}: not in their logs")
        continue
    m, x, y = mine[n], a[n], b[n]
    # sharded rows carry "unevaluated" work: add the halves; unsharded rows agree
    sharded = n > 1 and "pairs" not in x
    theirs = {"terms": x["terms"]}
    if n > 1:
        for key in ("normalising", "over_budget", "loop", "other"):
            theirs[key] = x[key] + y[key] if sharded else x[key]
            assert sharded or x[key] == y[key]
        theirs["largest_nf"] = max(x["largest_nf"], y["largest_nf"])
    if not sharded and n > 1:
        theirs["distinct_nf"] = x["distinct_nf"]
    got = []
    for key in ("terms", "normalising", "distinct_nf", "largest_nf"):
        if key in theirs and key in m:
            ok = theirs[key] == m[key]
            differences += not ok
            got.append(f"{key} {m[key]} {'=' if ok else '!= ' + str(theirs[key])}")
    if "pairs" in x:  # follows from the distinct counts: sum of D(i) D(n-i)
        p = sum(mine[i]["distinct_nf"] * mine[n - i]["distinct_nf"] for i in range(1, n))
        ok = p == x["pairs"]
        differences += not ok
        got.append(f"pairs {p} {'=' if ok else '!= ' + str(x['pairs'])}")
    if n > 1:
        ours = m["undecided"]
        their_fail = theirs["over_budget"] + theirs["loop"] + theirs["other"]
        ok = ours == their_fail
        differences += not ok
        got.append(f"without_nf {ours} {'=' if ok else '!= ' + str(their_fail)}")
    print(f"size {n:2d}: " + "; ".join(got))
print(f"differences: {differences}")
