"""Test verify.cpp against a naive tree rewriter (no sharing, no memo).

Rule: X x y z w v -> x y (z v) (w v).  A term is "X" or a pair (f, a).
usage: python3 plain_test.py ./verify [exhaustive_max_size]
"""
import random
import subprocess
import sys


def spine(t):
    args = []
    while t != "X":
        args.append(t[1])
        t = t[0]
    return args[::-1]


def step(t):
    """One leftmost-outermost contraction, or None if t is normal."""
    if t == "X":
        return None
    args = spine(t)
    if len(args) >= 5:
        x, y, z, w, v = args[:5]
        out = ((x, y), (z, v))
        out = (out, (w, v))
        for extra in args[5:]:
            out = (out, extra)
        return out
    left = step(t[0])
    if left is not None:
        return (left, t[1])
    right = step(t[1])
    if right is not None:
        return (t[0], right)
    return None


def leaves(t):
    return 1 if t == "X" else leaves(t[0]) + leaves(t[1])


def normal_form(t, max_steps=2000, max_leaves=20000):
    for _ in range(max_steps):
        nxt = step(t)
        if nxt is None:
            return t
        t = nxt
        if leaves(t) > max_leaves:
            return None
    return None


def text(t):
    if t == "X":
        return "X"
    right = text(t[1])
    return text(t[0]) + " " + (right if t[1] == "X" else "(" + right + ")")


def terms(n, cache={1: ["X"]}):
    if n not in cache:
        cache[n] = [(f, a) for i in range(1, n) for f in terms(i) for a in terms(n - i)]
    return cache[n]


def random_term(n, rng, bias):
    if n == 1:
        return "X"
    # a bias towards long left spines produces many redexes
    i = n - 1 if rng.random() < bias else rng.randint(1, n - 1)
    return (random_term(i, rng, bias), random_term(n - i, rng, bias))


def ask(binary, ts):
    inp = "".join(text(t) + "\n" for t in ts)
    r = subprocess.run([binary, "--nf"], input=inp, capture_output=True, text=True, check=True)
    return r.stdout.splitlines()


def main():
    binary = sys.argv[1]
    top = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    for n in range(1, top + 1):
        nfs = [normal_form(t) for t in terms(n)]
        unfinished = sum(x is None for x in nfs)
        done = {x for x in nfs if x is not None}
        print(f"plain size {n} terms {len(nfs)} normalising {len(nfs) - unfinished} "
              f"undecided {unfinished} distinct_nf {len(done)} largest_nf {max(map(leaves, done))}",
              flush=True)
    rng = random.Random(20261221)
    ts = [random_term(rng.randint(6, 30), rng, rng.choice([0.0, 0.3, 0.6, 0.8]))
          for _ in range(40000)]
    out = ask(binary, ts)
    assert len(out) == len(ts)
    compared = reduced = skipped = 0
    for t, got in zip(ts, out):
        want = normal_form(t, 3000, 20000)
        if want is None:
            skipped += 1
            continue
        assert got == text(want), (text(t), got, text(want))
        compared += 1
        reduced += step(t) is not None
    print(f"random terms: {compared} agree ({reduced} of them had a redex), "
          f"{skipped} beyond the plain rewriter's limit, 0 disagree")


if __name__ == "__main__":
    main()
