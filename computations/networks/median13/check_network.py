#!/usr/bin/env python3
"""Brute-force median-network checker (no cleverness).

Usage: check_network.py FILE
FILE format: first non-comment line "n=<N> out=<C>", then comparators "i j"
(i<j), one per line or whitespace separated. '#' starts a comment.
Checks ALL 2^n 0/1 inputs: output on channel C must equal the majority bit
(n odd: 1 iff at least (n+1)/2 ones). Prints PASS/FAIL and the failure count.
"""
import sys


def load(path):
    n = out = None
    comps = []
    for line in open(path):
        line = line.split('#')[0].strip()
        if not line:
            continue
        if line.startswith('n='):
            for tok in line.split():
                k, v = tok.split('=')
                if k == 'n':
                    n = int(v)
                if k == 'out':
                    out = int(v)
            continue
        nums = [int(t) for t in line.replace(',', ' ').replace('(', ' ').replace(')', ' ').split()]
        for a, b in zip(nums[0::2], nums[1::2]):
            comps.append((a, b))
    return n, out, comps


def run(n, comps, x):
    v = list(x)
    for i, j in comps:
        if v[i] > v[j]:
            v[i], v[j] = v[j], v[i]
    return v


def failures(n, out, comps):
    bad = 0
    for m in range(1 << n):
        x = [(m >> k) & 1 for k in range(n)]
        want = 1 if sum(x) >= (n + 1) // 2 else 0
        if run(n, comps, x)[out] != want:
            bad += 1
    return bad


if __name__ == '__main__':
    n, out, comps = load(sys.argv[1])
    assert all(0 <= i < j < n for i, j in comps), 'bad comparator'
    bad = failures(n, out, comps)
    print('n=%d out=%d comparators=%d failing_inputs=%d -> %s' %
          (n, out, len(comps), bad, 'PASS' if bad == 0 else 'FAIL'))
    sys.exit(0 if bad == 0 else 1)
