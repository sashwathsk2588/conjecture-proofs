#!/usr/bin/env python3
"""coverage_direct.py  --  per-n coverage map, computed directly (port of the spike coverage.py).

Usage:  python3 coverage_direct.py N

For each prime p, decide for EVERY n in [2, N] whether p "settles" n, i.e. v_p(h2(n)) < 0,
where h2(n) = sum_{k<=n} 1/(k*H_k).  h2(n) mod Z_p depends only on the bad terms
(v_p(k*H_k) > 0), so we keep S_n = p^F * (sum of bad terms with k <= n) mod p^F and say
"p settles n" iff S_n != 0.  H_k is tracked as P^E*H_k mod P^T exactly as in bad_terms.py;
precision is asserted at every step.  No pattern or extrapolation is used: this is a plain
per-n loop, which is what the predicted silent ranges in predict_ranges.py are tested against.

Output lines:
  BADCOUNT p count maxg
  SILENT p lo hi          maximal run of n in [2, N] that p does NOT settle
  UNSETTLED combo lo hi   maximal run of n in [2, N] that NO prime of the combo settles
  FIRST combo n           smallest n >= 4 in [2, N] settled by none (or NONE)
"""
import sys

PRIMES = (3, 5, 7, 11, 13, 17, 23, 41)
COMBOS = ((3, 5, 7), (5, 7), (5, 13), (5, 13, 17), (3, 5, 7, 11, 13))


def run(p, N, A=45, F=8):
    E = 1
    while p ** E <= N:
        E += 1
    T = A + E
    mod = p ** T
    pF = p ** F
    Hs = 0
    S = 0
    cov = bytearray(N + 1)
    nbad, maxg = 0, 0
    for k in range(1, N + 1):
        e, kk = 0, k
        while kk % p == 0:
            kk //= p
            e += 1
        Hs = (Hs + p ** (E - e) * pow(kk, -1, mod)) % mod
        assert Hs != 0
        w, u = 0, Hs
        while u % p == 0:
            u //= p
            w += 1
        assert w < A - F - 2, "precision exhausted"
        g = e + w - E                                   # v_p(k H_k)
        if g > 0:
            assert g <= F
            unit = (kk * u) % (p ** (T - w))
            S = (S + p ** (F - g) * pow(unit, -1, pF)) % pF   # p^F * term, summed mod p^F
            nbad += 1
            maxg = max(maxg, g)
        cov[k] = 1 if S != 0 else 0
    return cov, nbad, maxg


def runs(flags, lo, hi, want):
    """maximal runs [a, b] within [lo, hi] where flags(n) == want"""
    out, start = [], None
    for n in range(lo, hi + 1):
        if (flags(n) == want) and start is None:
            start = n
        if (flags(n) != want) and start is not None:
            out.append((start, n - 1))
            start = None
    if start is not None:
        out.append((start, hi))
    return out


if __name__ == "__main__":
    N = int(sys.argv[1])
    cov = {}
    for p in PRIMES:
        cov[p], nbad, maxg = run(p, N)
        print("BADCOUNT", p, nbad, maxg)
        for lo, hi in runs(lambda n: cov[p][n], 2, N, 0):
            print("SILENT", p, lo, hi)
        sys.stdout.flush()
    for combo in COMBOS:
        name = ",".join(map(str, combo))
        none = lambda n: 0 if any(cov[p][n] for p in combo) else 1   # 1 = settled by none
        for lo, hi in runs(none, 2, N, 1):
            print("UNSETTLED", name, lo, hi)
        first = next((n for n in range(4, N + 1) if none(n)), None)
        print("FIRST", name, first if first is not None else "NONE")
