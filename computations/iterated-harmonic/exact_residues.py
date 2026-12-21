#!/usr/bin/env python3
"""exact_residues.py  --  implementation 2: exact rational arithmetic, no modular tracking.

Usage:  python3 exact_residues.py K1 KMAX NH

Shares NO code and NO method with bad_terms.py / bad_terms.c (which keep P^E * H_k mod P^T).
Here every quantity is an exact integer ratio:

  Part A (full scan, k <= K1): H_k = a/b is kept as an exact reduced fraction, updated by
      a/b + 1/k.  The term is t_k = b/(k*a).  For each prime p in PRIMES we read v_p(t_k)
      off the exact integers, and for every k with v_p(t_k) < 0 we output the residue
      r = p^2 * t_k mod p^2, computed from the exact unit parts of b and k*a.

  Part B (targeted k, k <= KMAX): for k = p-1, (p-1)p^a, (p^2-1)p^a we compute H_k exactly by
      binary splitting (sum of 1/i over [1,k] as an unreduced fraction N/D, no gcds), then
      the same exact valuation/residue.  This reaches k ~ 10^5..10^6, far beyond Part A.

  Part C (exact h2, n <= NH): h2(n) = sum_{k<=n} t_k as an exact reduced fraction; for each p
      print the maximal runs of n in [2, NH] with v_p(h2(n)) >= 0 (p does not settle n).
      This checks the coverage statements with no p-adic bookkeeping at all.

Output lines:  BAD p k g r        all bad k <= K1                (complete for k <= K1)
               TGT p k g r        targeted k from Part B         (g may be 0 or negative of "bad": see below)
               H2SILENT p lo hi   maximal run, v_p(h2(n)) >= 0 for lo <= n <= hi, n in [2, NH]
               SCANRANGE K1 KMAX NH
In a TGT line g = v_p(k*H_k) (a TGT with g <= 0 would mean the target is NOT a bad term).
Only the Python standard library is used.
"""
import sys
from math import gcd

PRIMES = (5, 13, 17, 23, 41)


def vp(n, p):
    """p-adic valuation of a nonzero integer."""
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def strip(n, p):
    while n % p == 0:
        n //= p
    return n


def residue(num, den, p):
    """For the exact rational num/den (nonzero), return (v, r): v = v_p, and r = p^2 * (num/den)
    mod p^2 when v >= -2 (r = 0 if v >= 0 ... meaning integral part, not a residue)."""
    v = vp(num, p) - vp(den, p)
    if v >= 0:
        return v, 0
    assert v >= -2, f"valuation {v} outside the mod-p^2 format"
    nu, du = strip(num, p) % (p * p), strip(den, p) % (p * p)
    return v, (nu * pow(du, -1, p * p) * p ** (2 + v)) % (p * p)


def harmonic_split(lo, hi):
    """Unreduced N/D = sum_{i=lo}^{hi-1} 1/i by binary splitting."""
    if hi - lo == 1:
        return 1, lo
    mid = (lo + hi) // 2
    n1, d1 = harmonic_split(lo, mid)
    n2, d2 = harmonic_split(mid, hi)
    return n1 * d2 + n2 * d1, d1 * d2


def main():
    K1, KMAX, NH = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    print("SCANRANGE", K1, KMAX, NH)

    # ---- Part A: exact reduced H_k = a/b; terms b/(k a) ----
    a, b = 0, 1
    for k in range(1, K1 + 1):
        a, b = a * k + b, b * k
        gg = gcd(a, b)
        a //= gg
        b //= gg
        ka = k * a
        for p in PRIMES:
            if (ka % p == 0):                     # cheap pre-test: v_p(k a) > 0 needed for a bad k
                v, r = residue(b, ka, p)
                if v < 0:
                    print("BAD", p, k, -v, r)

    # ---- Part B: binary splitting at the targeted k ----
    targets = []
    for p in PRIMES:
        ks = {p - 1}
        for base in (p - 1, p * p - 1):
            kk = base
            while kk <= KMAX:
                ks.add(kk)
                kk *= p
        for k in sorted(ks):
            if k <= KMAX:
                targets.append((k, p))
    targets.sort()
    for k, p in targets:
        N, D = harmonic_split(1, k + 1)           # H_k = N/D exactly
        v, r = residue(D, k * N, p)               # t_k = D/(k N)
        print("TGT", p, k, -v, r)
        sys.stdout.flush()

    # ---- Part C: exact h2(n) ----
    ha, hb = 0, 1                                 # H_k
    sa, sb = 0, 1                                 # h2
    silent = {p: [] for p in PRIMES}              # runs
    cur = {p: None for p in PRIMES}
    for n in range(1, NH + 1):
        ha, hb = ha * n + hb, hb * n
        gg = gcd(ha, hb)
        ha //= gg
        hb //= gg
        # t_n = hb / (n ha)
        tn_a, tn_b = hb, n * ha
        sa, sb = sa * tn_b + tn_a * sb, sb * tn_b
        gg = gcd(sa, sb)
        sa //= gg
        sb //= gg
        if n >= 2:
            for p in PRIMES:
                integral = (sb % p != 0)          # exact reduced fraction: p-integral iff p does not divide denominator
                if integral and cur[p] is None:
                    cur[p] = n
                if not integral and cur[p] is not None:
                    silent[p].append((cur[p], n - 1))
                    cur[p] = None
    for p in PRIMES:
        if cur[p] is not None:
            silent[p].append((cur[p], NH))
        for lo, hi in silent[p]:
            print("H2SILENT", p, lo, hi)
    print("EXACTDONE")


if __name__ == "__main__":
    main()
