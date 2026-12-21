#!/usr/bin/env python3
"""bad_terms.py  --  implementation 1 (Python, modular p-adic tracking).

Usage:  python3 bad_terms.py P N

For a prime P, list every k <= N with v_P(k*H_k) > 0 ("bad" k), i.e. every term
t_k = 1/(k*H_k) of NEGATIVE P-adic valuation, together with the residue r such that

        t_k  ==  r / P^2   (mod Z_P),      0 <= r < P^2.

Only bad terms change the fractional part of h2(n) = sum_{k<=n} t_k in Q_P/Z_P,
so these lines are all the data the coverage argument needs.

Method.  H_k is never formed as a fraction.  We keep Hs = P^E * H_k  (mod P^T),
with P^E > N, by adding P^(E - v_P(k)) * (k/P^v_P(k))^(-1) at each step; every such
inverse is exact mod P^T, so Hs is exact mod P^T.  Write Hs = P^w * u (u a unit).
Then H_k = u*P^(w-E) and  v_P(k*H_k) = v_P(k) + w - E.  The residue of the term
needs u only modulo P^g (g = v_P(k*H_k) <= 2), and the asserts below fail loudly
if the working precision A is ever too small for that.

Output (stdout): one line per bad k     BAD P k g r
                 final line             DONE P N E T maxg count
"""
import sys


def scan(p, N, A=45):
    E = 1
    while p ** E <= N:
        E += 1
    T = A + E
    mod = p ** T
    p2 = p * p
    Hs = 0
    out = []
    for k in range(1, N + 1):
        e, kk = 0, k
        while kk % p == 0:
            kk //= p
            e += 1
        Hs = (Hs + p ** (E - e) * pow(kk, -1, mod)) % mod
        assert Hs != 0, "H_k vanished mod p^T: precision exhausted"
        w, u = 0, Hs
        while u % p == 0:
            u //= p
            w += 1
        assert T - w >= 9, "precision exhausted"            # u is known mod p^(T-w); we use p^2
        g = e + w - E                                       # v_p(k * H_k)
        if g > 0:
            assert g <= 2, f"term of valuation -{g} at k={k}: outside the mod-p^2 format"
            unit = (kk * u) % p2                            # k*H_k = p^g * unit, unit mod p^2
            r = (p ** (2 - g) * pow(unit, -1, p2)) % p2     # p^2 * term mod p^2
            out.append((k, g, r))
    return out, E, T


if __name__ == "__main__":
    p, N = int(sys.argv[1]), int(sys.argv[2])
    terms, E, T = scan(p, N)
    for k, g, r in terms:
        print("BAD", p, k, g, r)
    print("DONE", p, N, E, T, max((g for _, g, _ in terms), default=0), len(terms))
