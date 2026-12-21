/* bad_terms.c -- implementation 1b: the same scan as bad_terms.py, in C, to reach k ~ 1e8.
 *
 *   cc -O2 -o bad_terms bad_terms.c && ./bad_terms P N
 *
 * Lists every k <= N with v_P(k*H_k) > 0 and the residue r (0 <= r < P^2) with
 *      1/(k*H_k) == r / P^2   (mod Z_P).
 * Arithmetic is modulo M = P^T, the largest power of P below 2^64 (products go through
 * unsigned __int128).  Hs = P^E * H_k (mod M) with P^E > N, kept exact by adding
 * P^(E-v_P(k)) * inverse(k / P^v_P(k)) mod M (extended Euclid).  Hs = P^w * u, u a unit,
 * known mod P^(T-w); we need u mod P^2, and the program aborts if T - w < 4.
 * Output format is identical to bad_terms.py:   BAD P k g r    and a final   DONE ... line.
 */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
typedef unsigned __int128 u128;
typedef __int128 i128;

static u64 inv_mod(u64 a, u64 m) {          /* a^{-1} mod m, gcd(a,m)=1 */
    i128 r0 = m, r1 = a % m, t0 = 0, t1 = 1;
    while (r1) {
        i128 q = r0 / r1, r2 = r0 - q * r1, t2 = t0 - q * t1;
        r0 = r1; r1 = r2; t0 = t1; t1 = t2;
    }
    if (r0 != 1) { fprintf(stderr, "not invertible\n"); exit(2); }
    if (t0 < 0) t0 += m;
    return (u64)t0;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s P N\n", argv[0]); return 1; }
    u64 p = strtoull(argv[1], 0, 10), N = strtoull(argv[2], 0, 10);
    int E = 1; u64 pE = p;
    while (pE <= N) { pE *= p; E++; }                       /* p^E > N */
    u64 pw[64]; pw[0] = 1; int T = 0;
    while ((u128)pw[T] * p < ((u128)1 << 64)) { pw[T + 1] = pw[T] * p; T++; }
    u64 M = pw[T];                                           /* p^T < 2^64 */
    if (T - E < 5) { fprintf(stderr, "T-E too small (T=%d E=%d)\n", T, E); return 3; }
    u64 p2 = p * p, Hs = 0, count = 0; int maxg = 0;
    for (u64 k = 1; k <= N; k++) {
        int e = 0; u64 kk = k;
        while (kk % p == 0) { kk /= p; e++; }
        u64 add = (u64)(((u128)pw[E - e] * inv_mod(kk, M)) % M);
        Hs = (u64)(((u128)Hs + add) % M);
        if (Hs == 0) { fprintf(stderr, "Hs = 0 at k=%llu\n", k); return 4; }
        int w = 0; u64 u = Hs;
        while (u % p == 0) { u /= p; w++; }
        if (T - w < 4) { fprintf(stderr, "precision exhausted at k=%llu\n", k); return 5; }
        int g = e + w - E;
        if (g > 0) {
            if (g > 2) { fprintf(stderr, "valuation -%d at k=%llu\n", g, k); return 6; }
            u64 unit = (u64)(((u128)(kk % p2) * (u % p2)) % p2);
            u64 r = (u64)(((u128)pw[2 - g] * inv_mod(unit, p2)) % p2);
            printf("BAD %llu %llu %d %llu\n", p, k, g, r);
            if (g > maxg) maxg = g;
            count++;
        }
    }
    printf("DONE %llu %llu %d %d %d %llu\n", p, N, E, T, maxg, count);
    return 0;
}
