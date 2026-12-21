#!/usr/bin/env python3
"""predict_ranges.py  --  residue tables, predicted silent ranges below 10^300, unsettled sets.

Usage:  python3 predict_ranges.py [EXP]    (reads ./logs; default EXP=300 writes results.json and prints the
        full report; another EXP only re-runs the unsettled-set search below 10^EXP, quietly)

Inputs (all produced by the scanners, nothing typed in by hand):
  logs/bad_terms_c_p{p}.log     every bad k <= 10^8 with its residue r  (term == r/p^2 mod Z_p)
  logs/coverage_direct.log      per-n direct coverage for n <= 3*10^6   (SILENT lines)

What is computed, in order
  1. PATTERN.  For each p the bad set must equal {(p-1)p^a : a>=0} u {(p^2-1)p^a : a>=0} (below 10^8)
     and the residue at (p-1)p^a must be one constant alpha for all a >= 1, the residue at
     (p^2-1)p^a one constant beta for all a >= 0.  A0 = residue at p-1 (a = 0, differs).
  2. EXTRAPOLATION (not a theorem).  Assume the pattern continues for all a.  Then the bad terms in
     increasing k are  p-1 (A0), p(p-1) (alpha), p^2-1 (beta), p^2(p-1) (alpha), p(p^2-1) (beta), ...
     and S_m = (A0 + alpha + beta + ...) mod p^2 after the m-th event.  p is "silent" (v_p(h2(n)) >= 0)
     exactly on [pos_m, pos_{m+1}) when S_m == 0, and on [1, p-1) before the first event.
  3. TEST.  The prediction is compared, range for range, with (a) the silent ranges computed
     from the actual bad terms up to 10^8, and (b) the per-n direct coverage up to 3*10^6.
  4. UNSETTLED SETS.  For {5,13} and {5,13,17}: the intersection of the silent sets over [2, 10^300).
"""
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LOGS = HERE / "logs"
PRIMES = (5, 13, 17, 23, 41)
sys.set_int_max_str_digits(0)
EXP = int(sys.argv[1]) if len(sys.argv) > 1 else 300
LIMIT = 10 ** EXP          # default 10^300; a larger exponent only extends the unsettled-set search
VERBOSE = (EXP == 300)


def load_scan(p):
    terms, done = [], None
    for line in (LOGS / f"bad_terms_c_p{p}.log").read_text().splitlines():
        f = line.split()
        if f[0] == "BAD":
            assert int(f[1]) == p
            terms.append((int(f[2]), int(f[3]), int(f[4])))
        elif f[0] == "DONE":
            done = int(f[2])
    assert done is not None, f"scan log for p={p} has no DONE line (incomplete)"
    return terms, done


def pattern(p, terms, N):
    ks = [k for k, _, _ in terms]
    A = [(p - 1) * p ** a for a in range(200) if (p - 1) * p ** a <= N]
    B = [(p * p - 1) * p ** a for a in range(200) if (p * p - 1) * p ** a <= N]
    assert ks == sorted(A + B), f"p={p}: bad set differs from the pattern"
    res = {k: (g, r) for k, g, r in terms}
    A0 = res[A[0]]
    alphas = {res[k] for k in A[1:]}
    betas = {res[k] for k in B}
    assert len(alphas) == 1 and len(betas) == 1, f"p={p}: residues not constant"
    (ga, alpha), (gb, beta) = alphas.pop(), betas.pop()
    return dict(A0=A0[1], gA0=A0[0], alpha=alpha, galpha=ga, beta=beta, gbeta=gb,
                n_alpha=len(A) - 1, n_beta=len(B), max_a_alpha=len(A) - 1, max_a_beta=len(B) - 1,
                k_alpha_max=A[-1], k_beta_max=B[-1], nbad=len(ks))


def events(p, pat, limit):
    """(position, residue) of the bad terms in increasing k, positions < limit (plus one more)."""
    out = [(p - 1, pat["A0"])]
    a = 1
    while True:
        for pos, r in (((p - 1) * p ** a, pat["alpha"]), ((p * p - 1) * p ** (a - 1), pat["beta"])):
            out.append((pos, r))
        a += 1
        if out[-2][0] >= limit:
            break
    return out


def silent_from_events(p, ev, limit):
    """Half-open silent ranges [s, e) (s < limit), including the initial [1, p-1)."""
    res = [(1, p - 1)]
    S = 0
    for i, (pos, r) in enumerate(ev[:-1]):
        S = (S + r) % (p * p)
        if pos >= limit:
            break
        if S == 0:
            res.append((pos, ev[i + 1][0]))
    return res


def intersect(X, Y):
    out, i, j = [], 0, 0
    while i < len(X) and j < len(Y):
        s, e = max(X[i][0], Y[j][0]), min(X[i][1], Y[j][1])
        if s < e:
            out.append((s, e))
        if X[i][1] < Y[j][1]:
            i += 1
        else:
            j += 1
    return out


def clip(R, lo, hi):
    """clip half-open ranges to [lo, hi)"""
    return [(max(s, lo), min(e, hi)) for s, e in R if max(s, lo) < min(e, hi)]


def show(x):
    """exact integer in the 10^300 report; abbreviated (leading digits + size) in the quiet larger-limit runs"""
    s = str(x)
    return s if VERBOSE or len(s) <= 40 else f"{s[:12]}... ({len(s)} digits, ~{s[0]}.{s[1:6]}e{len(s) - 1})"


def main():
    results, silent_pred = {}, {}
    print("== 1. residue tables from the direct scans (bad_terms_c_p*.log) ==")
    print("p | scan limit | #bad k | A0 = r(p-1) | alpha = r(p(p-1)) | beta = r(p^2-1) | v of (A0,alpha,beta) terms | "
          "alpha constant for a=1..amax | beta constant for a=0..bmax | largest k tested")
    for p in PRIMES:
        terms, N = load_scan(p)
        pat = pattern(p, terms, N)
        silent_pred[p] = silent_from_events(p, events(p, pat, LIMIT), LIMIT)
        results[p] = dict(pat, scan_limit=N, silent_below_1e300=[[str(s), str(e)] for s, e in silent_pred[p]])
        print(f"{p} | {N} | {pat['nbad']} | {pat['A0']} | {pat['alpha']} | {pat['beta']} | "
              f"-{pat['gA0']},-{pat['galpha']},-{pat['gbeta']} | a=1..{pat['max_a_alpha']} | a=0..{pat['max_a_beta']} | "
              f"{max(pat['k_alpha_max'], pat['k_beta_max'])}")

    print("\n== 3a. test: prediction vs silent ranges from the actual bad terms (k <= scan limit) ==")
    for p in PRIMES:
        terms, N = load_scan(p)
        S, ks = 0, [k for k, _, _ in terms]
        direct = [(1, p - 1)]
        for i, (k, g, r) in enumerate(terms):
            S = (S + r) % (p * p)
            if S == 0:
                nxt = ks[i + 1] if i + 1 < len(ks) else N + 1
                direct.append((k, nxt))
        pred = [(s, min(e, N + 1)) for s, e in silent_pred[p] if s <= N]
        ok = [(s, min(e, N + 1)) for s, e in direct] == pred
        print(f"p={p}: direct silent ranges (n<={N}): {[(s, e) for s, e in direct]}  prediction agrees: {ok}")
        assert ok, f"MISMATCH for p={p}"
        results[p]["silent_direct_check_limit"] = N

    print("\n== 3b. test: prediction vs per-n direct coverage (coverage_direct.log, n <= 3e6) ==")
    cov_log = LOGS / "coverage_direct.log"
    if cov_log.exists():
        direct = {}
        for line in cov_log.read_text().splitlines():
            f = line.split()
            if f and f[0] == "SILENT":
                direct.setdefault(int(f[1]), []).append((int(f[2]), int(f[3]) + 1))
        Ncov = 3_000_000
        for p in PRIMES:
            pred = clip(silent_pred[p], 2, Ncov + 1)
            ok = direct.get(p, []) == pred
            print(f"p={p}: direct SILENT runs in [2,{Ncov}]: {[(a, b - 1) for a, b in direct.get(p, [])]}  prediction agrees: {ok}")
            assert ok, f"MISMATCH vs coverage_direct for p={p}"
    else:
        print("coverage_direct.log not found: step skipped")

    print("\n== 2. predicted silent ranges [start, end), n < 10^300 (extrapolation, NOT a theorem) ==")
    for p in PRIMES:
        R = silent_pred[p]
        print(f"p={p}: {len(R)} ranges (first is the trivial [1, p-1))")
        if VERBOSE:
            for s, e in R:
                print(f"   [{s}, {e})")

    print("\n== 4. n in [2, 10^EXP) settled by none of the primes in the set (limit 10^%d) ==" % EXP)
    dom = [(2, LIMIT)]
    for combo in ((5, 13), (5, 13, 17)):
        U = dom
        for p in combo:
            U = intersect(U, clip(silent_pred[p], 2, LIMIT))
        first4 = next(((max(s, 4)) for s, e in U if e > 4), None)
        print(f"set {sorted(combo)}: {len(U)} unsettled ranges, as half-open [start, end); first n >= 4 unsettled = {show(first4) if first4 is not None else None}")
        for s, e in U[:40]:
            print(f"   [{show(s)}, {show(e)})" + (f"   <- clipped at 10^{EXP}" if e == LIMIT else ""))
        results["unsettled_" + "_".join(map(str, combo))] = dict(
            ranges=[[str(s), str(e)] for s, e in U], first_n_ge_4=str(first4),
            clipped_at_1e300=bool(U and U[-1][1] == LIMIT))

    # first n at which both 5 and 13 are silent, for the Lean task: the first n >= 4 unsettled by {5,13}
    out = "results.json" if VERBOSE else f"results_unsettled_e{EXP}.json"
    if not VERBOSE:
        results = {k: v for k, v in results.items() if str(k).startswith("unsettled")}
    (HERE / out).write_text(json.dumps(results, indent=1, default=str))
    print(f"\nwrote {out}")


if __name__ == "__main__":
    sys.exit(main())
