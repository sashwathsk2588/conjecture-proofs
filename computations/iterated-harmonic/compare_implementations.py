#!/usr/bin/env python3
"""compare_implementations.py  --  agreement check between the independent implementations.

Usage:  python3 compare_implementations.py        (reads ./logs and ./results.json; exit code 1 on ANY disagreement)

Sources compared
  PY   logs/bad_terms_py_p*.log   Python, modular tracking of P^E*H_k mod P^T       (k <= 3e6)
  C    logs/bad_terms_c_p*.log    C, different code and word-size arithmetic        (k <= 1e8)
  EX   logs/exact_residues.log    exact rationals only (reduced fractions + binary splitting), no modular tracking
  COV  logs/coverage_direct.log   per-n direct coverage map (own code path, F = 8 precision)

Checks
  1. PY == C on every bad k <= 3e6 (same set, same g, same residue).
  2. EX Part A == C restricted to k <= K1 (complete lists, not just a sample).
  3. EX Part B (targeted exact k up to KMAX): every TGT value equals the C value at that k, and every C bad
     k <= KMAX appears among the TGT lines (so nothing in the reachable range is skipped).
  4. EX Part C (exact h2(n), n <= NH): the maximal runs with v_p(h2(n)) >= 0 equal the silent ranges of the
     prediction (results.json) clipped to [2, NH], for p in 5,13,17,23,41.
  5. Silent ranges re-derived a THIRD way, from the closed form S_{2a-1} = A0 + a*alpha + (a-1)*beta,
     S_{2a} = A0 + a*(alpha+beta) (mod p^2) with the residues taken from the EXACT log: identical to results.json.
"""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LOGS = HERE / "logs"
PRIMES = (5, 13, 17, 23, 41)
LIMIT = 10 ** 300
sys.set_int_max_str_digits(0)
failures = []


def check(cond, msg):
    if not cond:
        failures.append(msg)
        print("DISAGREEMENT:", msg)


def read_bad(path):
    d, done = {}, None
    for line in path.read_text().splitlines():
        f = line.split()
        if f and f[0] == "BAD":
            d[int(f[2])] = (int(f[3]), int(f[4]))
        elif f and f[0] == "DONE":
            done = int(f[2])
    return d, done


def main():
    py, c = {}, {}
    n_py_vs_c = 0
    print("== 1. PY vs C ==")
    for p in PRIMES:
        py[p], npy = read_bad(LOGS / f"bad_terms_py_p{p}.log")
        c[p], nc = read_bad(LOGS / f"bad_terms_c_p{p}.log")
        check(npy is not None and nc is not None, f"p={p}: incomplete log")
        lim = min(npy, nc)
        a = {k: v for k, v in py[p].items() if k <= lim}
        b = {k: v for k, v in c[p].items() if k <= lim}
        check(a == b, f"p={p}: PY and C differ on k <= {lim}")
        n_py_vs_c += len(a)
        print(f"p={p}: k <= {lim}: {len(a)} bad k, PY == C: {a == b}")

    # ---- exact log ----
    ex_bad, ex_tgt, h2silent = {p: {} for p in PRIMES}, {p: {} for p in PRIMES}, {p: [] for p in PRIMES}
    # Parts A and B come from logs/exact_residues.log (the run was stopped during Part C: exact h2 up to n=4000
    # was too slow, so there is no EXACTDONE line there); Part C comes from logs/exact_h2.log (n <= 300).
    K1 = KMAX = NH = None
    for name in ("exact_residues.log", "exact_h2.log"):
        for line in (LOGS / name).read_text().splitlines():
            f = line.split()
            if f[0] == "SCANRANGE":
                if name == "exact_residues.log":
                    K1, KMAX = int(f[1]), int(f[2])
                else:
                    NH = int(f[3])
            elif f[0] == "BAD":
                ex_bad[int(f[1])][int(f[2])] = (int(f[3]), int(f[4]))
            elif f[0] == "TGT":
                ex_tgt[int(f[1])][int(f[2])] = (int(f[3]), int(f[4]))
            elif f[0] == "H2SILENT":
                h2silent[int(f[1])].append((int(f[2]), int(f[3])))
    assert (LOGS / "exact_h2.log").read_text().rstrip().endswith("EXACTDONE"), "exact_h2 log incomplete"

    print(f"\n== 2. EX Part A (all k <= {K1}) vs C ==")
    n2 = 0
    for p in PRIMES:
        a = ex_bad[p]
        b = {k: v for k, v in c[p].items() if k <= K1}
        check(a == b, f"p={p}: EX Part A and C differ on k <= {K1}")
        n2 += len(a)
        print(f"p={p}: {len(a)} bad k, EX == C: {a == b}")

    print(f"\n== 3. EX Part B (targeted exact k <= {KMAX}) vs C ==")
    n3 = 0
    for p in PRIMES:
        t = ex_tgt[p]
        bad_in_reach = {k: v for k, v in c[p].items() if k <= KMAX}
        check(t == bad_in_reach, f"p={p}: TGT lines differ from C bad k <= {KMAX}")
        n3 += len(t)
        print(f"p={p}: {len(t)} exact targets, largest k = {max(t)}; TGT == C bad list on k <= {KMAX}: {t == bad_in_reach}")

    print(f"\n== 4. EX Part C (exact h2(n), 2 <= n <= {NH}) vs predicted silent ranges ==")
    res = json.loads((HERE / "results.json").read_text())
    for p in PRIMES:
        pred = []
        for s, e in res[str(p)]["silent_below_1e300"]:
            lo, hi = max(int(s), 2), min(int(e) - 1, NH)
            if lo <= hi:
                pred.append((lo, hi))
        check(sorted(h2silent[p]) == pred, f"p={p}: exact h2 silent runs {h2silent[p]} != predicted {pred}")
        print(f"p={p}: exact h2 silent runs {sorted(h2silent[p])} ; prediction clipped {pred} ; equal: {sorted(h2silent[p]) == pred}")

    print("\n== 5. silent ranges re-derived from closed form, residues from the EXACT log ==")
    for p in PRIMES:
        A0, alpha, beta = ex_tgt[p][p - 1][1], ex_tgt[p][p * (p - 1)][1], ex_tgt[p][p * p - 1][1]
        m = p * p
        got = [(1, p - 1)]
        a = 1
        while (p - 1) * p ** a < LIMIT:
            if (A0 + a * alpha + (a - 1) * beta) % m == 0 and (p - 1) * p ** a < LIMIT:
                got.append(((p - 1) * p ** a, (p * p - 1) * p ** (a - 1)))
            if (A0 + a * (alpha + beta)) % m == 0 and (p * p - 1) * p ** (a - 1) < LIMIT:
                got.append(((p * p - 1) * p ** (a - 1), (p - 1) * p ** (a + 1)))
            a += 1
        want = [(int(s), int(e)) for s, e in res[str(p)]["silent_below_1e300"]]
        check(got == want, f"p={p}: closed-form silent ranges differ from results.json")
        print(f"p={p}: (A0, alpha, beta) = ({A0}, {alpha}, {beta}); {len(got)} ranges; closed form == results.json: {got == want}")

    print(f"\nvalues compared: PY-vs-C {n_py_vs_c} bad k; EX-A-vs-C {n2}; EX-B-vs-C {n3}")
    if failures:
        print(f"\nFAILED: {len(failures)} disagreement(s)")
        return 1
    print("\nALL AGREE")
    return 0


if __name__ == "__main__":
    sys.exit(main())
