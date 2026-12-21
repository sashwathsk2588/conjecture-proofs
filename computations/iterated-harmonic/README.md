# Iterated harmonic numbers: small-prime coverage map (Dec 2026)

> **Update, 2026-12-20 (after this folder was written).** For `p = 5` and `p = 13` the law and the residues used here are now
> proved in Lean (`ConjectureProofs/IteratedHarmonic/PadicLaw.lean`, `Cert5.lean`, `Cert13.lean`). So for those two primes the silent
> ranges in section 2 are computed from a proved law, not extrapolated from a pattern. The ranges themselves are still not Lean
> statements: Lean proves that `h₂(n)` is not an integer when `p²` does not divide the number `st`, and does not state the
> converse. What is proved about the pair `{5, 13}` is that every `4 ≤ n < 4·5²¹⁵⁴` is settled by 5 or by 13
> (`Cover5and13.lean`, `HeadlineBig.lean`). Still only computed: that `n = 2, 3` are settled by neither, that both laws are silent
> at `4·5²¹⁵⁴`, and everything about `p = 17, 23, 41`.

`H_k` is the k-th harmonic number, `h2(n) = sum_{k<=n} 1/(k H_k)`. A prime `p` *settles* `n` when `v_p(h2(n)) < 0`; it is *silent* at `n` otherwise.
**Method (two lines).** Only "bad" `k` (`v_p(k H_k) > 0`) change `h2(n)` mod `Z_p`; we find every bad `k <= 10^8` by tracking `p^E H_k` modulo a power of `p` exactly, record each bad term as `r/p^2 mod Z_p`, and sum the residues mod `p^2`.
**Status.** The bad-term list and the residues are *computed* (limits below). Every silent range beyond the computed limit is an **extrapolation of a computed pattern, not a theorem**: it assumes the residues stay constant for all `a`, which is verified only for the `a` listed in table 1.

## 1. Residues (term at k equals r/p^2 mod Z_p), checked directly

| p | r(p-1) = A0 | r(p(p-1)) = alpha | r(p^2-1) = beta | constant alpha checked for a = | constant beta checked for a = | largest bad k found (scan to 10^8) |
|---|---|---|---|---|---|---|
| 5  | 3  | 13   | 15  | 1..10 (k=(p-1)p^a up to 39062500) | 0..9 | 46875000 |
| 13 | 141 | 167  | 143 | 1..6 | 0..5 | 62377224 |
| 17 | 5  | 209  | 85  | 1..5 | 0..4 | 24054048 |
| 23 | 129 | 336  | 322 | 1..4 | 0..3 | 6424176 |
| 41 | 53 | 1242 | 492 | 1..3 | 0..2 | 2824080 |

Valuations: the terms at `(p-1)p^a` have `v_p = -2`, at `(p^2-1)p^a` `v_p = -1`. In every scan the bad set is *exactly* `{(p-1)p^a} u {(p^2-1)p^a}` (nothing else up to 10^8). The exact (no-modular) method confirms every one of these values for `k <= 400000` (largest exact check: k = 375000 for p=5, 369096 for p=13), so `a` up to 7 (p=5), 4 (p=13), 3 (p=17, 23), 2 (p=41) by the exact method.

## 2. Predicted silent ranges `[start, end)` (extrapolation), n < 10^300

Silent means `h2(n)` is p-integral. All numbers exact; the complete lists are in `results.json` (`silent_below_1e300`) and `logs/predict_ranges.log`.

- p = 5 (35 ranges; first six): `[1,4)`, `[2500,3000)`, `[286102294921875000, 1192092895507812500)`, `[745058059692382812500, 894069671630859375000)`, `[85265128291212022304534912109375000, 355271367880050092935562133789062500)`, `[222044604925031308084726333618164062500, 266453525910037569701671600341796875000)`, ... (rest in the log)
- p = 13 (4 ranges): `[1,12)`, `[279577021469772, 301082946198216)`, then two ranges near 1.79e188 and 5.05e203:
  `[179411020694399983970180912350414450258674646396487352436577551570643150126097648137967812420563041372462524750141993329561709134690016806887015379780683670920603788761467797117723996573256, 2165747321239542663640041013372860149551143945786168754412971872531335169379321609665468592791082427996154763055285490906852060268758060025993257084495395741827288592906289836635382530062876)`
  and the last one in `results.json`.
- p = 17: `[1,16)`, `[778579070010669895696, 824377838834826948384)`
- p = 23: `[1,22)`, `[19972621565071915858948292349238, 20840996415727216548467783320944)`
- p = 41: `[1,40)`, `[1298417200617279998744779747281313420474038370889415604219646784040, 1330085912827457559689774375263784479509990526276962326273784510480)`

**Tests before trusting the extension** (all pass, `logs/predict_ranges.log`): predicted ranges equal the silent ranges from the actual bad terms up to 10^8 for all five primes, and equal the per-n direct coverage map up to 3*10^6 (p=5: `[2,3]` and `[2500,2999]`; p=13: `[2,11]` only, i.e. no silent range in `[12, 3*10^6]`; p=17, 23, 41: `[2,p-2]` only).

## 3. n >= 2 settled by none of the primes in the set

| set | below 10^300 | first n >= 4 settled by none |
|---|---|---|
| {5, 13} | exactly `[2, 4)`, i.e. n = 2, 3 | **none below 10^300** (no silent range of 5 meets one of 13) |
| {5, 13, 17} | exactly `[2, 4)` | **none below 10^300** |

Beyond the requested bound (same extrapolation, exact integers in `results_unsettled_e4000.json`): the first n >= 4 unsettled by {5,13} is about 1.52563e1506 (1507 digits); by {5,13,17} about 1.53359e3201 (3202 digits). Direct check: n <= 3*10^6 has only n = 2, 3 unsettled by {5,13}, {5,13,17} and {5,7}; p = 3,5,7 together settle every n in [2, 3*10^6] (`logs/coverage_direct.log`). The first 5-and-13 overlap is therefore far beyond anything the computation reaches, and relies on the extrapolation holding for roughly 1350 powers of 13 and 2150 of 5 (against 6 and 10 checked directly).

## 4. Agreement of independent implementations (`logs/compare_implementations.log`: ALL AGREE)

Python modular (`bad_terms.py`, k <= 3*10^6), C (`bad_terms.c`, k <= 10^8), exact rationals with no modular tracking (`exact_residues.py`: all k <= 20000 by reduced fractions, targeted k up to 375000 by binary splitting, exact h2(n) for n <= 300), per-n direct map (`coverage_direct.py`, n <= 3*10^6), and a closed-form re-derivation of the ranges using residues from the exact log. 49 + 29 + 43 values compared, zero disagreements. Exact h2 only reached n = 300 (exact h2 to 4000 was too slow), so the range `[2500,3000)` of p=5 is confirmed by the modular scans, not by exact h2.

## 5. Reproduce

```
cc -O2 -o bad_terms bad_terms.c && for p in 5 13 17 23 41; do ./bad_terms $p 100000000 > logs/bad_terms_c_p$p.log; done
for p in 5 13 17 23 41; do python3 -I bad_terms.py $p 3000000 > logs/bad_terms_py_p$p.log; done
python3 -I coverage_direct.py 3000000 > logs/coverage_direct.log
python3 -I exact_residues.py 20000 400000 0 > logs/exact_residues.log      # slow: about 40 minutes (binary splitting); the saved log was stopped during its exact-h2 part
python3 -I exact_residues.py 0 0 300 > logs/exact_h2.log
python3 -I predict_ranges.py > logs/predict_ranges.log                      # also: predict_ranges.py 4000
python3 -I compare_implementations.py > logs/compare_implementations.log
```
Literature: see `LITERATURE.md` (nothing found that states a p-adic law or an unconditional result).
