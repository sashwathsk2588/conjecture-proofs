# A 31-comparator median network on 13 inputs: search record

**Result: NOT FOUND.** No 31-comparator median network was found. This is evidence
about particular search methods, not a proof that none exists.

## Definition and known values

A comparator (i, j), i < j, puts the smaller value on channel i and the larger on
channel j. A median network on n = 13 channels is a comparator sequence with a
fixed output channel c that carries the 7th smallest value on every input.

- arXiv:2612.27521, Section 2 (read online, not checked line by line): for odd n = 2m+1 a
  median network puts the median on a fixed line. This matches the definition used
  here. Its Theorem 3 reports that 13 inputs need at least 31 comparators and that
  the best known network has 32. That lower bound was not re-checked here, and the
  paper does not cite a specific source for the 32-comparator network.
- The 32-comparator network comes from the public median-network page
  (https://bertdobbelaere.github.io/median_networks.html); the copy is in
  `net13_32_published.txt`. The page marks output rows in colour, which the text
  fetch loses. Channel 6 is the only output channel that passes the brute-force
  check.
- Sizes used as sanity checks: 7 (n = 5), 13 (n = 7), 19 (n = 9).

## Reduction to 3432 inputs

*0/1 inputs suffice.* Comparators commute with every non-decreasing map f:
min(f(a), f(b)) = f(min(a, b)), and the same for max. So applying the threshold
map "1 if value >= t" before or after the network gives the same result. Hence
channel c carries the median of an arbitrary input exactly when, for every t, it
outputs the majority bit on the thresholded input. So the network is correct if
and only if on every 0/1 input it outputs 1 when there are at least 7 ones and 0
when there are at most 6.

*Weights 6 and 7 suffice.* The network is monotone. An input with at least 7 ones
dominates one with exactly 7, so if every weight-7 input gives 1, so does it. An
input with at most 6 ones is dominated by one with exactly 6, so it gives 0.
That leaves C(13,6) + C(13,7) = 1716 + 1716 = 3432 inputs.

## Files

| File | Purpose |
|---|---|
| `check_network.py` | brute force over all 2^n inputs: `python3 check_network.py FILE` |
| `net13_32_published.txt` | known 32-comparator network (PASS) |
| `best_network.txt` | best 31-comparator candidate (FAIL on 6 inputs) |
| `sa.cpp` | first simulated annealing |
| `sa3.cpp` | second local search: incremental evaluation, more moves, optional weights |
| `sat_cegar.py` | SAT with counterexample-guided input growth |
| `sat_lns.py` | exact SAT completion of partly fixed networks |
| `logs/` | run logs and the 32-comparator networks re-found from random starts |

Build with `clang++ -O3 -march=native -o sa3 sa3.cpp` (likewise `sa.cpp`).

## Methods and outcomes

Run on a shared machine, at most 4 search threads. "Evaluations" counts candidate
networks tried. The cost is the number of failing inputs among the 3432.

### 1. First simulated annealing (`sa.cpp`)

Moves: replace a comparator, change one end, swap neighbours, change the output
channel. Geometric cooling, restarts of 20 to 80 s.

Small n (45 s each): found 7 for n = 5 and 13 for n = 7; did not beat either
(best failures with one comparator fewer: 2 and 1). For n = 9 it did **not**
re-find 19 (best 6), though an 18-comparator run reached 2.

| n = 13 run | setting | outcome |
|---|---|---|
| m = 32, 3 seeds, random start | T 2.0 to 0.3, 600 s limit | found all 3 (203 s, 271 s, 273 s) |
| m = 31, seeds 21-23, random | T 2.0 to 0.3, 5400 s, about 7.6e9 evaluations each | best 10 |
| m = 31, seed 24, random | same, stopped after about 13 min | best 10 |
| m = 31, seed 31, from the published network minus one | T 0.8 to 0.2, 2400 s, 3.6e9 | best 10 |
| m = 31, seed 41, random | T 1.2 to 0.35, 2400 s, 2.3e9 | best 10 |

The repeated floor of 10 was a limit of this method, not of the problem: method 2
went lower. (Seed 41 used the same source with more networks printed.)

### 2. Second local search (`sa3.cpp`)

Additional moves: delete and reinsert, move a comparator, exchange two channel
names over a window. Only the part of the network after a change is re-evaluated.
The weighted variant raises the weight of inputs that keep failing.

Small n: found 7, 13 and 19 for n = 5, 7, 9 (each within seconds); with one
comparator fewer, 45 s each, best failures were 2, 1 and 2.

| n = 13 run | outcome |
|---|---|
| m = 32, unweighted, random start | found at 383 s |
| m = 32, weighted, random start | found at 398 s |
| m = 31, unweighted, seed 61, 4800 s, 4.0e9 evaluations | best **6** (at 403 s) |
| m = 31, weighted, seed 62, 4800 s, 4.1e9 evaluations | best **6** (at 788 s) |

The two 6-failure networks are different. No run went below 6.

### 3. SAT from scratch (`sat_cegar.py`, CaDiCaL)

Re-found 7 (n = 5) and 13 (n = 7), and proved 6 impossible for n = 5. It did
not decide m = 12 for n = 7 within 300 s, so it was not run at n = 13.

### 4. SAT completion of partly fixed networks (`sat_lns.py`)

Some slots are fixed comparators, the rest and the output channel are free. The
fixed prefix is simulated, dominated states are dropped (safe because the rest is
monotone), and the free part is solved over all remaining states.

**Neighbourhoods** (70 min, no symmetry breaking). Base networks: 32-comparator
networks with one comparator deleted, and 31-comparator near misses. 5 to 8 slots
freed, all at position 9 or later, 60 s per problem.

| free slots | UNSAT | timed out | SAT |
|---|---|---|---|
| 5 | 30 | 0 | 0 |
| 6 | 223 | 0 | 0 |
| 7 | 165 | 13 | 0 |
| 8 | 12 | 6 | 0 |

**Prefix then free suffix** (65 min). Prefixes came from a beam search (width 8,
16 or 32) minimising the number of distinct states. 120 s per problem.

| prefix length | free comparators | UNSAT | timed out |
|---|---|---|---|
| 20 | 11 | 0 | 13 |
| 21 | 10 | 2 | 14 |
| 22 | 9 | 8 | 0 |
| 23 | 8 | 16 | 0 |

Assumptions in prefix mode, both justified for any completion: delete suffix
comparators with no path to the output, pad with copies of the last one and
reorder commuting neighbours; then (S1) adjacent disjoint comparators are in
pair-index order and (S2) the last comparator touches the output. So each UNSAT
says only that **that particular prefix** (or template) has no completion. The
prefixes are a tiny, heuristically chosen sample. Three earlier prefix problems
without S1/S2 timed out and are not counted. Solver UNSAT answers were not
certified with proofs.

## Best network found

See `best_network.txt`: 31 comparators, output channel 6, wrong on 6 of 8192
inputs (four of weight 6, two of weight 7). For comparison, deleting any one
comparator from the published network leaves at least 40 failures on channel 6.

## Is 31 achievable?

Unknown. My guess, with low confidence, is that the minimum is 32: both searches
find 32-comparator networks from random starts within minutes, while far longer
runs at 31 stopped at 6 failures. Against reading much into that: the first
search's floor of 10 was broken by a better one, all runs together cover a
negligible part of the space, and local search can miss isolated solutions.
