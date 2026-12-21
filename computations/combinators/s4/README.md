# S4 termination experiment  (X x y z w v -> z (x w v) (y w v))

**Settled since this was written:** `S4` is not terminating. The written proof is `fresh/PROOF.md`, the audit is
`audit/AUDIT.md`, and the Lean theorem is `S4_not_terminating` in `ConjectureProofs/Combinators/S4/Main.lean`. What follows
is the search that came first and found nothing; it is kept as the record of what a search alone could and could not show.

Result of the search: no loop found; all terms up to 13 leaves normalise; 6 terms with 14-15 leaves and 47 with 16 leaves are
UNDECIDED at the largest budget tried (about 1.7e8 distinct `apply` calls, 6e8 hash-consed nodes, about 11 GB).

## Files
- `s4.cpp`  C++17 evaluator (build: `clang++ -O2 -std=c++17 -o s4 s4.cpp`).
  Hash-consed terms (global cons table, no GC), memoised `apply(u,b)` for normal u,b with the recursion
  `apply(c3,apply(apply(c1,c4),b)) (apply(apply(c2,c4),b))`, in-progress marker in the memo table => loop detection with the call
  chain recorded, explicit budgets: steps (= memo-miss `apply` calls), node count, memo entries, wall time. Budget exhaustion
  unwinds without exceptions and resets the in-progress entries, so completed sub-results are kept (as in the Python script).
  - `s4 enum N BUDGET OUTPREFIX NODES MEMO_ENTRIES`: exhaustive enumeration by leaf count, same recursion as `../nf_search.py`
    (NF[n] = distinct normal forms of n-leaf terms; budget is per pair). Terms are counted with multiplicity (a normal form
    stands for all terms that evaluate to it). Over-budget/loop pairs go to `OUTPREFIX_over.log` with a witness source term (`src=`).
  - `s4 eval "TERM" BUDGET MAXSEC NODES MEMO_ENTRIES`: evaluate one source term over X (left-assoc, e.g. `X(XX)X`),
    budget counted over the whole evaluation. Env `S4_VERBOSE=1` prints each subterm's normal form size; `S4_DUMP=1` also dumps small
    DAGs; `S4_SERIES=N` writes `stack_series.tsv` (N samples of the in-progress call stack at abort). On abort it prints the
    in-progress stack (tree size as log2 leaves, DAG nodes, spine length).
- `check_plain.py`  plain leftmost-outermost rewriting on trees (no sharing, no memo): independent check on normalising terms.
- `run_over.py`  runs every over-budget source of an `_over.log` at a given table size.
- `rerun.sh`  rebuilds and reruns everything. `over_sources.txt` (and `_flat.txt`) the six 14/15-leaf sources.
- `logs/`: all outputs. Beside this file: `python_check13.log`, `python_check15.log` from `../nf_search.py`.

## Validation
- `s4 enum 13`: per-size pair counts, distinct normal forms (1,1,... 1429, 4856, 16766, 58649, 207420 for sizes 9..13)
  and largest normal form (79 at 12, 2264 at 13 leaves) are identical to `nf_search.py` (`python_check13.log`).
- At 14/15 leaves the Python script's "one pair at 14 and six at 15" is its cumulative list: 1 (n=14) + 5 (n=15) = 6 pairs, identical in C++.
- `check_plain.py` (plain rewriting, no memo) gives 79 leaves (7 steps) for `XXX(XXX)XXXXXX` and 2264 leaves (45 steps) for
  `XXX(XXX)XXXXXXX`, matching the C++ evaluator. It does not finish the 14-leaf term (killed after 100 s).

## Enumeration (budget 200,000 steps per pair, tables 5e8 nodes / 1.2e8 memo, 2.4 s total)
Terms counted with multiplicity; "unevaluated" = contains a proper subterm that was undecided, so it was never formed.

| leaves | terms (Catalan) | normalise | loop | over budget | unevaluated | largest nf (leaves) |
|---|---|---|---|---|---|---|
| <=13 | all | all | 0 | 0 | 0 | 2,264 |
| 14 | 742,900 | 742,899 | 0 | 1 | 0 | 2,491 (excl. the undecided one) |
| 15 | 2,674,440 | 2,674,433 | 0 | 5 | 2 | 974,952 |
| 16 | 9,694,845 | 9,694,780 | 0 | 49 (47 pairs) | 16 | 16,843,522 |

All 53 distinct over-budget sources (1 + 5 + 47) were rerun at 134M nodes / 40M memo entries (`logs/over16_tier134M.log`):
all UNDECIDED (node or memo limit), none normalised, none looped.

## The six 14/15-leaf over-budget sources (`over_sources_flat.txt`), at max tier (6e8 nodes, 1.7e8 memo entries, about 45 s each)
1. `X X X (X X X) X X X X X X X X` (14 leaves, smallest undecided term)
2. `X X X (X X X) X X X X X X X (X X)`   3. `X X X (X X X) X X X X X X (X X) X`   4. `X X X (X X X) X X X X X (X X) X X`
5. `X X X (X X X) (X X) X X (X X) X X X`   6. `X X X (X X X) (X X X) X X X X X X`
All six: UNDECIDED, node limit (1, 3, 4, 6) or memo limit (2, 5); 1.63e8 to 1.70e8 steps. No loop detected, no normal form.

## Growth for the smallest undecided term (source 1)
Left-to-right prefixes normalise: leaves 8..13 give nf tree sizes 9, 13, 19, 27, 79, 2264 (DAG 5, 7, 9, 13, 20, 48 nodes; 1, 2, 3, 4,
7, 18 steps). The next application, `apply(nf_13, X)`, does not finish. Its evaluation shows:
- Every memo-miss makes a fresh pair: after 1.7e8 steps there are 1.7e8 distinct memo entries and about 3.6 new nodes per step.
- One long descent, never unwinding: the recursion depth at abort is 0.212 of all steps at every budget (2.9e5 deep at 1.4e6 steps,
  1.2e6 at 5.6e6, 4.7e6 at 2.2e7, 1.9e7 at 8.9e7, 3.5e7 at 1.7e8). Max depth equals depth at abort.
- Terms on the stack have enormous trees but modest DAGs: log2(tree leaves) up to about 3.0e4, DAG about 2e5 nodes, all with spine 4.
  The DAG size is stable, not growing with depth: max about 1.84e5 at depth 1.2e6 (20M-node run), about 2.1e5 at depth 3.5e7.
- The DAG size along the stack is sawtooth-periodic after a transient of about 2.5e5 calls, with a constant period of about 2.41e5 calls
  (maxima at depths 311392, 552014, 791063, 1033257, 1275451, ..., 2962947; `logs/stack_series_80Mnodes.tsv`),
  with the same period through depth 4.7e6 (about 20 periods) and values drifting only slowly. The same pattern holds at the larger run.
- The 13-leaf nf (`S4_VERBOSE=1 S4_DUMP=1`, `logs/dump_prefixes.log`) is built from a chain `n_k = X n_{k-1} X`.
This is consistent with either (a) a normal form of astronomical size, or (b) non-looping divergence by an almost periodic
descent whose terms are never exactly equal. Neither is established; the data does not separate them.

## Not done / caveats
- No loop was found, so there is no certificate and no certificate checker beyond `check_plain.py` (which checks normalisations only).
- Step counts are memo-miss `apply` calls, not rewrite steps.
- Hash-consed nodes are never freed; there is no garbage collection, so the budget is memory-bound (about 11 GB).
- The 16-leaf totals exclude 16 terms that contain an undecided subterm (they would be decided only after those subterms are).
