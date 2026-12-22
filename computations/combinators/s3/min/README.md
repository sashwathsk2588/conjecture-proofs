# The smallest S3 term with an infinite reduction has 22 leaves

Calculus: terms are `X` and applications (left-associative); one rule, at any position,
`S3:  X x y z w v -> x y (z v) (w v)`.  Abbreviations: `Q = X X X X`, `b = X (X X X) X Q Q` (13 leaves),
`t_n = b (Q^n b)`.  `../PROOF.md` proves (Lean: `ConjectureProofs/Combinators/S3.lean`) that every `t_n` has an infinite
reduction.

**Result: interval [22, 22].**  One 22-leaf witness, in full:

    X(X(X(X(XXX))))XXX(XXX)X(XXXX)(XXXX)          python3 cert_check.py cert22.json

| end | value | rests on |
|---|---|---|
| upper bound | 22 | PROVED: explicit 17-step reduction of the term above to a term containing `b (Q^3 b)` (`cert22.json`, checked by plain tree rewriting), plus `../PROOF.md`. |
| lower bound | 22 | COMPUTED: every term with at most 21 leaves has a normal form (exhaustive; no loop, no over-budget pair, no term skipped), PLUS "weak normalisation implies strong normalisation" (for S3 this is `S3_sn_of_wn` in Lean, `ConjectureProofs/Combinators/Min/SN.lean`). |

At size 22 the classification is complete (same two ingredients): of the 24466267020 terms with 22 leaves,
24466267009 have a normal form and **exactly 11** have an infinite reduction (section 1.2).
In Lean, the single 22-leaf witness above is formalised (`ConjectureProofs/Combinators/S3Witness22.lean`); the other ten
22-leaf witnesses, the self-similar divergence lemma and the exhaustive evaluation itself are not checked by Lean (Lean
checks the evaluation's conclusion only up to 13 leaves, `S3_sn_of_leaves_le`).
An independent re-run of the evaluation is in `../min-verify/`.

## 1. Upper bound

### 1.1 The single witness

`cert22.json`: start term above (22 leaves), 17 contractions, each given as (position, whole resulting term), reaching a
term that contains `b (Q^3 b)` at position `RRRRRRRRRR` (`L` = function part, `R` = argument part, from the root).
`cert_check.py` replays it on plain trees (no sharing, no memo, no `apply`) and does not import the searcher
`cert_make.py`.

    python3 cert_check.py cert22.json
    python3 cert_check.py --mutation-test cert22.json      # 7 corruptions, all rejected

### 1.2 All eleven 22-leaf witnesses

The exhaustive run left exactly 11 terms of 22 leaves over budget (8 failing pairs; `enum_K17_n22_shard*_over.log`).
The source terms are recovered as the 22-leaf members of the reverse-step closures of those pairs (`sources_over.py`):
there are 11 distinct ones, matching the count.  Running out of budget proves nothing, so each has its own certificate,
using the following.

**Lemma (self-similar divergence).** Let `R, G, M` be closed terms, `s_0 = M`, `s_(k+1) = G s_k`, and let `S, Z` be
variables.  Suppose (L1) `R S ->+` a term containing `S (G S)`; (L2) `G S Z ->*` a term containing `S Z`;
(L3) `M Z ->*` a term containing `R Z`.  Then any term `T` that reduces to a term containing `R s_k` (some `k >= 0`)
has an infinite reduction.

*Proof.* Rewriting is closed under substitution for variables and under contexts.  Induction on `k` using L3, then L2
with `S := s_k`, gives `s_k z ->*` (contains `R z`) for every `z`.  By L1, `R s_k ->+` (contains `s_k s_(k+1)`)
`->*` (contains `R s_(k+1)`).  Iterate. QED.

For `R = M = b`, `G = Q` this is the argument of `../PROOF.md`.  Four triples cover all eleven terms:

| name | R | G | M | terms |
|---|---|---|---|---|
| b | `b` | `Q` | `b` | 4 |
| b2 | `X(X(XXX)X)X(XXXX)(XXXX)` | `Q` | `= R` | 2 |
| c3 | `X(XXX)X(XXX(X(XXX)))(XX(XXX)(X(XXX)))` | `XX(XXX)(X(XXX))` | `XX(XXX)(R)(XX)` | 4 |
| c4 | `X(XXX)X(X(X(XXX))X(X(XXX)))(XX(XXX)(X(XXX)))` | as c3 | `XX(XXX)(R)(XX)` | 1 |

`cert22_all.json` holds, per term, `R, G, M, k` and the position lists for the four reductions.  `schema_check.py`
(imports nothing from the other scripts) replays them; `schema_make.py` + `schema_search.py` only search.  The triples
were read off the call stacks printed by `trace.py`.

    python3 schema_check.py cert22_all.json
    python3 schema_check.py --mutation-test cert22_all.json    # 148 corruptions, all rejected

The eleven terms (all 22 leaves):

    X(X(X(X(X(X(X(XXX))))XXX(XXX))))XXXXXX              b
    X(X(X(X(X(X(XXX))))XXX(XXX)))X(XX)(XX)XX            b
    X(X(X(X(X(XXX))))XXX(XXX))X(XXX)(XXX)X              b
    X(X(X(X(XXX))))XXX(XXX)X(XXXX)(XXXX)                b
    X(XXX(X(X(XXX))X))X(X(XXX))XXX(XXX)X                b2
    XXX(X(X(XXX))X)X(X(XXX)X)(XX)X(XXX)X                b2
    X(X(X(XX))XX)X(X(X(XXX)))(XX)X(XX)XXXX              c3
    X(X(X(XX))XXX)(X(X(XXX))X)(XX)XXXXXX                c3
    X(X(XX))XXX(X(X(XXX))X)(XXX)(XX)XXXX                c3
    XX(X(X(XX))XXX)(X(X(XXX)))XXXXXXXX                  c3
    X(X(X(X(XX))XX))XXX(X(XXX))X(XX)XXXX                c4

### 1.3 Side results (superseded as bounds)

* `cert_bb_n4.json`: the old 26-leaf witness `b b`.
* A term `b x` needs `|x| >= 13` for `x Z ->* C[b Z]` (leaf counts never decrease), and `scan_b_arg.py` found, within
  budget 20000, no normal form `y` of a term with at most 13 leaves other than `b` with `b y` not finishing
  (`scan_b_arg_14.log`).  The 22-leaf witnesses are not of the form `b x`.
* `backward.py`, `backward_ctx.py`, `find_x.py`: early searches for small witnesses, all negative.  They only explored
  reverse steps from `C[t_n]` with at most 5 extra leaves of context, which is why they missed the 22-leaf terms.

## 2. Lower bound: exhaustive evaluation

### 2.1 Method

Every term is `f a`; with normal forms `u = nf(f)`, `y = nf(a)`: `nf(f a) = apply(u, y)`, where `apply(u, y) = u y` if `u`
has fewer than 4 arguments, and for `u = X c1 c2 c3 c4` it is `apply(apply(apply(c1,c2), apply(c3,y)), apply(c4,y))`.
`s3enum.cpp` builds the normal forms of all `n`-leaf terms from those of smaller sizes:

* hash-consed terms, memoised `apply`, in-progress marker (re-entry is an exact loop), per-pair budget of 100000
  memo-miss `apply` calls.  A pair that loops or exceeds it is UNDECIDED; every larger term containing it is counted as
  "unevaluated", never dropped.
* sizes `<= K` are stored (distinct normal forms with multiplicities); sizes `> K` are streamed one size at a time,
  without deduplication, with weights multiplying.  A compaction runs when the node or memo table fills.
* two processes split the streamed work by a hash of the index pair at the single both-factors-stored node that every
  derivation has, which is an exact partition.
* memory caps are command-line arguments; measured resident size at most 3 GB for both processes together (1.2-1.6 GB
  each at K = 17), two threads in total.

Completeness check: `terms = Catalan(n-1) = normalise + loop + over budget + other + unevaluated`, where the first five
are sums of weights and `unevaluated` is the difference.  For every `n <= 21` the two shards' `normalise` counts add up to
`Catalan(n-1)` exactly, and at 22 `24466267009 + 11 = Catalan(21)`; a skipped or doubly counted term would break this.

### 2.2 Commands

    clang++ -O2 -std=c++17 -o s3enum s3enum.cpp        # binary not part of the sources
    # sizes 2..21 (K = 16), two shards i = 0, 1
    S3_SHARD=i/2 ./s3enum 22 16 100000 shI 30000000 8000000     # stopped after size 21 (logs enum_K16_*)
    # size 22 (K = 17), two shards; about 2.7 h each
    S3_ONLY=22 S3_SHARD=i/2 ./s3enum 22 17 100000 k17sI 54000000 6000000
    python3 merge_shards.py enum_K16_shard0.log enum_K16_shard1.log
    python3 merge_shards.py enum_K17_n22_shard0.log enum_K17_n22_shard1.log

The K = 16 binary predates the `S3_ONLY`, `S3_RESTRICT` and `eval` additions, which do not change the enumeration.

### 2.3 Validation

* Pairs and distinct normal forms agree with the Python `../search_min.log` for every size 2..17 (17: 28912464 pairs,
  27794474 distinct, largest normal form 111 leaves); sizes <= 17 also agree between the K = 16 and K = 17 runs.
* `validate_plain.py`: 5400 random terms (10..30 leaves) normalised by plain leftmost-outermost tree rewriting agree
  exactly with `s3enum eval` (reductions are short, at most 24 steps, so this tests correctness, not long runs).
* `s3enum eval` on `b b` reports over budget, as it should.
* `checks.log` records the certificate and validation outputs.
* Sizes 18..21 were each enumerated in one configuration only.

### 2.4 Table

All sizes: loop 0, other 0.

| leaves | terms | normalise | over budget | unevaluated |
|---|---|---|---|---|
| 2..16 | Catalan(n-1) | all | 0 | 0 |
| 17 | 35357670 | 35357670 | 0 | 0 |
| 18 | 129644790 | 129644790 | 0 | 0 |
| 19 | 477638700 | 477638700 | 0 | 0 |
| 20 | 1767263190 | 1767263190 | 0 | 0 |
| 21 | 6564120420 | 6564120420 | 0 | 0 |
| 22 | 24466267020 | 24466267009 | 11 (all proved divergent, 1.2) | 0 |

Undecided terms: none up to 22 leaves.

### 2.5 What the lower bound says

Computed: each term with at most 21 leaves has a normal form (the evaluation is itself a finite reduction of the term to
it).  Used: for orthogonal non-erasing systems (S3: one left-linear rule, no critical pair, every
left-hand variable occurs on the right) a term with a normal form has no infinite reduction; for S3 this is proved in
Lean as `S3_sn_of_wn`.  Without that theorem the lower bound would read only "every term with at most 21 leaves has a
terminating reduction".  The evaluation itself is not checked by Lean beyond its conclusion up to 13 leaves.

## 3. Files

| file | role |
|---|---|
| `s3enum.cpp`, `merge_shards.py` | enumeration and table |
| `enum_*.log` | raw outputs of the runs (`*_over.log`: failing pairs) |
| `cert22.json`, `cert_bb_n4.json`, `cert_check.py`, `cert_make.py` | single-witness certificates, checker, searcher |
| `cert22_all.json`, `schema_check.py`, `schema_make.py`, `schema_search.py` | the eleven certificates, checker, searcher |
| `sources_over.py`, `sources_over_lib.py`, `trace.py` | recovering source terms and reading the divergence pattern |
| `validate_plain.py`, `checks.log` | validation |
| `backward.py`, `backward_ctx.py`, `find_x.py`, `scan_b_arg.py`, `scan_b_arg_14.log` | side searches (1.3) |
