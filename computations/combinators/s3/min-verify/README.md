# Independent check: normalisation of small S3 terms

Rule: `X x y z w v -> x y (z v) (w v)`, applicable anywhere. Terms are built from
`X` by left-associative application; `Catalan(n-1)` of them have `n` leaves.

## Result

* Sizes 1 to 21: **every** term reaches a normal form; none undecided.
* Size 22: 24,466,267,009 terms reach a normal form and **11** are undecided
  (their evaluation exceeded the recursion-depth budget of 20,000). This program
  does **not** prove that those 11 diverge.
* No difference from the run being checked in any compared quantity.

## Method and why it is legitimate

A term is `f a`. The program first takes the normal forms of `f` and `a`. A
normal term has no `X` with five or more arguments, so `nf(f) nf(a)` has a redex
only when `nf(f)` is `X p q r s`; then the single root contraction gives
`p q (r a) (s a)`, which is evaluated the same way, part by part. Every step
performed is a rewrite step of the original term, so an evaluation that finishes
exhibits a normal form of that term.

Relied on, not re-proved here:

* The rule is orthogonal (left-linear, no overlaps), hence confluent, so normal
  forms are unique and may be used as names for classes of terms.
* The rule erases no variable. For orthogonal non-erasing rewrite systems, having
  a normal form is equivalent to having no infinite reduction (Church; see Klop).
  This is what turns "all terms up to 21 reach a normal form" into "no term up to
  21 has an infinite reduction". The direction used (a normal form implies no
  infinite reduction) is proved in Lean as `S3_sn_of_wn`.

An evaluation that does not finish (contraction, depth or memory budget) is
counted as UNDECIDED, and any term containing such a part is undecided too.

## Organisation

* Sizes up to `K` (17): for each size, the distinct normal forms with the number
  of terms having each, hash-consed.
* Sizes above `K`: nothing is stored. A left factor that can contract has at
  least 5 leaves, so its argument has at most 17 and comes from the tables. Left
  factors larger than `K` are generated on the fly from smaller ones.
* Terms whose left normal form takes fewer than four arguments need no work and
  are counted by multiplication.

Checks built into every run (the program aborts if one fails): normalising plus
undecided equals `Catalan(n-1)`, with the undecided count computed separately
from the normalising one; table weights equal the counts; the total weight of the
left factors streamed for large sizes equals the number counted at their own
size.

## Per size

| n | terms | normalising | undecided | distinct normal forms | largest normal form |
|---|---|---|---|---|---|
| 1 | 1 | 1 | 0 | 1 | 1 |
| 2 | 1 | 1 | 0 | 1 | 2 |
| 3 | 2 | 2 | 0 | 2 | 3 |
| 4 | 5 | 5 | 0 | 5 | 4 |
| 5 | 14 | 14 | 0 | 14 | 5 |
| 6 | 42 | 42 | 0 | 41 | 6 |
| 7 | 132 | 132 | 0 | 126 | 8 |
| 8 | 429 | 429 | 0 | 401 | 10 |
| 9 | 1,430 | 1,430 | 0 | 1,310 | 12 |
| 10 | 4,862 | 4,862 | 0 | 4,366 | 15 |
| 11 | 16,796 | 16,796 | 0 | 14,790 | 19 |
| 12 | 58,786 | 58,786 | 0 | 50,775 | 24 |
| 13 | 208,012 | 208,012 | 0 | 176,268 | 30 |
| 14 | 742,900 | 742,900 | 0 | 617,722 | 38 |
| 15 | 2,674,440 | 2,674,440 | 0 | 2,182,365 | 48 |
| 16 | 9,694,845 | 9,694,845 | 0 | 7,764,417 | 83 |
| 17 | 35,357,670 | 35,357,670 | 0 | 27,794,474 | 111 |
| 18 | 129,644,790 | 129,644,790 | 0 | not computed | 193 |
| 19 | 477,638,700 | 477,638,700 | 0 | not computed | 260 |
| 20 | 1,767,263,190 | 1,767,263,190 | 0 | not computed | 515 |
| 21 | 6,564,120,420 | 6,564,120,420 | 0 | not computed | 1059 |
| 22 | 24,466,267,020 | 24,466,267,009 | 11 | not computed | 4218 (among normalising) |

The 11 undecided terms of size 22 are listed in `run_N22_K17.log` as 8 lines
(left factor, argument, number of terms); the weights add to 11.

## Comparison

Done after the numbers above existed (`compare.py`, outputs `compare_N21.log`,
`compare_N22.log`), against the two shard logs for each run, adding the shard
halves where the work was split:

* terms, normalising, terms without a normal form, largest normal form: sizes
  1 to 22 (their "over budget" count at 22 is 7 + 4 = 11);
* distinct normal forms and `pairs` (which equals the sum of `D(i) D(n-i)` over
  distinct counts `D`): sizes up to 16 from the K16 logs, size 17 from the K17
  logs (`compare_N22.log`).

Their `evaluated_pairs`, node and step counts describe their implementation and
were not compared. At 22 their logs report 8 failing pairs (6 + 2); this run also
lists 8, but the individual terms were not matched one to one.

## Tests of this program

* `plain_test.py`: a naive tree rewriter (leftmost-outermost, no sharing) agrees
  on all terms up to 13 leaves (counts, distinct and largest normal forms) and on
  40,000 random terms of 6 to 30 leaves compared normal form by normal form
  (`plain_test.log`). It does not reach the streaming path used above `K`.
* Changing `K` changes which sizes are tabulated and which are streamed. Sizes up
  to 18 agree for `K` = 13, 16, 17; `run_N21_K16.log` repeats sizes up to 21
  with `K` = 16.

## A fault found on the way

The first two builds reused scratch memory too little and reported many terms as
undecided for lack of space (all with reason code 1) at sizes 20 and 21:
`run_N21_K17_first_capacity_bug.log`, `run_N21_K17_second_capacity_bug.log`.
The fix is a rollback of temporary nodes; the logs are kept as a record only.

## Independence

Written from the rule alone. No enumerator or other source in the project was
read. The result logs listed above (and `search_min.log`) were read only after
this program had produced its sizes up to 21.

## Running it

    clang++ -O3 -std=c++17 -o verify verify.cpp
    ./verify 21 17      # about 3 minutes, 2.2 GB peak
    ./verify 22 17      # about 9 minutes, 2.2 GB peak
    python3 -I plain_test.py ./verify 13

Reason codes in UNDECIDED lines: 1 scratch space, 2 contraction budget
(1,000,000), 3 recursion depth (20,000). The evaluation runs on two threads.
