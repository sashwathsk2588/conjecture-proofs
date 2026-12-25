# conjecture-proofs

Lean 4 + Mathlib proofs about open conjectures.

**Rules this repo follows**

* A result counts only if Lean checks it with no `sorry`, and its main theorems depend only on the standard axioms
  `propext`, `Classical.choice` and `Quot.sound`. Each `Check.lean` fails the build if one picks up another.
* Finite computations go through the kernel (`decide`, `decide +kernel`). There is no `native_decide`.
* A bounded range, or a search that finds nothing, is reported as evidence, never as a proof of a conjecture.
* Each result says whether it is, to our knowledge, new.

## Problems and status

Every problem this repository has worked on, the candidates found by scouting that nobody here has started, and the
problems that were looked at and ruled out. The candidates were scouted on 2026-12-22 (UTC). "Open" means that the
check named in the last column found no solution; that is a limited search, not a guarantee. Where the last column
says "search result only", the source itself was not read.

| # | Problem | Status | What would settle it | Source, and how the status was checked |
|---|---|---|---|---|
| 1 | Is Smullyan's combinator `S₃` terminating? | **Solved here.** Not terminating; checked by Lean. | Done. | Left open by Nakano and Iwami (CIAA 2024). Section below. |
| 2 | Is Smullyan's combinator `S₄` terminating? | **Solved here.** Not terminating; checked by Lean. | Done. | Same paper. Section below. |
| 3 | Size of the smallest `S₃` term with an infinite reduction | **Partly solved here.** Lean: between 14 and 22 leaves. Two agreeing searches outside Lean: exactly 22. | A Lean-checked certificate that every term with 14 to 21 leaves reaches a normal form. | Follow-up to row 1. Section below. |
| 4 | Size of the smallest `S₄` term with an infinite reduction | **Open.** 14, 15 or 16 leaves; eight terms below 16 are undecided. | For each of the eight terms, a normal form or a proof of an infinite reduction. | Follow-up to row 2. Section below. |
| 5 | Median network on 13 inputs: 31 or 32 comparators? | **Open. Tried here**, not settled: a search found no 31-comparator network. | One 31-comparator network (a finite check on 8,192 inputs), or a proof that 32 are needed. | Oliveira, arXiv:2612.27521. Section below. |
| 6 | Iterated harmonic numbers: is `h₂(n)` ever an integer for `n ≥ 2`? (Number theory, not computer science.) | **Open. Partial results here**: two `p`-adic laws and a bounded range, checked by Lean. | A proof for every `n`. | Ash, Ash, Ash and Plaza, arXiv:2303.02832. Section below. |
| 7 | Termination of the one-rule string rewriting system `ababbbabbab → abbabbbababbba` | **Solved here.** It terminates; the proof is checked by Lean. A 2016 enumeration left 226 one-rule systems undecided. In the Termination Competition results for 2022 to 2026, some tool decided 225 of them (189 terminating, 36 not); this one got no answer in any of those years. The literature was not searched beyond that, so the result is not claimed as new. | Done: `terminating_step` and `no_infinite_reduction` in `ConjectureProofs/Rewriting/Termination.lean`. | Geser, Waldmann and Wenzel, *Symbolic Enumeration of One-Rule String Rewriting Systems* (Workshop on Termination 2016), paper read. The 226 systems are the folder `SRS_Standard/Wenzel_16` of the Termination Problems Data Base; the competition's best answer per benchmark (`SRS_Standard.VBS.json`, 2022 to 2026) was read on 2026-12-22. Whether the 225 answers were certified was not checked. |
| 8 | McNaughton's conjecture: a one-rule string rewriting system with an infinite reduction also has a loop | **Candidate, long shot.** Open. | One rule with an infinite reduction and a proof that it has no loop. | Kfoury, *String Rewriting Systems: Brief Introduction and Sample of Open Problems*, arXiv:2608.19397 (2026); search result only. |
| 9 | Word problem for small one-relation monoids `⟨a, b \| u = v⟩` | **Candidate, not started.** Of 261,632 presentations with both sides of length at most 10, 125 are unsolved; for 50 of those it is not known whether the rewriting system built from Adian's algorithm terminates. The paper does not list the 125. | For one presentation: a termination proof of its Adian system, which makes its word problem decidable. | Cirpons, Mitchell and Smith, *Off with the head: termination provers and the word problem for 1-relation monoids* (Workshop on Termination 2025); paper read. The instances are now in the Termination Problems Data Base (folder `CirponsMitchellSmith_25`, 263 systems); 29 of them had no answer in the 2026 competition results, read on 2026-12-22. |
| 10 | Nakano's conjecture on `B`-terms: the sequence `X`, `X X`, `X X X`, … (applying `X` on the right each time) eventually repeats exactly when `X` is equivalent to `Bⁿ B` | **Candidate, not started.** Open. The "if" direction is known by computation only for `n ≤ 6`; the "only if" direction is proved for some families. | For `B⁷ B`: two positions in the sequence with equal terms, which is a finite check. The positions may be too large to reach. | Ikebuchi and Nakano, *On properties of B-terms*, Log. Methods Comput. Sci. (2020); search result only; no later paper found. |
| 11 | Fewest comparisons to select the 7th or the 8th smallest of 16 elements, `V₇(16)` and `V₈(16)` | **Candidate, heavy computation.** Open: known ranges 28–33 and 28–36. The paper settles every case up to `n = 15` and `n = 16` up to the 6th smallest. | An algorithm and a matching lower bound for either value. A Lean check of the lower bound is unlikely to be feasible. | Dörrer, Gendle, Betz, von Smercek, Steding and Stober, *Exact Lower Bounds for the Number of Comparisons in Selection* (SEA 2025); page read by a helper, ranges taken from its Table 3. |
| 12 | Selection networks: `U₅(14)`, 32 or 33 comparators? | **Candidate, not examined.** Reported open in the same paper as row 5. | One 32-comparator network, or a lower bound of 33. | Oliveira, arXiv:2612.27521; search result only. |
| 13 | Firing squad synchronisation: is there a minimal-time solution with five states? | **Candidate, long shot.** Open since 1987: six states suffice (Mazoyer) and four do not (Balzer; Sanders). There are `5⁹⁴` candidate rule tables. | One five-state rule table that synchronises every line, with a proof; or a proof that none exists. | Search results only. A November 2026 paper (arXiv:2611.11080) treats four and five states; its result was not read. |
| 14 | Statman's conjecture: no fixed-point combinator `Y` satisfies `Y = Y δ`, where `δ = λy x. x (y x)` | **Candidate, long shot.** Open: a 1997 proof was found to have a gap in 2011. No finite certificate can settle it. | A proof, or such a `Y`. | Polonsky, Log. Methods Comput. Sci. (2020); search result only; no later source found. |
| 15 | Smullyan's question: can a fixed-point combinator be built from `B` and `M` alone? | **Ruled out: settled elsewhere.** A September 2026 preprint proves that none exists. | — | arXiv:2609.21765; search result only. |
| 16 | Fewest comparisons to sort 19 elements | **Ruled out: already known.** The value is 58, and the values for 16, 17 and 18 were settled in 2022. | — | Stober and Weiß, arXiv:2206.05597; search result only. |
| 17 | Size of the best sorting network on 13 inputs | **Ruled out: contested.** Two 2026 claims already address it (a lower bound of 44, and a claim that 45 is exact). | — | Search results only, from the scouting on 2026-12-21. |
| 18 | Busy Beaver machines that are still undecided | **Ruled out.** The remaining machines are reported to be as hard as Collatz-type problems. | — | Search results only; the project's site could not be opened from here. |
| 19 | Busy Beaver for lambda calculus: the smallest size with an unknown value | **Not checked.** The search results were inconclusive, and the wiki that holds the table could not be opened from here. | — | Search results only. |
| 20 | Confluence problems that no tool has solved | **Not checked.** The database of confluence problems could not be opened from here. | — | Confluence Competition 2026 results page; search result only. |

## Smullyan's combinator `S₃` is not terminating

In the sole combinatory calculus over one combinator `X`, terms are `X` and applications, and one rule may be applied at
any position. K. Nakano and M. Iwami (*Disproving Termination of Non-Erasing Sole Combinatory Calculus with Tree Automata*,
CIAA 2024; arXiv:2406.14305) disproved termination for eight of ten combinators from Smullyan's book whose termination was
open, and state that the remaining two, `S₃` and `S₄`, "still have unknown termination".

**Result.** The rule

    S₃ x y z w v  →  x y (z v) (w v)

is not terminating. With `Q = X X X X` and `b = X (X X X) X Q Q`, the 26-leaf term `b b` has an infinite reduction.

| File (`ConjectureProofs/Combinators/`) | Content |
|---|---|
| `Defs.lean` | Terms, the rules for `S₃` and `S₄`, `Terminating`, and the terms `Q` and `b` |
| `S3.lean` | `S3_bb_not_acc`: `b b` is not strongly normalising (no axioms). `S3_infinite_reduction`: an infinite reduction sequence starts at `b b`. `S3_not_terminating` |
| `Check.lean` | Restates the results independently and guards their axioms |

**Why it is infinite.** `Q y z → X X (X z) (y z)` in one step, so `(Qⁿ b) z` reduces in `n` steps to a term containing `b z`.
And `b x` reduces in three steps to a term containing `x (Q x)`. Hence `b (Qⁿ b)` reduces in `n + 3` steps to a term containing
`b (Qⁿ⁺¹ b)`, for every `n`. (The step counts are from the written proof; Lean states only that each reduction exists and
takes at least one step.) The reduction never repeats a term, because the argument of `b` keeps growing, which is why a
search for loops does not find it.

**Is it new?** To our knowledge, yes. Checked on 2026-12-21 (UTC): no later paper on arXiv mentions the sole combinatory
calculus; Zenodo has no record; no repository on GitHub claims a result on this rule. The same authors' follow-up
(*Disproving Termination of O and S-like Combinators by Tree Automata*, J. Inf. Process. 34 (2026) 39–44, text read) is
about the family `Sₙ x y₁ … yₙ z → x z (y₁ z) … (yₙ z)` of Curry and Feys, a different set of combinators that shares the
name; its `S₃` is not the rule above. This is a limited search, not a proof that nobody has done it.

`S₄`, the other open case, is settled in the next section.

`computations/combinators/s3/` has the written proof (`PROOF.md`) and the scripts that check each step by plain rewriting
and that search all terms with at most 17 leaves. `b b` is not the smallest witness: see "The smallest terms with an
infinite reduction" below.

## Smullyan's combinator `S₄` is not terminating

This is the second of the two combinators that Nakano and Iwami leave with "unknown termination".

**Result.** The rule

    S₄ x y z w v  →  z (x w v) (y w v)

is not terminating. With `P = X X X`, `N = X P X`, `V = X X X N N` and `U = X X P N V`, the 26-leaf term `U X X X` has an
infinite reduction.

| File (`ConjectureProofs/Combinators/`) | Content |
|---|---|
| `S4/Main.lean` | The terms `P`, `N`, `V`, `U`. `S4_not_acc`: `U X X X` is not strongly normalising. `S4_infinite_reduction`: an infinite reduction sequence starts at `U X X X`. `S4_not_terminating` |
| `S4/Invariant.lean` | The invariant and the induction: every term satisfying it reduces, in one or more steps, to a term containing another that satisfies it |
| `S4/LemmaB.lean`, `LemmaT.lean`, `LemmaU.lean`, `LemmaC.lean` | The four finite reductions the invariant argument uses, each read off a certificate |
| `S4/Store.lean`, `Claims.lean`, `InstEq.lean` | Shared terms, the two certificate checkers, and the proofs that the checkers are sound |
| `S4/Data/` | Generated: one store of 21,378 shared nodes and the certificates, each accepted by the kernel (`decide +kernel`) |
| `Check.lean` | Restates the results independently and guards their axioms |

**Why it is so much longer than `S₃`.** The proof has the same shape (a family of terms, each reducing to a term that
contains the next), but the family has no short description. Its members are instances of one fixed pattern with 24 free
positions; the pattern has about `10⁶⁴` leaves written out as a tree, and a few thousand nodes when equal subterms are
shared. One cycle is three reductions of 112, `22·(k−2)` and 66 recorded redex choices on the shared form, where `k` is
the depth of a nest that grows by one each cycle; the witness reaches the first member after two steps and 1,308 more
choices. (One choice rewrites a shared node and everything under it, so it stands for many rewrite steps: the 112
expand to 264 uses of the rule in the certificate, and far more on the unshared tree.) Lean does not trust those
computations: each is a certificate (a list of claims "this node reduces to that node", each justified by a use of the
rule, by congruence, by transitivity, or by taking a subterm of an earlier result), a checker written in Lean accepts it
by kernel evaluation, and the
checker is proved sound against the definition of `Step4` on ordinary, unshared terms. So the final theorems are about
plain terms and depend on nothing but the three standard axioms.

**How it was found and checked before Lean.** `computations/combinators/s4/` has the search that left this term undecided
(`README.md`), the written proof (`fresh/PROOF.md`), an independent audit that re-derived every lemma with a separate
rewriting engine and ran 45 consecutive cycles (`audit/AUDIT.md`), and the design of the formalisation with the generator
for `S4/Data/` (`lean-design/`). While proving the checkers sound, one of them turned out to accept a wrong certificate
(a missing premise was read as a default claim). It was fixed, every certificate was checked again against the fixed
checker, and the counterexample is kept in `InstEq.lean` as a test that the fixed checker rejects it.

**Is it new?** To our knowledge, yes. Checked on 2026-12-21 (UTC) in the same places as for `S₃`, with the same result
and the same caveat: this is a limited search, not a proof that nobody has done it.

`U X X X` is not the smallest witness: see the next section.

## The smallest terms with an infinite reduction

How many leaves does the smallest term with an infinite reduction have?

| Rule | Checked by Lean | With a search outside Lean |
|---|---|---|
| `S₃` | at least 14, at most 22 | exactly 22 |
| `S₄` | 14, 15 or 16 | 14, 15 or 16 (eight candidates below 16 are undecided) |

**What Lean proves** (`ConjectureProofs/Combinators/`):

| File | Content |
|---|---|
| `Min/Klop.lean`, `Min/Rule.lean`, `Min/Measure.lean`, `Min/SN.lean` | `S3_sn_of_wn`, `S4_sn_of_wn`: for each rule, a term that reaches a normal form has no infinite reduction. The proof is Klop's lemma: the rule is locally confluent, and a measure strictly increases with every step (for `S₄` the leaf count; for `S₃`, where the leaf count can stay the same, `leaves³` minus the sum of the leaves' left depths). |
| `Min/Cert.lean`, `Min/Sound.lean`, `Min/ClaimsSound.lean`, `Min/TablesSound.lean`, `Min/Assemble.lean`, `Min/Data/` | Every term with at most 13 leaves reaches a normal form, for each rule: a certificate (tables, by size, of the normal forms that can still head a redex within the bound, and a reduction claim for each pair that needs one) accepted by the kernel, and a checker proved sound for all terms up to the bound, including those whose normal forms are not stored. |
| `Min/Main.lean` | `S3_sn_of_leaves_le`, `S4_sn_of_leaves_le`: no term with at most 13 leaves has an infinite reduction. |
| `S4/Witness16.lean` | `X X X (X (X X) X (X X) X) X X X X X X` (16 leaves) reduces in four steps to `U X X X`, so it has an infinite reduction. |
| `S3Witness22.lean` | `X(X(X(X(XXX))))XXX(XXX)X(XXXX)(XXXX)` (22 leaves) reduces in 17 steps to a term containing `b (Q (Q (Q b)))`, so it has an infinite reduction. |
| `MinWitness.lean` | `S3_min_witness_bounds`, `S4_min_witness_bounds`: the two ends together. |

**What rests on a search outside Lean.**

* `S₃`: an exhaustive evaluation (`computations/combinators/s3/min/`) finds a normal form for every one of the roughly
  9 billion terms with at most 21 leaves; with `S3_sn_of_wn` none of them has an infinite reduction, which makes 22 exact.
  At 22 leaves it leaves exactly 11 terms without a normal form, and each of the 11 has a checked certificate of
  divergence there (seven of them by patterns other than `b`). Lean checks the same statement only up to 13 leaves,
  because the certificate grows by a factor of about 3.5 per leaf (about half an hour of build time at 14 by projection).
  The search is a C++ program; its counts add up to the number of terms at every size (a consistency check against
  skipped terms). A second
  program, written from the rule alone without reading the first (`computations/combinators/s3/min-verify/`), gives the
  same counts at every size from 1 to 22, including the 11 at 22. Two agreeing programs are strong evidence, not a
  proof: an error shared by both is not excluded by Lean.
* `S₄`: the earlier search (`computations/combinators/s4/`) finds a normal form for every term with at most 13 leaves,
  which Lean now confirms. Below 16 leaves it leaves eight terms undecided: `X X X (X X X) X X X X X X X X` (14 leaves),
  that term with one more `X` applied on either side, and five other 15-leaf terms. The 14-leaf term was followed for
  at least 30,045 steps (`computations/combinators/s4/min/`); along the two reduction paths examined it does not reach
  the family of `U X X X`, and it appears to follow a different, nested pattern. So the smallest `S₄` witness has exactly
  16 leaves unless one of those eight terms diverges, and that is open. (That every other term with 14 or 15 leaves
  reaches a normal form is the result of the C++ search, not of Lean, which stops at 13.)

The 16-leaf term was found by searching backwards from `U a b c` (`computations/combinators/s4/min-upper/`); the
22-leaf term by the exhaustive evaluation.

**Is it new?** These bounds follow on from the two non-termination results above, which to our knowledge first
appeared in this repository on 2026-12-21. A web search on 2026-12-22 (UTC) for the smallest non-terminating terms of
these calculi found nothing besides this repository. As before, that is a limited search.

## The one-rule system `ababbbabbab → abbabbbababbba` terminates

In 2016 Geser, Waldmann and Wenzel enumerated small one-rule string rewriting systems and listed 226 whose termination no
tool could decide. In the Termination Competition results for 2022 to 2026, 225 of them have an answer. This is the one
that has none.

**Result.** The string rewriting system over `{a, b}` with the single rule

    ababbbabbab  →  abbabbbababbba

applied at any position of a word, is terminating: there is no infinite sequence of words in which each rewrites to the
next.

| File (`ConjectureProofs/Rewriting/`) | Content |
|---|---|
| `OneRule.lean` | The rule on words (`Step`) and on lists of numbers (`TStep`). `step_blocks`: writing a word as `b^e₀ a b^e₁ a b^e₂ …`, a step on the word is the step `1 3 2 (k+1) → 2 3 1 3 k` on the list `(e₁, e₂, …)`. `terminating_step_of_tstep` |
| `Counters.lean` | Three counters `M1`, `M2`, `M3` on lists, and how each step changes them |
| `Arctic.lean` | Two interpretations of the tokens by max-plus maps on triples, with monotonicity, the three rule inequalities and the four dependency pair inequalities |
| `DPMeasure.lean` | `terminating_tstep_of_dp`: given such counters and interpretations, the list system terminates |
| `Termination.lean` | `terminating_tstep`, `terminating_step`, and `no_infinite_reduction` |
| `Check.lean` | Restates the result with the two sides of the rule written out, and guards the axioms |

**The proof.** After the change to block lengths the rule is `1 3 2 k → 2 3 1 3 (k−1)` for `k ≥ 1`. A measure with four
components, compared lexicographically, decreases at every step.

1. `M1` is the sum of `t − 3` over the tokens `t ≥ 4`. It decreases when `k ≥ 4` and is unchanged otherwise.
2. `M2` counts the tokens `2` that are not followed by `3` and do not come directly after `0 3` or `1 3`. It never
   increases when `k ≤ 3`, and decreases when `k = 2` and the next token is not `3`.
3. `M3` counts the tokens `1` that are not followed by `3`. It decreases when `k = 1` and the next token is not `3`, and
   is unchanged in the three remaining cases.
4. The three remaining cases are the rules `1323 → 23132`, `13223 → 231313` and `13213 → 231303`. For these the fourth
   component is a multiset with one pair of numbers for every `1` in the list that is not followed by `3 0`. The pair is
   computed from the part of the list after that `1` by the two interpretations. Both interpretations make the three
   rules weakly decreasing, so the pairs of the `1`s to the left of the step do not grow. The `1` at the step is replaced
   by `1`s with strictly smaller pairs, or by a `1` followed by `3 0`, which is not counted and can never be rewritten
   again. So the multiset decreases in the Dershowitz–Manna order, which Mathlib proves well-founded.

This is the dependency pair method with max-plus (arctic) matrix interpretations, written out as an explicit measure. In
the Lean files minus infinity is encoded as `0` and a number `n` as `n + 1`, so that every inequality is a statement
about natural numbers.

**How it was found.** The change to block lengths and the three counters were found by hand and tested by program. The
two interpretations (3×3 matrices) were found by the SAT solver kissat in about ten minutes. A SAT search for an ordinary
matrix proof of the three rules found none in dimension 2 with entries below 4. The longest reduction from a list of
length `n` was computed exactly for `n ≤ 16` (137 steps at `n = 16`) and grows about like `2^(n/2)`.
`computations/rewriting/one-rule/matrix/` has the search programs, the matrices (`kissat_arctic_dp_f_d3_w3_v3_A.json`),
and two separately written checkers (`check_arctic_proof.py`, `audit_independent.py`) that were used before the Lean
proof existed. Lean does not rely on any of them.

**Is it new?** Not known. The only check made is the one above: no tool in the Termination Competition results for 2022
to 2026 answered this benchmark. Papers on one-rule systems published since 2016 were not searched.


## Median network on 13 inputs: not settled

A comparator network on 13 channels is a median network if one fixed output always carries the 7th smallest input.
M. V. S. Oliveira (arXiv:2612.27521, December 2026) reports that at least 31 comparators are needed; the best known
network has 32. `computations/networks/median13/` records a search for a 31-comparator network (local search, and SAT
on parts of a network). It found none; the best 31-comparator network it reached is wrong on 6 of the 8,192 0/1 inputs.
This is evidence about the methods tried, not a proof that no such network exists, and nothing in that directory is
checked by Lean.

## Iterated harmonic numbers (arXiv:2303.02832), `j = 2`

Ash, Ash, Ash and Plaza define `h₁(n) = H_n` (the harmonic numbers) and
`h₂(n) = ∑_{k ≤ n} 1/(k·H_k)`, and conjecture that `h₂(n)` is never an integer for `n ≥ 2`.
**The conjecture is still open.** What is proved here is a set of partial results and a bounded range.

| File (`ConjectureProofs/IteratedHarmonic/`) | Result |
|---|---|
| `ThreeAdic.lean` | For every `n`, `h₂(n) − c₃(n)/3` is 3-integral, where `c₃(n)` counts the `i ≥ 0` with `⌊n/3^i⌋ ∈ {2,…,6}` or `⌊n/3^i⌋ ≥ 22`. So the power of 3 in the denominator of `h₂(n)` is known exactly, and `h₂(n) ∉ ℤ` whenever `3 ∤ c₃(n)`, in particular for `9·27^s ≤ n < 27^(s+1)`, every `s ≥ 0`. |
| `Wolstenholme.lean` | For a prime `p ≥ 5` and any `q`, `v_p(∑_{i=1}^{p-1} 1/(pq+i)) ≥ 2`. At `q = 0` this is Wolstenholme's theorem. Classical; not in Mathlib `v4.36.0`. |
| `PadicLawDefs.lean`, `PadicLaw.lean` | For a prime `p ≥ 5` carrying a finite certificate (`HarmonicCert`), and every `n`, `h₂(n) − lawMain p n` is `p`-integral. The terms of negative valuation are exactly `k ∈ {p−1, p²−1}·p^a`; modulo `p`-adic integers the term at `(p−1)p^a` is the same for every `a ≥ 1`, and the term at `(p²−1)p^a` is the same for every `a ≥ 0`. |
| `Cert5.lean`, `Cert13.lean` | The certificates at `5` and `13`, and the residues of the three terms the law depends on: `3, 13, 15` over `25` and `141, 167, 143` over `169`. |
| `Cover13.lean`, `Headline.lean` | `h₂(n) ∉ ℤ` for every `2 ≤ n < 12·13¹² = 279,577,021,469,772`, from the 13-adic law. |
| `Cover5and13.lean`, `HeadlineBig.lean` | `h₂(n) ∉ ℤ` for every `2 ≤ n < 4·5²¹⁵⁴`, from the laws at 5 and 13 together. The bound has 1507 decimal digits (about `1.5·10¹⁵⁰⁶`). |
| `Check.lean` | Restates the results independently of their proofs and guards their axioms. |

`Basic.lean` holds the definitions and a few valuation lemmas.

### How much this shows

`h₂` is strictly increasing and each step after `n = 1` is smaller than 1, so `h₂` can equal an integer `m` only at the first
`n` with `h₂(n) ≥ m`. Those crossings are at `n = 12` and `n = 2197`, then near `3·10⁹` (a rough estimate). The conjecture
is exactly the claim that no crossing is exact; away from a crossing, non-integrality is not the hard part.

The bounded range covers every crossing below `4·5²¹⁵⁴`, wherever exactly it lies. Since `h₂` grows like `log log n`,
that is the crossings for integer values up to roughly 9, by a rough estimate. It is still a bounded range: evidence,
not a proof. Going further needs a third prime with a certificate; no finite set of primes is expected to settle every `n`.

This subsection is commentary. The monotonicity argument, the crossing indices, and the fact that both laws are silent
exactly at `n = 4·5²¹⁵⁴` are computations or estimates, not Lean statements.

### Is it new?

To our knowledge the 3-adic law, the `p`-adic law and the bounded range are new; Wolstenholme's theorem is classical.
Checked on 2026-12-20:

* The abstracts of the paper and of its published version (College Math. J. 57 (2026) 193–205) describe numerical evidence
  and a conjecture only. The journal's full text was not opened.
* GitHub: the only other Lean file naming the problem was a statement with no proof.
* Zenodo: no record for "iterated harmonic numbers". arXiv: the source paper only. Left to Solve: no verified solution.

Several older papers on `p`-adic valuations of harmonic numbers could not be opened, so this is absence of evidence in a
limited search. `computations/iterated-harmonic/LITERATURE.md` lists what was and was not read.

### Computations

`computations/iterated-harmonic/` has the scripts and logs behind the numbers above: the bad terms and residues for
`p ∈ {5, 13, 17, 23, 41}`, two independent implementations that agree, and the predicted ranges.

## Building

Lean `v4.36.0`, Mathlib `v4.36.0`.

```
lake exe cache get
lake build
```

A clean build takes about half an hour beyond Mathlib's cache, most of it the kernel checking the certificates under
`Combinators/Min/Data/` (about 20 minutes; the pieces are chained by imports so that they are built one at a time, each
with a memory footprint of at most about 2.5 GB) and `Combinators/S4/Data/`. The build output for those certificates is
about 950 MB.

The files under `Combinators/Min/Data/` are generated, except `S4/Glue.lean`, which is written by hand. To regenerate
them (byte-identical): `python3 computations/combinators/min-design/gen_split.py gen 13` for `S₄` and the same with
`--rule=3` for `S₃`. The files under `Combinators/S4/Data/` come from `computations/combinators/s4/lean-design/gen_all.py`.

## Acknowledgement

The iterated-harmonic work began while reading [IKKNIGHT/S1-Proofs](https://github.com/IKKNIGHT/S1-Proofs), which studies the same conjecture
through a different `p`-adic reduction. The definitions of `W` and `h` in `Basic.lean` transcribe the paper and coincide
with that repository's. No other code and no commit history is shared with it.
