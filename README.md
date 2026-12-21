# conjecture-proofs

Lean 4 + Mathlib proofs about open conjectures.

**Rules this repo follows**

* A result counts only if Lean checks it with no `sorry`, and its main theorems depend only on the standard axioms
  `propext`, `Classical.choice` and `Quot.sound`. Each `Check.lean` fails the build if one picks up another.
* Finite computations go through the kernel (`decide`, `decide +kernel`). There is no `native_decide`.
* A bounded range, or a search that finds nothing, is reported as evidence, never as a proof of a conjecture.
* Each result says whether it is, to our knowledge, new.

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
and that search all terms with at most 17 leaves. Each of those reaches a normal form; since the rule is orthogonal and
non-erasing, the classical conservation theorem (weak normalisation implies strong) then says none has an infinite reduction,
so the smallest witness has between 18 and 26 leaves. That bound is computed and rests on a theorem not formalised here.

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

**Not shown.** That 26 leaves is the smallest witness. The search finds a normal form for every term with at most 13
leaves and leaves one 14-leaf term, `X X X (X X X) X X X X X X X X`, undecided within its limits. With the conservation
theorem (as for `S₃`, not formalised here) the smallest witness has between 14 and 26 leaves; whether that 14-leaf term
is one is not known.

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

## Acknowledgement

The iterated-harmonic work began while reading [IKKNIGHT/S1-Proofs](https://github.com/IKKNIGHT/S1-Proofs), which studies the same conjecture
through a different `p`-adic reduction. The definitions of `W` and `h` in `Basic.lean` transcribe the paper and coincide
with that repository's. No other code and no commit history is shared with it.
