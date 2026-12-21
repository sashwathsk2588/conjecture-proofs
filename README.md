# conjecture-proofs

Lean 4 + Mathlib proofs about open conjectures.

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

**Not done.** `S₄ x y z w v → z (x w v) (y w v)`, the other open case, is not settled here.

`computations/combinators/s3/` has the written proof (`PROOF.md`) and the scripts that check each step by plain rewriting
and that search all terms with at most 17 leaves. Each of those reaches a normal form; since the rule is orthogonal and
non-erasing, the classical conservation theorem (weak normalisation implies strong) then says none has an infinite reduction,
so the smallest witness has between 18 and 26 leaves. That bound is computed and rests on a theorem not formalised here.

## Building

Lean `v4.36.0`, Mathlib `v4.36.0`.

```
lake exe cache get
lake build
```
