# S3 is NOT terminating

**Status: COUNTEREXAMPLE.** The expected result was a termination proof. It turned out to be false.
The 26-leaf term

    b b,   where   b = X (X X X) X (X X X X) (X X X X)

has an infinite S3 reduction. Every step of the argument below is elementary rewriting, and the
specific reductions were checked mechanically by a script that does not use the `apply` recursion
(`verify_infinite.py`, log in `verify_infinite.log`).

Calculus: terms are `X` and applications `t s`, with application associating to the left. There is
one rule, applicable at any position:

    S3:   X x y z w v  →  x y (z v) (w v)

---

## 1. Definitions (stated in Lean in `ConjectureProofs/Combinators/Defs.lean`)

* `inductive Term | X | app (t s : Term)`. Write `t s` for `app t s`. Application associates to the left.
* One-step reduction `Step : Term → Term → Prop` is the least relation with
  * `root  : Step (X x y z w v) (x y (z v) (w v))` for all `x y z w v`,
  * `left  : Step t t' → Step (t s) (t' s)`,
  * `right : Step s s' → Step (t s) (t s')`.
* `Sub s t` means `s` is a subterm of `t`, `t` included. It is the reflexive-transitive closure of
  "is the function or argument of".
* Abbreviations, all closed terms:
  * `P := X X X`
  * `Q := X X X X`
  * `b := X P X Q Q`, which is `X (X X X) X (X X X X) (X X X X)` (13 leaves)
  * `Q⁰ t := t`, `Qⁿ⁺¹ t := Q (Qⁿ t)`
  * `tₙ := b (Qⁿ b)`, so `t₀ = b b` (26 leaves) and `t₁ = b (Q b)` (30 leaves).

"Terminating" means that `Step` is well-founded in the reverse direction: no infinite chain
`u₀ → u₁ → …`. In Lean that is `WellFounded (flip Step)`, or `∀ t, Acc (flip Step) t`.

## 2. Lemmas

**Lemma 1 (Q-step).** For all `y z`: `Q y z → X X (X z) (y z)`, in one root step.

*Proof.* `Q y z` is syntactically `X X X X y z`, which is the left side with `x = y = z = X`,
`w := y` and `v := z`. Its contractum is `X X (X z) (y z)`. No induction is used; this is one
`Step.root`.

**Lemma 2 (b makes its argument self-apply).** For every term `x`:

    b x  →³  X X (X (Q x)) (X X (X (Q x)) (x (Q x)))

*Proof.* There are three explicit steps and no induction.
1. `b x = X P X Q Q x → P X (Q x) (Q x)` is a root step with `x:=P, y:=X, z:=Q, w:=Q, v:=x`.
2. `P X` is syntactically `X X X X = Q`, so `P X (Q x) (Q x) = Q (Q x) (Q x)`.
   By Lemma 1 with `y = z = Q x`, this steps to `X X (X (Q x)) ((Q x) (Q x))`.
3. `(Q x)(Q x) = Q x (Q x)`. By Lemma 1 with `y = x, z = Q x`, this steps to
   `X X (X (Q x)) (x (Q x))`. The step happens in the argument position of
   `X X (X (Q x)) □`, using `Step.right`.

Corollary: `Sub (x (Q x)) r` holds for the result `r`.

**Lemma 3 (Qⁿ passes its argument back to b).** For all `n : ℕ` and every term `z` there is `r`
with `(Qⁿ b) z →ⁿ r` and `Sub (b z) r`.

*Proof.* Induction on `n`.
* `n = 0`: take `r = b z` and zero steps.
* `n+1`: `(Qⁿ⁺¹ b) z = Q (Qⁿ b) z → X X (X z) ((Qⁿ b) z)` by Lemma 1. By the induction
  hypothesis, `(Qⁿ b) z →ⁿ r'` with `Sub (b z) r'`. Lift this through the context
  `X X (X z) □` with `Step.right`, one step at a time (an induction on the step count).
  The result is `X X (X z) r'`, and it contains `b z`.

**Lemma 4 (the chain).** For every `n : ℕ` there is `r` with `tₙ →^{n+3} r` and `Sub tₙ₊₁ r`.

*Proof.* Use Lemma 2 with `x = Qⁿ b`. It gives
`tₙ →³ X X (X (Qⁿ⁺¹ b)) (X X (X (Qⁿ⁺¹ b)) ((Qⁿ b)(Qⁿ⁺¹ b)))`.
Then use Lemma 3 with `z = Qⁿ⁺¹ b`, lifted through the context
`X X (X (Qⁿ⁺¹ b)) (X X (X (Qⁿ⁺¹ b)) □)`. It gives `n` more steps to a term that contains
`b (Qⁿ⁺¹ b) = tₙ₊₁`. There is no induction beyond what Lemmas 2 and 3 already contain.

**Lemma 5 (reduction of a subterm lifts).** If `Sub s t` and `s → s'`, then there is `t'` with
`t → t'` and `Sub s' t'`.

*Proof.* Induction on the derivation of `Sub s t`, that is, on the path from the root of `t` to the
occurrence of `s`. At each level use `Step.left` or `Step.right`. The same holds for `→⁺`, by
induction on the length of the reduction.

## 3. Theorem

**Theorem.** `t₀ = b b` has an infinite reduction, so S3 is not terminating. The same holds for
every `tₙ`, and for every term that contains some `tₙ` as a subterm.

*Proof.* Let `G(t) :⇔ ∃ n, Sub tₙ t`. If `G(t)`, then by Lemma 4 and Lemma 5 (for `→⁺`) there is
`t'` with `t →⁺ t'` and `G(t')`. Since `G(t₀)` holds, dependent choice gives an infinite
`→⁺`-chain, and so an infinite `→`-chain.

In Lean, avoid choice and argue by well-founded induction. Suppose `Acc (flip Step) t`. Then
`Acc (flip (TransGen Step)) t`, by `Acc.TransGen` or the corresponding Mathlib lemma. Prove
`∀ t, Acc (flip (TransGen Step)) t → ¬ G t` by `Acc.rec`, using the successor property above. ∎

**Why no small search found it.** This is not a *loop* `t →⁺ C[tσ]`. The argument of `b` grows
(`b (Qⁿ b) ⇝ b (Qⁿ⁺¹ b)`), so it is a non-looping infinite reduction, the kind that loop-detecting
termination provers do not find. The witness has 26 leaves, and the exhaustive search in the brief
stopped at 15. I extended that search to 17 (see §5).

## 4. Consequences for the brief's formulation (normal forms and `apply`)

**(a) The `apply` recursion is not well-founded. This proof is direct and uses no literature.**
Normal forms are written as argument lists: `Q = X[X,X,X]`, `Q a = X[X,X,X,a]`, and
`b = X[P, X, Q, Q]`.

* **R1.** For every normal `a`, the call `apply(b, a)` makes the call `apply(a, Q a)`.
  Unfolding gives: `r1 = apply(P,X) = Q` (3 args, no firing), `r2 = apply(Q,a) = Q a`,
  `r3 = apply(Q, Q a) = X[X,X,X,Q a]`, `r4 = Q a`. The call `apply(r3, r4)` fires, and its
  fourth-argument call is `apply(Q a, Q a)`. That call fires, and its fourth-argument call is
  `apply(a, Q a)`.
* **R2.** For all normal `c, d`, the call `apply(Q c, d)` fires and its fourth-argument call is
  `apply(c, d)`.
* So `apply(b, Qⁿ b) ⇝ apply(Qⁿ b, Qⁿ⁺¹ b) ⇝ apply(Qⁿ⁻¹ b, Qⁿ⁺¹ b) ⇝ … ⇝ apply(b, Qⁿ⁺¹ b)`.
  This is an infinite descending chain in the call relation, starting from `apply(b, b)`.
  The intended Lean proof (well-founded recursion on pairs of normal forms) therefore cannot
  exist. No well-founded measure on pairs of normal forms decreases along `apply`.

**(b) `b b` has no normal form.** This part relies on a literature theorem that I have not
re-proved here. For orthogonal, non-erasing TRSs, weak normalisation implies strong normalisation.
This is O'Donnell (1977), stated in Terese, *Term Rewriting Systems* (2003), as the "conservation"
or "Church's theorem for non-erasing orthogonal systems". Its hypotheses were checked:
* there is one left-linear rule;
* there are no critical pairs, because a nested occurrence of `X x y z w v` inside the left side
  would need a subterm with head `X` and 5 arguments, and the left side has none;
* every variable of the left side occurs on the right.

The theorem is not needed for the main claim, non-termination, which §3 proves outright. It would
need its own Lean proof if anyone formalises "no normal form".

## 5. The brief's "known" facts: what I checked

* Orthogonal and non-erasing: true, checked by inspection as in §4(b).
* Normal forms are exactly `X c₁…c_k` with `k ≤ 4` and each `cᵢ` normal: true. The spine head of
  every term is `X`, and a redex is exactly a spine prefix with head `X` and 5 arguments.
* "Every term with ≤ 15 leaves normalises": true, and I extended it to **≤ 17 leaves**.
  `search_min.py` enumerates the normal forms of all terms by size and is complete for terms.
  Up to 17 leaves it found no pair whose `apply` loops or exceeds 10⁵ firing calls
  (28.9M pairs at size 17, 21 s in total; see `search_min.log`). So **the smallest
  non-terminating term has between 18 and 26 leaves.** I did not pin it down further: size 18
  would need about 10⁸ stored normal forms. (Superseded: the smallest witness has exactly 22 leaves,
  see `min/README.md`.)
* Among self-applications `u u` with `u` normal and at most 13 leaves, `b` is the *only* one that
  does not finish under a budget of 20000 firing calls (`search_selfapp.log`).
* "Slow growth of normal forms suggests termination": this was misleading. The largest normal-form
  sizes (2, 3, 4, …, 48) are correct, but they say nothing about size 26.

## 6. Files (all in this directory)

| file | what it checks | result |
|---|---|---|
| `verify_infinite.py` / `.log` | Uses plain rewriting with all redex positions, not `apply`. Checks Lemma 1 on symbolic `y z`, and Lemma 2 on a symbolic `x` (the 3 steps are forced and the result is normal). Checks `b b →³ C[t₁]`. Checks Lemma 4 for n = 1..6 by exhaustive breadth-first search over **all** reduction sequences; the least step count is exactly n+3. | ALL CHECKS PASSED |
| `verify_apply_chain.py` / `.log` | Checks R1 for all normal `a` of size ≤ 9, R2 on 437 pairs, and the chain `apply(b,Qⁿb) ⇝ apply(b,Qⁿ⁺¹b)` for n = 0..5. The reference `apply(b,b)` does not return; it hits the recursion limit after about 10⁵ firing calls. | ALL CHECKS PASSED |
| `search_min.py` / `.log` | Exhaustive search for the smallest non-normalising term, complete for terms, up to 17 leaves. | none ≤ 17 |
| `search_selfapp.py` / `.log` | Runs `u u` for all 4-argument normal forms with ≤ 13 leaves. | only `b` |
| `s3lib.py` | Normal forms as tuples, the reference `apply`, and enumeration of normal forms by size. | (library) |

The mechanical checks cover finitely many instances. The lemmas themselves are proved for all
terms in §2, and those proofs are syntactic and short. The weakest link for formalisation is
Lemma 5 and the TransGen/Acc bookkeeping in §3, which are standard. They are now written and checked in `ConjectureProofs/Combinators/S3.lean`.
