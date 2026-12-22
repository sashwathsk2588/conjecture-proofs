# Lean notes for T14 (2026-12-21)

No proof of non-termination of T14 exists yet, so there is nothing to formalise as a theorem. This file
records two things:
* what *can* be formalised now with the existing `ConjectureProofs/Combinators/S4/` machinery;
* what a future non-termination proof would need on top of it.

## 1. Formalisable now (no new ideas needed)

**Statement.**

    theorem T14_reaches : Relation.TransGen Step4 T14 t30000      -- t30000 := denote of f_30000 in a context

This one is not worth much on its own. A version that is still useful is the *prefix*:

    theorem T14_to_f0 : Relation.ReflTransGen Step4 T14 (nf13 ⬝ X)       -- 45 steps

**Data.**
* `nf13` (48 DAG nodes) and `f0`.
* The certificate is a reduction certificate in the existing `Claims`/`Cert` format, generated the same
  way `gen_all.py` generates `CertB`. The prefix is 18 graph steps. A replay of the first `n` digits of
  `data14.json` costs about 4 graph steps per digit. Judging by `CertB`, which has 2 915 root steps,
  11 551 claims and takes 22.6 s in the kernel, a few thousand digits are within kernel range. 30 000
  digits (124 253 graph steps) would be about 40 times `CertB`, so expect minutes in the kernel and a
  large literal.

**Lemmas reused unchanged.** `Store`, `Claims`/`Cert.sound_asserts`, `Store.termEq_sound` (to match the
start node against the literal `T14`), Lemma L / `Reach4` composition.

## 2. If T14 is ever shown to reach an instance of `U a b c` with a, b, c ≠ X

The present development proves non-termination only for `U X X X`. Every valuation fixes
`a = b = c = X`: `σX = fun _ => X`, and `zv z` sends every variable outside 401..424 to `X`. To use the
schematic witness you would need the following.

1. **Valuations.** Replace `zv z` by `zvabc (a b c : Term) (z : ℕ → Term)`, sending variables 1, 2, 3 to
   `a, b, c`. Do the same for the valuation of `NP` and of the register map `R*`/`pe`/`c`. The constants
   `c i` (registers 1..26 of Σ) then become functions of `(a, b, c)`. So do `nest3`, `pe k` and `W`'s
   parameters `e4..e9`.
2. **Certificates.** None should need regenerating. U, T, C and B are already stored with `a, b, c` as
   store variables 1, 2, 3, and `Cert.sound_asserts` / `ICert.sound` hold for every valuation. What
   changes is the *bridge* lemmas, which currently discharge agreement facts like `agrees_z6` and
   `lvl_gen` with `simp [σX, zv]` and `rfl` at `X`. They need versions that keep variables 1..3 symbolic.
3. **Statements to generalise.**
   * `base_step : Reach4 (U ⬝ a ⬝ b ⬝ c) (Sig a b c z6)`.
   * `nest6_eq` at `(a, b, c)`.
   * `unitStar`, `inv_step` and `inv_base` over `Inv a b c`.
   * `not_acc_U : ∀ a b c, ¬ Acc … (U ⬝ a ⬝ b ⬝ c)`.

   The `Invariant.lean` argument is unchanged apart from carrying `(a, b, c)`.
4. **Closedness side conditions.** "c1..c26 closed" (no `z` variable) must stay "no variable in
   401..424". It must not become "no variable at all", because `a, b, c` now occur.
5. **Then.** `T14 →⁺ C[U a b c]` would be a new reduction certificate (as in §1) ending at a node that
   `Store.termEq_sound` / `ICert` identifies as `U ⬝ a ⬝ b ⬝ c`. Lemma L lifts it.

## 3. If T14 needs its own family (what the evidence points to)

`PROOF14.md` §3 suggests a multi-level counter: a hub `H b`, with `b` drawn from a grammar that
`H b →⁺ C[H b']` preserves. A formalisation would mirror `S4/`:
* a store with the hub registers `c2, c3, c4` (DAG 20, 58, 52) as constants;
* one schematic reduction certificate for each *kind* of hub-to-hub transition, with the parts of `b` that
  are not inspected as store variables;
* one `InstEq` certificate for each grammar rule;
* an inductive predicate, or one per counter level, in place of `NestOK`, with `Inv` := "`H b` with
  `b` in the grammar";
* the same `Good`/`Acc` glue as `Invariant.lean`.

None of these certificates exists yet, because the grammar has not been found.
