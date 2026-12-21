import ConjectureProofs.IteratedHarmonic.Wolstenholme

/-!
# The `p`-adic law for `h₂` at a harmonic prime: shared definitions

Definitions only. They fix the statements proved in `PadicLaw.lean` (the law for any prime carrying a
`HarmonicCert`), `Cert5.lean` and `Cert13.lean` (the certificates and residues at `5` and `13`),
and `Cover13.lean` (the arithmetic showing the `13`-adic law is never silent below `12 · 13^12`).

For a prime `p ≥ 5` with a certificate, the terms `1/(k H_k)` of negative `p`-adic valuation are
exactly `k ∈ {p-1, p²-1} · p^a`. Modulo `p`-adic integers the term at `(p-1) p^a` is the same for
every `a ≥ 1`, and the term at `(p²-1) p^a` is the same for every `a ≥ 0`. So `h₂(n)` is congruent
to `lawMain p n`, a combination of three fixed terms with counting coefficients.
-/

namespace IteratedHarmonic
open Finset

/-- Number of `i ≥ 0` with `c ≤ ⌊n / p^i⌋`, that is, with `c · p^i ≤ n`. This reading needs `c ≥ 1`
and `p ≥ 2`; otherwise the bound `i ≤ n` in the definition is what stops the count. -/
def cnt (p c n : ℕ) : ℕ := ((range (n + 1)).filter fun i => c ≤ n / p ^ i).card

/-- The term `1/(k H_k)` of `h₂` at `k = p - 1`. -/
def tA (p : ℕ) : ℚ := 1 / W 1 (p - 1)

/-- The term `1/(k H_k)` of `h₂` at `k = p (p - 1)`. -/
def tAlpha (p : ℕ) : ℚ := 1 / W 1 (p * (p - 1))

/-- The term `1/(k H_k)` of `h₂` at `k = p² - 1`. -/
def tB (p : ℕ) : ℚ := 1 / W 1 (p ^ 2 - 1)

/-- Finite facts about harmonic numbers below `p` that make `p` behave like a harmonic prime:
`H_r` is a `p`-adic unit for `1 ≤ r ≤ p - 2`, `p²` exactly divides `H_{p-1}`, and
`H_{p-1}/p² + H_r` is a `p`-adic unit for every `r ≤ p - 2`. -/
structure HarmonicCert (p : ℕ) : Prop where
  five_le : 5 ≤ p
  unit_small : ∀ r, 1 ≤ r → r ≤ p - 2 → padicValRat p (h 1 r) = 0
  wol_exact : padicValRat p (h 1 (p - 1)) = 2
  no_child : ∀ r, r ≤ p - 2 → padicValRat p (h 1 (p - 1) / (p : ℚ) ^ 2 + h 1 r) = 0

/-- What `h₂(n)` is congruent to modulo `p`-adic integers. -/
def lawMain (p n : ℕ) : ℚ :=
  (if p - 1 ≤ n then tA p else 0) + (cnt p (p * (p - 1)) n : ℚ) * tAlpha p
    + (cnt p (p ^ 2 - 1) n : ℚ) * tB p

/-- The same combination with the three terms replaced by residues `rA, rα, rβ` (numerators over
`p²`). The law is silent at `n` exactly when `p²` divides this. -/
def st (p rA rα rβ n : ℕ) : ℕ :=
  (if p - 1 ≤ n then rA else 0) + cnt p (p * (p - 1)) n * rα + cnt p (p ^ 2 - 1) n * rβ

end IteratedHarmonic
