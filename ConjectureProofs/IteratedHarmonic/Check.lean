import ConjectureProofs.IteratedHarmonic.ThreeAdic
import ConjectureProofs.IteratedHarmonic.HeadlineBig
import ConjectureProofs.IteratedHarmonic.Cert5

/-!
# Acceptance check

This file proves nothing new. It restates the main results independently of the files that
prove them, so that a change to a statement in `ThreeAdic.lean`, `Wolstenholme.lean`,
`PadicLaw.lean` or the headline files breaks the build here. Each `example` below is the
statement as it was fixed before any proof was written, and each `#guard_msgs` block asserts
the axioms a theorem depends on.

Notation: `h 1 k` is the harmonic number `H_k` and `h 2 n = ∑_{k ≤ n} 1/(k H_k)` (`Basic.lean`).
-/

open Finset IteratedHarmonic

/-- `c3spec n` counts the `i ≥ 0` with `⌊n / 3^i⌋ ∈ {2,…,6}` or `⌊n / 3^i⌋ ≥ 22`. -/
example (n : ℕ) : c3spec n =
    ((range (n + 1)).filter fun i => (2 ≤ n / 3 ^ i ∧ n / 3 ^ i ≤ 6) ∨ 22 ≤ n / 3 ^ i).card := rfl

/-! ## The 3-adic law -/

example (n : ℕ) : 0 ≤ padicValRat 3 (h 2 n - (c3spec n : ℚ) / 3) := ThreeAdic.h2_mod n

example (n : ℕ) (hn : 2 ≤ n) (hc : c3spec n % 3 ≠ 0) :
    padicValRat 3 (h 2 n) = -1 := h2_three_adic_neg n hn hc

example (n : ℕ) (hn : 2 ≤ n) (hc : c3spec n % 3 = 0) :
    0 ≤ padicValRat 3 (h 2 n) := h2_three_adic_nonneg n hn hc

example (n : ℕ) (hn : 2 ≤ n) (hc : c3spec n % 3 ≠ 0) :
    ¬ ∃ z : ℤ, h 2 n = z := h2_not_int_of_c3 n hn hc

example (s n : ℕ) (h1 : 9 * 27 ^ s ≤ n) (h2 : n < 27 ^ (s + 1)) :
    ¬ ∃ z : ℤ, h 2 n = z := h2_not_int_range s n h1 h2

/-- A concrete instance: `h₂(12)` is not an integer. (`n = 12` is the first `n` with `h₂(n) ≥ 2`, by a
floating-point computation that is not part of this development.) -/
example : ¬ ∃ z : ℤ, h 2 12 = z := h2_not_int_range 0 12 (by norm_num) (by norm_num)

/-! ## Wolstenholme's theorem and the criterion for `(★)` -/

example (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (q : ℕ) :
    2 ≤ padicValRat p (∑ i ∈ Icc 1 (p - 1), 1 / ((p * q + i : ℕ) : ℚ)) :=
  wolstenholme_block p hp q

example (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    2 ≤ padicValRat p (h 1 (p - 1)) := wolstenholme_harmonic p hp

/-! ## The `p`-adic law at a harmonic prime, and the bounded range -/

example (p : ℕ) [Fact p.Prime] (hc : HarmonicCert p) (n : ℕ) :
    0 ≤ padicValRat p (h 2 n - lawMain p n) := padic_law p hc n

example (p : ℕ) [Fact p.Prime] (hc : HarmonicCert p) (rA rα rβ : ℕ)
    (hA : 0 ≤ padicValRat p (tA p - (rA : ℚ) / (p : ℚ) ^ 2))
    (hα : 0 ≤ padicValRat p (tAlpha p - (rα : ℚ) / (p : ℚ) ^ 2))
    (hB : 0 ≤ padicValRat p (tB p - (rβ : ℚ) / (p : ℚ) ^ 2))
    (n : ℕ) (hn : ¬ p ^ 2 ∣ st p rA rα rβ n) : ¬ ∃ z : ℤ, h 2 n = z :=
  h2_not_int_of_st p hc rA rα rβ hA hα hB n hn

example : HarmonicCert 13 := harmonicCert_thirteen
example : 0 ≤ padicValRat 13 (tA 13 - ((141 : ℕ) : ℚ) / ((13 : ℕ) : ℚ) ^ 2) := res13_A
example : 0 ≤ padicValRat 13 (tAlpha 13 - ((167 : ℕ) : ℚ) / ((13 : ℕ) : ℚ) ^ 2) := res13_alpha
example : 0 ≤ padicValRat 13 (tB 13 - ((143 : ℕ) : ℚ) / ((13 : ℕ) : ℚ) ^ 2) := res13_B

example : HarmonicCert 5 := harmonicCert_five
example : 0 ≤ padicValRat 5 (tA 5 - ((3 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) ^ 2) := res5_A
example : 0 ≤ padicValRat 5 (tAlpha 5 - ((13 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) ^ 2) := res5_alpha
example : 0 ≤ padicValRat 5 (tB 5 - ((15 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) ^ 2) := res5_B

example (n : ℕ) (h1 : 12 ≤ n) (h2 : n < 12 * 13 ^ 12) :
    ¬ 13 ^ 2 ∣ st 13 141 167 143 n := st13_not_dvd n h1 h2

/-- The bounded range: `h₂(n)` is not an integer for `2 ≤ n < 12 · 13^12 = 279577021469772`. -/
example (n : ℕ) (h2 : 2 ≤ n) (hn : n < 279577021469772) : ¬ ∃ z : ℤ, h 2 n = z :=
  h2_not_int_below n h2 (by norm_num; exact hn)

example (n : ℕ) (h4 : 4 ≤ n) (hn : n < 4 * 5 ^ 2154) :
    ¬ 5 ^ 2 ∣ st 5 3 13 15 n ∨ ¬ 13 ^ 2 ∣ st 13 141 167 143 n := st_cover_5_13 n h4 hn

/-- The larger bounded range: `h₂(n)` is not an integer for `2 ≤ n < 4 · 5^2154`. -/
example (n : ℕ) (h2 : 2 ≤ n) (hn : n < 4 * 5 ^ 2154) : ¬ ∃ z : ℤ, h 2 n = z :=
  h2_not_int_below_big n h2 hn

/-- info: 'IteratedHarmonic.h2_not_int_below_big' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h2_not_int_below_big

/-- info: 'IteratedHarmonic.padic_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms padic_law

/-- info: 'IteratedHarmonic.h2_not_int_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h2_not_int_below

/-! ## Axioms

Each check below fails the build unless the theorem depends on exactly `propext`, `Classical.choice`
and `Quot.sound`. -/

/-- info: 'IteratedHarmonic.h2_three_adic_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h2_three_adic_neg

/-- info: 'IteratedHarmonic.h2_three_adic_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h2_three_adic_nonneg

/-- info: 'IteratedHarmonic.h2_not_int_of_c3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h2_not_int_of_c3

/-- info: 'IteratedHarmonic.h2_not_int_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h2_not_int_range

/-- info: 'IteratedHarmonic.wolstenholme_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wolstenholme_block

/-- info: 'IteratedHarmonic.wolstenholme_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wolstenholme_harmonic
