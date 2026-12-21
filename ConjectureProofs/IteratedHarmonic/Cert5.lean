import ConjectureProofs.IteratedHarmonic.PadicLawDefs

/-!
# The harmonic certificate and the three residues at `p = 5`
-/

namespace IteratedHarmonic

namespace Cert5

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma h1_succ (n : ℕ) : h 1 (n + 1) = h 1 n + 1 / ((n + 1 : ℕ) : ℚ) := by
  rw [h_succ_n]; rfl

lemma h1_0 : h 1 0 = 0 := by simp [h]

lemma h1_1 : h 1 1 = 1 := by norm_num [h1_succ, h1_0]
lemma h1_2 : h 1 2 = 3 / 2 := by norm_num [h1_succ, h1_0]
lemma h1_3 : h 1 3 = 11 / 6 := by norm_num [h1_succ, h1_0]
lemma h1_4 : h 1 4 = 25 / 12 := by norm_num [h1_succ, h1_0]
lemma h1_20 : h 1 20 = 55835135 / 15519504 := by norm_num [h1_succ, h1_0]
lemma h1_24 : h 1 24 = 1347822955 / 356948592 := by norm_num [h1_succ, h1_0]

/-- `N / D` with `5 ∤ N`, `5 ∤ D` has valuation `0`. -/
lemma v_div_unit (N D : ℕ) (hN : ¬ 5 ∣ N) (hD : ¬ 5 ∣ D) :
    padicValRat 5 ((N : ℚ) / D) = 0 := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  rw [padicValRat.div (by exact_mod_cast hN0) (by exact_mod_cast hD0), padicValRat.of_nat,
    padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hN, multiplicity_eq_zero_of_not_dvd hD]
  simp

/-- `N / D` with `5 ∤ D` is `5`-integral. -/
lemma nn_div (N D : ℕ) (hD : ¬ 5 ∣ D) : 0 ≤ padicValRat 5 ((N : ℚ) / D) := by
  by_cases hN0 : N = 0
  · simp [hN0]
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  rw [padicValRat.div (by exact_mod_cast hN0) (by exact_mod_cast hD0), padicValRat.of_nat,
    padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hD]
  simp

lemma v_five_sq : padicValRat 5 (((5 : ℕ) : ℚ) ^ 2) = 2 := by
  have h5 : ((5 : ℕ) : ℚ) ≠ 0 := by norm_num
  rw [padicValRat.pow ((5 : ℕ) : ℚ)]
  have := padicValRat.self (p := 5) (by norm_num)
  simp at this ⊢
  omega

lemma W1 (k : ℕ) : W 1 k = k * h 1 k := by rw [W_succ]; rfl

lemma nn_neg_div (N D : ℕ) (hD : ¬ 5 ∣ D) : 0 ≤ padicValRat 5 (-((N : ℚ) / D)) := by
  rw [padicValRat.neg]; exact nn_div N D hD

end Cert5

-- `local instance` above ends with the `Cert5` namespace; the theorems below need it too.
local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

open Cert5

theorem harmonicCert_five : HarmonicCert 5 := by
  refine ⟨le_refl _, ?_, ?_, ?_⟩
  · intro r h1 h2
    interval_cases r
    · rw [h1_1, show (1 : ℚ) = ((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) by norm_num]
      exact v_div_unit _ _ (by norm_num) (by norm_num)
    · rw [h1_2, show (3 / 2 : ℚ) = ((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) by norm_num]
      exact v_div_unit _ _ (by norm_num) (by norm_num)
    · rw [h1_3, show (11 / 6 : ℚ) = ((11 : ℕ) : ℚ) / ((6 : ℕ) : ℚ) by norm_num]
      exact v_div_unit _ _ (by norm_num) (by norm_num)
  · rw [show 5 - 1 = 4 by rfl, h1_4]
    have : (25 / 12 : ℚ) = ((5 : ℕ) : ℚ) ^ 2 * (((1 : ℕ) : ℚ) / ((12 : ℕ) : ℚ)) := by norm_num
    have h5 : ((5 : ℕ) : ℚ) ^ 2 ≠ 0 := by norm_num
    have h12 : ((1 : ℕ) : ℚ) / ((12 : ℕ) : ℚ) ≠ 0 := by norm_num
    rw [this, padicValRat.mul h5 h12, v_five_sq, v_div_unit _ _ (by norm_num) (by norm_num)]
    simp
  · intro r hr
    rw [show 5 - 1 = 4 by rfl, h1_4]
    have hr' : r ≤ 3 := by omega
    interval_cases r
    · rw [h1_0, show (25 / 12 : ℚ) / ((5 : ℕ) : ℚ) ^ 2 + 0 = ((1 : ℕ) : ℚ) / ((12 : ℕ) : ℚ) by
        norm_num]
      exact v_div_unit _ _ (by norm_num) (by norm_num)
    · rw [h1_1, show (25 / 12 : ℚ) / ((5 : ℕ) : ℚ) ^ 2 + 1 = ((13 : ℕ) : ℚ) / ((12 : ℕ) : ℚ) by
        norm_num]
      exact v_div_unit _ _ (by norm_num) (by norm_num)
    · rw [h1_2, show (25 / 12 : ℚ) / ((5 : ℕ) : ℚ) ^ 2 + 3 / 2 = ((19 : ℕ) : ℚ) / ((12 : ℕ) : ℚ) by
        norm_num]
      exact v_div_unit _ _ (by norm_num) (by norm_num)
    · rw [h1_3, show (25 / 12 : ℚ) / ((5 : ℕ) : ℚ) ^ 2 + 11 / 6 = ((23 : ℕ) : ℚ) / ((12 : ℕ) : ℚ) by
        norm_num]
      exact v_div_unit _ _ (by norm_num) (by norm_num)

theorem res5_A : 0 ≤ padicValRat 5 (tA 5 - ((3 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) ^ 2) := by
  have : tA 5 - ((3 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) ^ 2 = 0 := by
    unfold tA
    norm_num [W1, h1_4]
  rw [this]; simp

theorem res5_alpha : 0 ≤ padicValRat 5 (tAlpha 5 - ((13 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) ^ 2) := by
  have : tAlpha 5 - ((13 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) ^ 2
      = -(((5651659 : ℕ) : ℚ) / ((11167027 : ℕ) : ℚ)) := by
    unfold tAlpha
    norm_num [W1, h1_20]
  rw [this]; exact nn_neg_div _ _ (by norm_num)

theorem res5_B : 0 ≤ padicValRat 5 (tB 5 - ((15 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) ^ 2) := by
  have : tB 5 - ((15 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) ^ 2
      = -(((158764183 : ℕ) : ℚ) / ((269564591 : ℕ) : ℚ)) := by
    unfold tB
    norm_num [W1, h1_24]
  rw [this]; exact nn_neg_div _ _ (by norm_num)

end IteratedHarmonic
