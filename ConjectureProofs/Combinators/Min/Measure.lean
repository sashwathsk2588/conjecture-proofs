import ConjectureProofs.Combinators.Min.Rule

/-!
# Increasing measures

* `S₄`: `leaves` strictly increases (the contractum has `leaves w + leaves v - 1 ≥ 1` more).
* `S₃`: `leaves` only weakly increases; it is unchanged exactly when `v = X`, and then the step
  `X x y z w X → x y (z X) (w X)` lowers `ldSum` by `leaves x + leaves y + 4`. Since
  `ldSum ≤ leaves²`, the measure `mu3 t = leaves t ^ 3 - ldSum t` strictly increases on every
  step. Tested exhaustively before proving: every step from every term with at most 13 leaves,
  66 691 steps, no failure (`computations/combinators/min-design/test_measure.py`).
-/

namespace SoleCombinator.Min
open Term

/-- The `S₃` measure. -/
def mu3 (t : Term) : ℕ := leaves t ^ 3 - ldSum t

/-- One `S₃` step: more leaves, or as many leaves and a smaller `ldSum`. -/
theorem step3_lex {a b : Term} (h : Step3 a b) :
    leaves a < leaves b ∨ (leaves a = leaves b ∧ ldSum b < ldSum a) := by
  induction h with
  | root x y z w v =>
    simp only [leaves, ldSum]
    have := leaves_pos x; have := leaves_pos y; have := leaves_pos z; have := leaves_pos w
    rcases Nat.lt_or_ge 1 (leaves v) with hv | hv
    · left; omega
    · have hv1 : leaves v = 1 := le_antisymm hv (leaves_pos v)
      have hvX := leaves_eq_one hv1
      subst hvX
      right; simp only [leaves, ldSum]; omega
  | appL a _ ih =>
    simp only [leaves, ldSum]; omega
  | appR f _ ih =>
    simp only [leaves, ldSum]; omega

theorem mu3_lt {a b : Term} (h : Step3 a b) : mu3 a < mu3 b := by
  unfold mu3
  have hsa := ldSum_le a; have hsb := ldSum_le b
  have hla := leaves_pos a
  rcases step3_lex h with hl | ⟨hl, hs⟩
  · -- `leaves a ^ 3 < leaves b ^ 3 - leaves b ^ 2`
    set p := leaves a; set q := leaves b
    have hq : p + 1 ≤ q := hl
    have h1 : p ^ 3 + q ^ 2 < q ^ 3 := by
      have h3 : q ^ 2 * (p + 1) ≤ q ^ 3 := by
        rw [pow_succ q 2]; exact Nat.mul_le_mul_left _ hq
      have h2 : (p + 1) ^ 2 * p ≤ q ^ 2 * p := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 2)
      have h4 : p ^ 3 < (p + 1) ^ 2 * p := by nlinarith
      nlinarith
    omega
  · rw [hl] at hsa ⊢
    have : leaves b ^ 2 ≤ leaves b ^ 3 := Nat.pow_le_pow_right (leaves_pos b) (by norm_num)
    omega

theorem leaves_lt4 {a b : Term} (h : Step4 a b) : leaves a < leaves b := by
  induction h with
  | root x y z w v =>
    simp only [leaves]
    have := leaves_pos w; have := leaves_pos v; omega
  | appL a _ ih => simp only [leaves]; omega
  | appR f _ ih => simp only [leaves]; omega

end SoleCombinator.Min
