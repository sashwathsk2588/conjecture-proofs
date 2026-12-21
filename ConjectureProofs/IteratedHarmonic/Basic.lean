import Mathlib

/-!
# Iterated harmonic numbers: definitions and basic facts

Following Ash, Ash, Ash and Plaza (arXiv:2303.02832), the iterated harmonic numbers are

* `h_1(n) = ∑_{k ≤ n} 1/k`, the ordinary harmonic number, and
* `h_j(n) = ∑_{k ≤ n} 1 / (k · h_1(k) ⋯ h_{j-1}(k))` for `j ≥ 2`.

To keep the recursion first-order we introduce `W j k = k · h_1(k) ⋯ h_j(k)` (with `W 0 k = k`),
so that `h_j(n) = ∑_{k ≤ n} 1 / W (j-1) k`, and `W (j+1) k = W j k · h_{j+1}(k)`.

This file also records the elementary `p`-adic valuation facts about `padicValRat` that the
rest of the development uses repeatedly.
-/

namespace IteratedHarmonic
open Finset

/-- `W j k = k * h₁(k) * ⋯ * h_j(k)`; `W 0 k = k`. -/
def W : ℕ → ℕ → ℚ
  | 0, k => k
  | j + 1, k => W j k * ∑ i ∈ Icc 1 k, 1 / W j i

/-- The `j`-th iterated harmonic number. -/
def h (j n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, 1 / W (j - 1) k

lemma W_zero_eq (k : ℕ) : W 0 k = k := rfl

lemma W_succ (j k : ℕ) : W (j + 1) k = W j k * h (j + 1) k := rfl

lemma W_one_eq (k : ℕ) : W 1 k = k * h 1 k := by
  rw [W_succ, W_zero_eq]

lemma h_succ_n (j n : ℕ) : h j (n + 1) = h j n + 1 / W (j - 1) (n + 1) := by
  unfold h
  rw [Finset.sum_Icc_succ_top (by omega)]

private lemma W_pos (j : ℕ) : ∀ {k : ℕ}, 1 ≤ k → 0 < W j k := by
  induction j with
  | zero => intro k hk; rw [W_zero_eq]; exact_mod_cast hk
  | succ j ih =>
    intro k hk
    show 0 < W j k * ∑ i ∈ Icc 1 k, 1 / W j i
    refine mul_pos (ih hk) (Finset.sum_pos (fun i hi => ?_) ⟨1, by simp [hk]⟩)
    exact one_div_pos.mpr (ih (Finset.mem_Icc.mp hi).1)

private lemma W_at_one (j : ℕ) : W j 1 = 1 := by
  induction j with
  | zero => simp [W_zero_eq]
  | succ j ih => simp [W, ih]

lemma h_ge_one (j : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ h j n := by
  have h1 : (1 : ℚ) = 1 / W (j - 1) 1 := by rw [W_at_one]; norm_num
  calc (1 : ℚ) = 1 / W (j - 1) 1 := h1
    _ ≤ h j n := by
      unfold h
      exact Finset.single_le_sum (f := fun k => 1 / W (j - 1) k)
        (fun k hk => (one_div_pos.mpr (W_pos _ (Finset.mem_Icc.mp hk).1)).le)
        (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)

section padic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "v" => padicValRat p

lemma nn_add {q r : ℚ} (hq : 0 ≤ v q) (hr : 0 ≤ v r) : 0 ≤ v (q + r) := by
  by_cases h0 : q + r = 0
  · rw [h0]; simp
  · exact le_trans (le_min hq hr) (padicValRat.min_le_padicValRat_add h0)

lemma nn_sum (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i ∈ s, 0 ≤ v (f i)) :
    0 ≤ v (∑ i ∈ s, f i) :=
  Finset.sum_induction f (fun x => 0 ≤ v x) (fun _ _ => nn_add) (by simp) hf

lemma v_nat_of_not_dvd {k : ℕ} (hk : ¬ p ∣ k) : v (k : ℚ) = 0 := by
  rw [padicValRat.of_nat]
  exact_mod_cast padicValNat.eq_zero_of_not_dvd hk

lemma v_inv_nat_of_not_dvd {k : ℕ} (hk : ¬ p ∣ k) : 0 ≤ v (1 / (k : ℚ)) := by
  rw [one_div, padicValRat.inv, v_nat_of_not_dvd hk]; simp

end padic

end IteratedHarmonic
