import ConjectureProofs.IteratedHarmonic.Basic

/-!
# Wolstenholme's theorem, harmonic and block forms

For a prime `p ≥ 5` and any `q`, the block sum `∑_{i=1}^{p-1} 1/(pq+i)` has `p`-adic valuation
at least `2`. At `q = 0` this is Wolstenholme's theorem `p² ∣ numerator(H_{p-1})`.

*Proof.* Pair `i` with `p - i`:
`1/(pq+i) + 1/(pq+p-i) = p(2q+1) / ((pq+i)(pq+p-i))`, so twice the block is `p(2q+1)` times
`S = ∑ 1/((pq+i)(pq+p-i))`. Modulo `p` the denominators are `i(p-i) ≡ -i²`, and
`∑_{i=1}^{p-1} i⁻² = ∑_{x ∈ (ℤ/p)ˣ} x² = 0` for `p ≥ 5`, so `v_p(S) ≥ 1`.
The passage from "the residues of the reciprocals sum to `0`" to "`v_p ≥ 1`" is done by clearing
denominators (`one_le_v_sum_inv`).
-/

namespace IteratedHarmonic
open Finset

section helpers

variable {p : ℕ} [hp : Fact p.Prime]

local notation "v" => padicValRat p

/-- In `ZMod p` with `p ≥ 5`, `∑_{i=1}^{p-1} (i²)⁻¹ = 0`. -/
lemma zmod_sum_inv_sq (h5 : 5 ≤ p) : ∑ i ∈ Icc 1 (p - 1), (((i : ZMod p)) ^ 2)⁻¹ = 0 := by
  have hbij : ∑ i ∈ Icc 1 (p - 1), (((i : ZMod p)) ^ 2)⁻¹ =
      ∑ x : (ZMod p)ˣ, (((x : ZMod p)) ^ 2)⁻¹ := by
    symm
    refine Finset.sum_bij (fun a _ => (a : ZMod p).val) ?_ ?_ ?_ ?_
    · intro a _
      rw [Finset.mem_Icc]
      have h1 : (a : ZMod p).val ≠ 0 := (ZMod.val_ne_zero _).mpr a.ne_zero
      have h2 := ZMod.val_lt (a : ZMod p)
      omega
    · intro a _ b _ h
      exact Units.ext (ZMod.val_injective p h)
    · intro b hb
      rw [Finset.mem_Icc] at hb
      have hbp : b < p := by omega
      refine ⟨Units.mk0 (b : ZMod p) ?_, Finset.mem_univ _, ?_⟩
      · intro h
        rw [ZMod.natCast_eq_zero_iff] at h
        exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
      · simp [ZMod.val_cast_of_lt hbp]
    · intro a _
      simp
  rw [hbij]
  have hinv : ∀ x : (ZMod p)ˣ, (((x : ZMod p)) ^ 2)⁻¹ = ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 := by
    intro x
    rw [Units.val_inv_eq_inv_val, inv_pow]
  have hperm : ∑ x : (ZMod p)ˣ, ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 =
      ∑ x : (ZMod p)ˣ, ((x : ZMod p)) ^ 2 :=
    Equiv.sum_comp (Equiv.inv (ZMod p)ˣ) (fun x => ((x : (ZMod p)ˣ) : ZMod p) ^ 2)
  rw [Finset.sum_congr rfl (fun x _ => hinv x), hperm, FiniteField.sum_pow_units, ite_eq_right]
  rw [ZMod.card]
  intro hd
  have := Nat.le_of_dvd (by norm_num) hd
  omega

/-- Clearing denominators: if no `a i` is divisible by `p` and the reciprocals of the residues
sum to `0` in `ZMod p`, then the rational sum of reciprocals has valuation `≥ 1`. -/
lemma one_le_v_sum_inv (s : Finset ℕ) (a : ℕ → ℕ) (ha : ∀ i ∈ s, ¬ p ∣ a i)
    (hz : ∑ i ∈ s, ((a i : ℕ) : ZMod p)⁻¹ = 0) (hne : ∑ i ∈ s, 1 / ((a i : ℕ) : ℚ) ≠ 0) :
    1 ≤ v (∑ i ∈ s, 1 / ((a i : ℕ) : ℚ)) := by
  classical
  -- `P` is the common denominator and `N` the numerator: `(∑ 1 / a i) * P = N`.
  have ha0 : ∀ i ∈ s, a i ≠ 0 := fun i hi h0 => ha i hi (h0 ▸ dvd_zero p)
  have hPdvd : ¬ p ∣ ∏ i ∈ s, a i := by
    rw [Prime.dvd_finsetProd_iff (Nat.Prime.prime hp.out)]
    rintro ⟨i, hi, hd⟩
    exact ha i hi hd
  have hP0 : ((∏ i ∈ s, a i : ℕ) : ℚ) ≠ 0 := by
    have : ∏ i ∈ s, a i ≠ 0 := fun h0 => hPdvd (h0 ▸ dvd_zero p)
    exact_mod_cast this
  have hQ : (∑ i ∈ s, 1 / ((a i : ℕ) : ℚ)) * ((∏ i ∈ s, a i : ℕ) : ℚ) =
      ((∑ i ∈ s, ∏ j ∈ s.erase i, a j : ℕ) : ℚ) := by
    rw [Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mul_prod_erase s a hi, Nat.cast_mul]
    have : (a i : ℚ) ≠ 0 := by exact_mod_cast ha0 i hi
    field_simp
  have hZ : ((∑ i ∈ s, ∏ j ∈ s.erase i, a j : ℕ) : ZMod p) = 0 := by
    have hfac : ((∑ i ∈ s, ∏ j ∈ s.erase i, a j : ℕ) : ZMod p) =
        ((∏ i ∈ s, a i : ℕ) : ZMod p) * ∑ i ∈ s, ((a i : ℕ) : ZMod p)⁻¹ := by
      rw [Finset.mul_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.mul_prod_erase s a hi, Nat.cast_mul]
      have : (a i : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact ha i hi
      field_simp
    rw [hfac, hz, mul_zero]
  have hpN : p ∣ ∑ i ∈ s, ∏ j ∈ s.erase i, a j := (ZMod.natCast_eq_zero_iff _ p).mp hZ
  have hN0 : ∑ i ∈ s, ∏ j ∈ s.erase i, a j ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hQ
    exact hne ((mul_eq_zero.mp hQ).resolve_right hP0)
  have hvN : (1 : ℤ) ≤ v ((∑ i ∈ s, ∏ j ∈ s.erase i, a j : ℕ) : ℚ) := by
    rw [padicValRat.of_nat]
    exact_mod_cast one_le_multiplicity_of_dvd hN0 hpN
  have hvP : v ((∏ i ∈ s, a i : ℕ) : ℚ) = 0 := v_nat_of_not_dvd hPdvd
  have hmul := padicValRat.mul (p := p) hne hP0
  rw [hQ, hvP, add_zero] at hmul
  rw [← hmul]
  exact hvN

omit hp in
/-- The pairing identity: twice the block is `p(2q+1)` times the sum of the paired terms. -/
lemma two_mul_block (q : ℕ) :
    2 * ∑ i ∈ Icc 1 (p - 1), 1 / ((p * q + i : ℕ) : ℚ) =
      ((p : ℚ) * ((2 * q + 1 : ℕ) : ℚ)) *
        ∑ i ∈ Icc 1 (p - 1), 1 / (((p * q + i) * (p * q + (p - i)) : ℕ) : ℚ) := by
  have hrefl : ∑ i ∈ Icc 1 (p - 1), 1 / ((p * q + i : ℕ) : ℚ) =
      ∑ i ∈ Icc 1 (p - 1), 1 / ((p * q + (p - i) : ℕ) : ℚ) := by
    refine Finset.sum_nbij' (fun i => p - i) (fun i => p - i) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_Icc] at hi ⊢
      omega
    · intro i hi
      simp only [mem_Icc] at hi ⊢
      omega
    · intro i hi
      simp only [mem_Icc] at hi
      omega
    · intro i hi
      simp only [mem_Icc] at hi
      omega
    · intro i hi
      simp only [mem_Icc] at hi
      rw [show p - (p - i) = i by omega]
  rw [two_mul]
  nth_rewrite 2 [hrefl]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_Icc] at hi
  have h1 : ((p * q + i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show p * q + i ≠ 0 by omega)
  have h2 : ((p * q + (p - i) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (show p * q + (p - i) ≠ 0 by omega)
  have hAB : ((p * q + i : ℕ) : ℚ) + ((p * q + (p - i) : ℕ) : ℚ) =
      (p : ℚ) * ((2 * q + 1 : ℕ) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [Nat.cast_mul, ← hAB]
  field_simp
  ring

/-- The paired sum has valuation `≥ 1`. -/
lemma one_le_v_paired (h5 : 5 ≤ p) (q : ℕ) :
    1 ≤ v (∑ i ∈ Icc 1 (p - 1), 1 / (((p * q + i) * (p * q + (p - i)) : ℕ) : ℚ)) := by
  refine one_le_v_sum_inv (Icc 1 (p - 1)) (fun i => (p * q + i) * (p * q + (p - i))) ?_ ?_ ?_
  · intro i hi hd
    rw [mem_Icc] at hi
    rcases (Nat.Prime.dvd_mul hp.out).mp hd with h | h
    · have : p ∣ i := (Nat.dvd_add_right (dvd_mul_right p q)).mp h
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    · have : p ∣ p - i := (Nat.dvd_add_right (dvd_mul_right p q)).mp h
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  · have hres : ∀ i ∈ Icc 1 (p - 1),
        ((((p * q + i) * (p * q + (p - i)) : ℕ)) : ZMod p)⁻¹ = -(((i : ZMod p)) ^ 2)⁻¹ := by
      intro i hi
      rw [mem_Icc] at hi
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]
      simp only [ZMod.natCast_self, zero_mul, zero_add, zero_sub]
      rw [mul_neg, ← sq, inv_neg]
    rw [Finset.sum_congr rfl hres, Finset.sum_neg_distrib, zmod_sum_inv_sq h5, neg_zero]
  · apply ne_of_gt
    apply Finset.sum_pos
    · intro i hi
      rw [mem_Icc] at hi
      have hpos : 0 < (p * q + i) * (p * q + (p - i)) := Nat.mul_pos (by omega) (by omega)
      have : (0 : ℚ) < (((p * q + i) * (p * q + (p - i)) : ℕ) : ℚ) := by exact_mod_cast hpos
      positivity
    · exact ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩

end helpers

/-- **Wolstenholme, block form.** For a prime `p ≥ 5`, `v_p(∑_{i=1}^{p-1} 1/(pq+i)) ≥ 2`. -/
theorem wolstenholme_block (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (q : ℕ) :
    2 ≤ padicValRat p (∑ i ∈ Icc 1 (p - 1), 1 / ((p * q + i : ℕ) : ℚ)) := by
  have hpp : p.Prime := Fact.out
  have hBpos : 0 < ∑ i ∈ Icc 1 (p - 1), 1 / ((p * q + i : ℕ) : ℚ) := by
    apply Finset.sum_pos
    · intro i hi
      rw [mem_Icc] at hi
      have : (0 : ℚ) < ((p * q + i : ℕ) : ℚ) := by exact_mod_cast (show 0 < p * q + i by omega)
      positivity
    · exact ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hSv := one_le_v_paired hp q
  have hS0 : ∑ i ∈ Icc 1 (p - 1), 1 / (((p * q + i) * (p * q + (p - i)) : ℕ) : ℚ) ≠ 0 := by
    intro h0
    rw [h0, padicValRat.zero] at hSv
    omega
  have hE := two_mul_block (p := p) q
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have hq0 : ((2 * q + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show 2 * q + 1 ≠ 0 by omega)
  have hv2 : padicValRat p (2 : ℚ) = 0 := by
    have h2 : ¬ p ∣ 2 := fun hd => by
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    exact_mod_cast v_nat_of_not_dvd (p := p) h2
  have hL : padicValRat p (2 * ∑ i ∈ Icc 1 (p - 1), 1 / ((p * q + i : ℕ) : ℚ)) =
      padicValRat p (∑ i ∈ Icc 1 (p - 1), 1 / ((p * q + i : ℕ) : ℚ)) := by
    rw [padicValRat.mul (by norm_num) hBpos.ne', hv2, zero_add]
  have hqv : 0 ≤ padicValRat p ((2 * q + 1 : ℕ) : ℚ) := by
    rw [padicValRat.of_nat]
    exact Int.natCast_nonneg _
  rw [← hL, hE, padicValRat.mul (mul_ne_zero hp0 hq0) hS0, padicValRat.mul hp0 hq0,
    padicValRat.self hpp.one_lt]
  omega

/-- **Wolstenholme's theorem.** For a prime `p ≥ 5`, `v_p(H_{p-1}) ≥ 2`. -/
theorem wolstenholme_harmonic (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    2 ≤ padicValRat p (h 1 (p - 1)) := by
  have hblock := wolstenholme_block p hp 0
  have e : h 1 (p - 1) = ∑ i ∈ Icc 1 (p - 1), 1 / ((p * 0 + i : ℕ) : ℚ) := by
    unfold h
    simp only [show 1 - 1 = 0 from rfl, W_zero_eq, Nat.mul_zero, Nat.zero_add]
  rw [e]
  exact hblock

end IteratedHarmonic
