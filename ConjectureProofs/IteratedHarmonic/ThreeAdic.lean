import ConjectureProofs.IteratedHarmonic.Basic

/-!
# Iterated harmonic numbers, `j = 2`: the 3-adic law

Let `H_k = h 1 k` and `h₂(n) = h 2 n = ∑_{k ≤ n} 1/(k H_k)`. With

`c3spec n = #{ i ≥ 0 : ⌊n / 3^i⌋ ∈ {2,…,6} or ⌊n / 3^i⌋ ≥ 22 }`,

we prove that `h₂(n) - c3spec n / 3` is 3-integral for every `n` (`ThreeAdic.h2_mod`). Hence
`v₃(h₂(n)) = -1` when `3 ∤ c3spec n`, and `h₂(n)` is 3-integral otherwise.

*Proof.* Write `R m = H_{3m} - H_m / 3` (the sum of `1/j` over `j ≤ 3m`, `3 ∤ j`). Pairing
`3i+1` with `3i+2` gives `v₃(R m) ≥ 1`, so `v₃(H_{3q+r}) = v₃(H_q) - 1` whenever
`v₃(H_q) ≤ 0` (and for `r = 0` whenever `v₃(H_q) ≤ 1`). By strong induction, `v₃(H_k) ≤ 0` for
all `k ≥ 1` except `k ∈ {2, 7, 22}`, where it is `1` (finite checks at `k = 8, 23, 67, 68`).
Therefore `v₃(k H_k) ≤ 1` always, the terms `t_k = 1/(k H_k)` with `3 ∤ k`, `k ∉ {2,7,22}` are
3-integral, and `t_{3m} - t_m = -R m / (H_{3m} · m · H_m)` is 3-integral. Since
`3 t_k ≡ 1, 2, 1 (mod 3)` at `k = 2, 7, 22`, we get
`h₂(n) ≡ h₂(⌊n/3⌋) + ([2 ≤ n] + 2[7 ≤ n] + [22 ≤ n]) / 3` modulo 3-integers, and `c3spec`
satisfies the matching recursion.
-/

namespace IteratedHarmonic
open Finset

/-- Number of `i ≥ 0` with `⌊n / 3^i⌋ ∈ {2,…,6}` or `⌊n / 3^i⌋ ≥ 22`. -/
def c3spec (n : ℕ) : ℕ :=
  ((range (n + 1)).filter fun i => (2 ≤ n / 3 ^ i ∧ n / 3 ^ i ≤ 6) ∨ 22 ≤ n / 3 ^ i).card

namespace ThreeAdic

local notation "v" => padicValRat 3

/-! ### Valuation helpers -/

lemma nn_mul {q r : ℚ} (hq : 0 ≤ v q) (hr : 0 ≤ v r) : 0 ≤ v (q * r) := by
  by_cases hq0 : q = 0
  · simp [hq0]
  by_cases hr0 : r = 0
  · simp [hr0]
  rw [padicValRat.mul hq0 hr0]; omega

lemma nn_nat (n : ℕ) : 0 ≤ v (n : ℚ) := zero_le_padicValRat_of_nat n

lemma three_ne : (3 : ℚ) ≠ 0 := by norm_num

lemma v_three : v (3 : ℚ) = 1 := by
  have h3 := padicValRat.self (p := 3) (by norm_num)
  exact_mod_cast h3

/-- A term of strictly smaller valuation determines the valuation of a sum. -/
lemma v_add_eq {a b : ℚ} (ha : a ≠ 0) (hb : b = 0 ∨ v a < v b) : v (a + b) = v a := by
  by_cases hb0 : b = 0
  · rw [hb0, add_zero]
  · have hlt : v a < v b := hb.resolve_left hb0
    have hab : a + b ≠ 0 := by
      intro h0
      have hba : b = -a := by linarith
      rw [hba, padicValRat.neg] at hlt
      exact lt_irrefl _ hlt
    exact padicValRat.add_eq_of_lt hab ha hb0 hlt

lemma nat_ne_zero {a : ℕ} (ha : ¬ 3 ∣ a) : (a : ℚ) ≠ 0 := by
  intro h0
  apply ha
  have : a = 0 := by exact_mod_cast h0
  rw [this]
  exact dvd_zero 3

lemma v_div_nat {a b : ℕ} (ha : ¬ 3 ∣ a) (hb : ¬ 3 ∣ b) : v ((a : ℚ) / b) = 0 := by
  rw [padicValRat.div (nat_ne_zero ha) (nat_ne_zero hb), v_nat_of_not_dvd ha,
    v_nat_of_not_dvd hb, sub_zero]

lemma v_three_mul_div_nat {a b : ℕ} (ha : ¬ 3 ∣ a) (hb : ¬ 3 ∣ b) :
    v (3 * (a : ℚ) / b) = 1 := by
  rw [padicValRat.div (mul_ne_zero three_ne (nat_ne_zero ha)) (nat_ne_zero hb),
    padicValRat.mul three_ne (nat_ne_zero ha), v_three, v_nat_of_not_dvd ha,
    v_nat_of_not_dvd hb, add_zero, sub_zero]

/-! ### Harmonic numbers: descent `H_{3q+r} = H_q / 3 + (3-integral)` -/

lemma h1_succ (n : ℕ) : h 1 (n + 1) = h 1 n + 1 / ((n + 1 : ℕ) : ℚ) := by
  rw [h_succ_n]; rfl

lemma h1_0 : h 1 0 = 0 := by simp [h]

lemma h1_pos {k : ℕ} (hk : 1 ≤ k) : 0 < h 1 k := lt_of_lt_of_le one_pos (h_ge_one 1 hk)

/-- `R m = H_{3m} - H_m / 3`, the sum of `1/j` over `j ≤ 3m` prime to `3`. -/
noncomputable def R (m : ℕ) : ℚ := h 1 (3 * m) - h 1 m / 3

lemma R_succ (m : ℕ) :
    R (m + 1) = R m + (1 / ((3 * m + 1 : ℕ) : ℚ) + 1 / ((3 * m + 2 : ℕ) : ℚ)) := by
  unfold R
  rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring]
  simp only [h1_succ]
  push_cast
  field_simp
  ring

lemma R_div_three_nn (m : ℕ) : 0 ≤ v (R m / 3) := by
  induction m with
  | zero => simp [R, h1_0]
  | succ m ih =>
    have e : R (m + 1) / 3 = R m / 3
        + ((2 * m + 1 : ℕ) : ℚ) * (1 / ((3 * m + 1 : ℕ) : ℚ)) * (1 / ((3 * m + 2 : ℕ) : ℚ)) := by
      rw [R_succ]; push_cast; field_simp; ring
    rw [e]
    exact nn_add ih (nn_mul (nn_mul (nn_nat _) (v_inv_nat_of_not_dvd (by omega)))
      (v_inv_nat_of_not_dvd (by omega)))

lemma one_le_v_R (m : ℕ) (hR : R m ≠ 0) : 1 ≤ v (R m) := by
  have hR3 := R_div_three_nn m
  rw [padicValRat.div hR three_ne, v_three] at hR3
  omega

lemma R_nn (m : ℕ) : 0 ≤ v (R m) := by
  by_cases hR : R m = 0
  · simp [hR]
  · have := one_le_v_R m hR; omega

lemma v_div_three {x : ℚ} (hx : x ≠ 0) : v (x / 3) = v x - 1 := by
  rw [padicValRat.div hx three_ne, v_three]

/-- `v₃(H_{3q}) = v₃(H_q) - 1` as soon as `v₃(H_q) ≤ 1`. -/
lemma vH_three_mul (q : ℕ) (hq : 1 ≤ q) (hv : v (h 1 q) ≤ 1) :
    v (h 1 (3 * q)) = v (h 1 q) - 1 := by
  have hH : h 1 q ≠ 0 := (h1_pos hq).ne'
  have e : h 1 (3 * q) = h 1 q / 3 + R q := by unfold R; ring
  have hv3 := v_div_three hH
  have hb : R q = 0 ∨ v (h 1 q / 3) < v (R q) := by
    by_cases hR : R q = 0
    · exact Or.inl hR
    · right; have := one_le_v_R q hR; omega
  rw [e, v_add_eq (div_ne_zero hH three_ne) hb, hv3]

/-- `v₃(H_{3q+r}) = v₃(H_q) - 1` as soon as `v₃(H_q) ≤ 0`. -/
lemma vH_desc (q r : ℕ) (hq : 1 ≤ q) (hr : r < 3) (hv : v (h 1 q) ≤ 0) :
    v (h 1 (3 * q + r)) = v (h 1 q) - 1 := by
  have hH : h 1 q ≠ 0 := (h1_pos hq).ne'
  have hv3 := v_div_three hH
  have key : ∃ b : ℚ, h 1 (3 * q + r) = h 1 q / 3 + b ∧ 0 ≤ v b := by
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
    · exact ⟨R q, by rw [add_zero]; unfold R; ring, R_nn q⟩
    · exact ⟨R q + 1 / ((3 * q + 1 : ℕ) : ℚ), by rw [h1_succ]; unfold R; ring,
        nn_add (R_nn q) (v_inv_nat_of_not_dvd (by omega))⟩
    · exact ⟨R q + 1 / ((3 * q + 1 : ℕ) : ℚ) + 1 / ((3 * q + 1 + 1 : ℕ) : ℚ),
        by rw [h1_succ, h1_succ]; unfold R; ring,
        nn_add (nn_add (R_nn q) (v_inv_nat_of_not_dvd (by omega)))
          (v_inv_nat_of_not_dvd (by omega))⟩
  obtain ⟨b, e, hb⟩ := key
  have hb' : b = 0 ∨ v (h 1 q / 3) < v b := by
    by_cases hb0 : b = 0
    · exact Or.inl hb0
    · right; omega
  rw [e, v_add_eq (div_ne_zero hH three_ne) hb', hv3]

/-! ### Explicit values -/

lemma h1_1 : h 1 1 = 1 := by norm_num [h1_succ, h1_0]
lemma h1_2 : h 1 2 = 3 / 2 := by norm_num [h1_succ, h1_0]
lemma h1_7 : h 1 7 = 363 / 140 := by norm_num [h1_succ, h1_0]
lemma h1_8 : h 1 8 = 761 / 280 := by norm_num [h1_succ, h1_0]
lemma h1_22 : h 1 22 = 19093197 / 5173168 := by norm_num [h1_succ, h1_0]
lemma h1_23 : h 1 23 = 444316699 / 118982864 := by norm_num [h1_succ, h1_0]
lemma h1_67 :
    h 1 67 = 14050874595745034300902316411 / 2933773379069966367528193600 := by
  norm_num [h1_succ, h1_0]
lemma h1_68 :
    h 1 68 = 14094018321907827923954201611 / 2933773379069966367528193600 := by
  norm_num [h1_succ, h1_0]

lemma vH_2 : v (h 1 2) = 1 := by
  rw [h1_2, show (3 / 2 : ℚ) = 3 * ((1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) by norm_num]
  exact v_three_mul_div_nat (by norm_num) (by norm_num)

lemma vH_7 : v (h 1 7) = 1 := by
  rw [h1_7, show (363 / 140 : ℚ) = 3 * ((121 : ℕ) : ℚ) / ((140 : ℕ) : ℚ) by norm_num]
  exact v_three_mul_div_nat (by norm_num) (by norm_num)

lemma vH_22 : v (h 1 22) = 1 := by
  rw [h1_22, show (19093197 / 5173168 : ℚ)
    = 3 * ((6364399 : ℕ) : ℚ) / ((5173168 : ℕ) : ℚ) by norm_num]
  exact v_three_mul_div_nat (by norm_num) (by norm_num)

lemma vH_8 : v (h 1 8) = 0 := by
  rw [h1_8, show (761 / 280 : ℚ) = ((761 : ℕ) : ℚ) / ((280 : ℕ) : ℚ) by norm_num]
  exact v_div_nat (by norm_num) (by norm_num)

lemma vH_23 : v (h 1 23) = 0 := by
  rw [h1_23, show (444316699 / 118982864 : ℚ)
    = ((444316699 : ℕ) : ℚ) / ((118982864 : ℕ) : ℚ) by norm_num]
  exact v_div_nat (by norm_num) (by norm_num)

lemma vH_67 : v (h 1 67) = 0 := by
  rw [h1_67, show (14050874595745034300902316411 / 2933773379069966367528193600 : ℚ)
    = ((14050874595745034300902316411 : ℕ) : ℚ)
      / ((2933773379069966367528193600 : ℕ) : ℚ) by norm_num]
  exact v_div_nat (by norm_num) (by norm_num)

lemma vH_68 : v (h 1 68) = 0 := by
  rw [h1_68, show (14094018321907827923954201611 / 2933773379069966367528193600 : ℚ)
    = ((14094018321907827923954201611 : ℕ) : ℚ)
      / ((2933773379069966367528193600 : ℕ) : ℚ) by norm_num]
  exact v_div_nat (by norm_num) (by norm_num)

/-! ### The valuation of every harmonic number -/

/-- `v₃(H_k) ≤ 0` for every `k ≥ 1` other than `2, 7, 22`. -/
lemma vH_le_zero :
    ∀ k : ℕ, 1 ≤ k → k ≠ 2 → k ≠ 7 → k ≠ 22 → v (h 1 k) ≤ 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk h2 h7 h22
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ k = 3 * q + r :=
      ⟨k / 3, k % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 3).symm⟩
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · have hr1 : r = 1 := by omega
      subst hr1
      rw [show 3 * 0 + 1 = 1 from rfl, h1_1]
      simp
    · by_cases hex : q = 2 ∨ q = 7 ∨ q = 22
      · have hq1 : v (h 1 q) = 1 := by
          rcases hex with rfl | rfl | rfl
          · exact vH_2
          · exact vH_7
          · exact vH_22
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
        · have e := vH_three_mul q hq (by omega)
          rw [add_zero]; omega
        · rcases hex with rfl | rfl | rfl
          · omega
          · omega
          · exact vH_67.le
        · rcases hex with rfl | rfl | rfl
          · exact vH_8.le
          · exact vH_23.le
          · exact vH_68.le
      · have hq0 : v (h 1 q) ≤ 0 := ih q (by omega) hq (by omega) (by omega) (by omega)
        rw [vH_desc q r hq hr hq0]; omega

lemma vH_le_one (k : ℕ) (hk : 1 ≤ k) : v (h 1 k) ≤ 1 := by
  by_cases h2 : k = 2
  · subst h2; exact vH_2.le
  by_cases h7 : k = 7
  · subst h7; exact vH_7.le
  by_cases h22 : k = 22
  · subst h22; exact vH_22.le
  have := vH_le_zero k hk h2 h7 h22
  omega

/-- `v₃(k H_k) ≤ 1` for every `k ≥ 1`. -/
lemma g_le_one : ∀ m : ℕ, 1 ≤ m → v (m : ℚ) + v (h 1 m) ≤ 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hd : 3 ∣ m
    · obtain ⟨q, rfl⟩ := hd
      have hq : 1 ≤ q := by omega
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have e1 : v ((3 * q : ℕ) : ℚ) = 1 + v (q : ℚ) := by
        rw [show ((3 * q : ℕ) : ℚ) = 3 * (q : ℚ) by push_cast; ring,
          padicValRat.mul three_ne hq0, v_three]
      have e2 := vH_three_mul q hq (vH_le_one q hq)
      have := ih q (by omega) hq
      omega
    · rw [v_nat_of_not_dvd hd]
      have := vH_le_one m hm
      omega

/-! ### The terms `t_k = 1 / (k H_k)` -/

lemma term_nn (k : ℕ) (hk : 1 ≤ k) (h3 : ¬ 3 ∣ k) (h2 : k ≠ 2) (h7 : k ≠ 7) (h22 : k ≠ 22) :
    0 ≤ v (1 / W 1 k) := by
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hH0 : h 1 k ≠ 0 := (h1_pos hk).ne'
  rw [W_one_eq, one_div, padicValRat.inv, padicValRat.mul hk0 hH0, v_nat_of_not_dvd h3]
  have := vH_le_zero k hk h2 h7 h22
  omega

/-- Stability: `t_{3m} - t_m` is 3-integral. -/
lemma stability (m : ℕ) (hm : 1 ≤ m) : 0 ≤ v (1 / W 1 (3 * m) - 1 / W 1 m) := by
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hH : h 1 m ≠ 0 := (h1_pos hm).ne'
  have hH3 : h 1 (3 * m) ≠ 0 := (h1_pos (by omega)).ne'
  have e : 1 / W 1 (3 * m) - 1 / W 1 m = -(R m) / (h 1 (3 * m) * ((m : ℚ) * h 1 m)) := by
    rw [W_one_eq, W_one_eq]
    unfold R
    push_cast
    field_simp
    ring
  rw [e]
  by_cases hR : R m = 0
  · simp [hR]
  · have h1 := one_le_v_R m hR
    have h2 := g_le_one m hm
    have h3 := vH_le_one m hm
    have h4 := vH_three_mul m hm h3
    rw [padicValRat.div (neg_ne_zero.mpr hR) (mul_ne_zero hH3 (mul_ne_zero hm0 hH)),
      padicValRat.neg, padicValRat.mul hH3 (mul_ne_zero hm0 hH), padicValRat.mul hm0 hH]
    omega

lemma res_2 : 0 ≤ v (1 / W 1 2 - 1 / 3) := by
  have e : 1 / W 1 2 - 1 / 3 = 0 := by rw [W_one_eq, h1_2]; norm_num
  rw [e]; simp

lemma res_7 : 0 ≤ v (1 / W 1 7 - 2 / 3) := by
  have e : 1 / W 1 7 - 2 / 3 = -(((74 : ℕ) : ℚ) * (1 / ((121 : ℕ) : ℚ))) := by
    rw [W_one_eq, h1_7]; norm_num
  rw [e, padicValRat.neg]
  exact nn_mul (nn_nat _) (v_inv_nat_of_not_dvd (by norm_num))

lemma res_22 : 0 ≤ v (1 / W 1 22 - 1 / 3) := by
  have e : 1 / W 1 22 - 1 / 3 = -(((2043085 : ℕ) : ℚ) * (1 / ((6364399 : ℕ) : ℚ))) := by
    rw [W_one_eq, h1_22]; norm_num
  rw [e, padicValRat.neg]
  exact nn_mul (nn_nat _) (v_inv_nat_of_not_dvd (by norm_num))

/-! ### The recursion for `h₂` -/

/-- `[2 ≤ n] + 2 [7 ≤ n] + [22 ≤ n]`: three times the polar part contributed by `k ∈ {2,7,22}`. -/
def e3 (n : ℕ) : ℕ :=
  (if 2 ≤ n then 1 else 0) + (if 7 ≤ n then 2 else 0) + (if 22 ≤ n then 1 else 0)

lemma h2_succ (n : ℕ) : h 2 (n + 1) = h 2 n + 1 / W 1 (n + 1) := h_succ_n 2 n

lemma h2_descent (n : ℕ) : 0 ≤ v (h 2 n - h 2 (n / 3) - (e3 n : ℚ) / 3) := by
  induction n with
  | zero => simp [h, e3]
  | succ n ih =>
    by_cases hd : 3 ∣ n + 1
    · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 2 := ⟨(n + 1) / 3 - 1, by omega⟩
      have e1 : (3 * m + 2 + 1) / 3 = m + 1 := by omega
      have e2 : (3 * m + 2) / 3 = m := by omega
      have e4 : e3 (3 * m + 2 + 1) = e3 (3 * m + 2) := by unfold e3; split_ifs <;> omega
      rw [e2] at ih
      have key : h 2 (3 * m + 2 + 1) - h 2 ((3 * m + 2 + 1) / 3) - (e3 (3 * m + 2 + 1) : ℚ) / 3
          = (h 2 (3 * m + 2) - h 2 m - (e3 (3 * m + 2) : ℚ) / 3)
            + (1 / W 1 (3 * (m + 1)) - 1 / W 1 (m + 1)) := by
        rw [e1, e4, h2_succ (3 * m + 2), h2_succ m, show 3 * m + 2 + 1 = 3 * (m + 1) by ring]
        ring
      rw [key]
      exact nn_add ih (stability (m + 1) (by omega))
    · have e1 : (n + 1) / 3 = n / 3 := by omega
      have key : h 2 (n + 1) - h 2 ((n + 1) / 3) - (e3 (n + 1) : ℚ) / 3
          = (h 2 n - h 2 (n / 3) - (e3 n : ℚ) / 3)
            + (1 / W 1 (n + 1) - ((e3 (n + 1) : ℚ) - (e3 n : ℚ)) / 3) := by
        rw [e1, h2_succ n]; ring
      rw [key]
      refine nn_add ih ?_
      by_cases h2 : n + 1 = 2
      · obtain rfl : n = 1 := by omega
        have e : ((e3 (1 + 1) : ℚ) - (e3 1 : ℚ)) / 3 = 1 / 3 := by norm_num [e3]
        rw [e]; exact res_2
      by_cases h7 : n + 1 = 7
      · obtain rfl : n = 6 := by omega
        have e : ((e3 (6 + 1) : ℚ) - (e3 6 : ℚ)) / 3 = 2 / 3 := by norm_num [e3]
        rw [e]; exact res_7
      by_cases h22 : n + 1 = 22
      · obtain rfl : n = 21 := by omega
        have e : ((e3 (21 + 1) : ℚ) - (e3 21 : ℚ)) / 3 = 1 / 3 := by norm_num [e3]
        rw [e]; exact res_22
      have e : e3 (n + 1) = e3 n := by unfold e3; split_ifs <;> omega
      rw [e, sub_self, zero_div, sub_zero]
      exact term_nn (n + 1) (by omega) hd h2 h7 h22

lemma c3spec_rec (n : ℕ) (hn : 1 ≤ n) :
    c3spec n = (if (2 ≤ n ∧ n ≤ 6) ∨ 22 ≤ n then 1 else 0) + c3spec (n / 3) := by
  have step : ((range n).filter fun i =>
        (2 ≤ n / 3 ^ (i + 1) ∧ n / 3 ^ (i + 1) ≤ 6) ∨ 22 ≤ n / 3 ^ (i + 1))
      = (range (n / 3 + 1)).filter fun i =>
        (2 ≤ n / 3 / 3 ^ i ∧ n / 3 / 3 ^ i ≤ 6) ∨ 22 ≤ n / 3 / 3 ^ i := by
    ext i
    have e : n / 3 ^ (i + 1) = n / 3 / 3 ^ i := by rw [pow_succ', Nat.div_div_eq_div_mul]
    simp only [mem_filter, mem_range, e]
    constructor
    · rintro ⟨-, hP⟩
      refine ⟨?_, hP⟩
      have hle : 3 ^ i ≤ n / 3 := by
        by_contra hlt
        rw [Nat.div_eq_of_lt (by omega)] at hP
        omega
      have : i < 3 ^ i := Nat.lt_pow_self (by norm_num)
      omega
    · rintro ⟨hi, hP⟩
      exact ⟨by omega, hP⟩
  have hL : c3spec n = ∑ i ∈ range (n + 1),
      (if (2 ≤ n / 3 ^ i ∧ n / 3 ^ i ≤ 6) ∨ 22 ≤ n / 3 ^ i then 1 else 0) :=
    Finset.card_filter _ _
  rw [hL, Finset.sum_range_succ', ← Finset.card_filter, step, pow_zero, Nat.div_one, add_comm]
  rfl

/-- **The 3-adic law, congruence form**: `h₂(n) ≡ c3spec n / 3` modulo 3-integers. -/
theorem h2_mod (n : ℕ) : 0 ≤ v (h 2 n - (c3spec n : ℚ) / 3) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have e : c3spec 0 = 0 := by decide
      simp [h, e]
    · have ih' := ih (n / 3) (by omega)
      have hd := h2_descent n
      have hrec := c3spec_rec n hn
      have he : e3 n = (if (2 ≤ n ∧ n ≤ 6) ∨ 22 ≤ n then 1 else 0)
          + 3 * (if 7 ≤ n then 1 else 0) := by
        unfold e3; split_ifs <;> omega
      generalize (if (2 ≤ n ∧ n ≤ 6) ∨ 22 ≤ n then 1 else 0 : ℕ) = a at hrec he
      generalize (if 7 ≤ n then 1 else 0 : ℕ) = b at he
      have key : h 2 n - (c3spec n : ℚ) / 3
          = (h 2 n - h 2 (n / 3) - (e3 n : ℚ) / 3)
            + (h 2 (n / 3) - (c3spec (n / 3) : ℚ) / 3) + (b : ℚ) := by
        rw [hrec, he]; push_cast; ring
      rw [key]
      exact nn_add (nn_add hd ih') (nn_nat b)

lemma c3spec_add27 (n : ℕ) (hn : 198 ≤ n) : c3spec n = 3 + c3spec (n / 27) := by
  have h1 := c3spec_rec n (by omega)
  have h2 := c3spec_rec (n / 3) (by omega)
  have h3 := c3spec_rec (n / 3 / 3) (by omega)
  rw [show n / 3 / 3 / 3 = n / 27 by omega] at h3
  split_ifs at h1 h2 h3 <;> omega

lemma c3spec_range :
    ∀ s n : ℕ, 9 * 27 ^ s ≤ n → n < 27 ^ (s + 1) → c3spec n % 3 ≠ 0 := by
  intro s
  induction s with
  | zero =>
    intro n h1 h2
    norm_num at h1 h2
    interval_cases n <;> decide
  | succ s ih =>
    intro n h1 h2
    have hpos : 0 < 27 ^ s := by positivity
    rw [pow_succ] at h1 h2
    have h198 : 198 ≤ n := by omega
    have := ih (n / 27) (by omega) (by omega)
    rw [c3spec_add27 n h198]
    omega

end ThreeAdic

/-! ### The frozen statements

The hypothesis `2 ≤ n` of the two laws is part of the frozen statements but is not needed:
`ThreeAdic.h2_mod` holds for every `n`, and `c3spec 0 = c3spec 1 = 0`. Hence the two
`linter.unusedVariables` overrides below. -/

set_option linter.unusedVariables false in
/-- **3-adic law, polar case.** If `3 ∤ c3spec n` then `v₃(h₂(n)) = -1`. -/
theorem h2_three_adic_neg (n : ℕ) (hn : 2 ≤ n) (hc : c3spec n % 3 ≠ 0) :
    padicValRat 3 (h 2 n) = -1 := by
  have hD := ThreeAdic.h2_mod n
  have hc3 : ¬ 3 ∣ c3spec n := by omega
  have hc0 := ThreeAdic.nat_ne_zero hc3
  have hv : padicValRat 3 ((c3spec n : ℚ) / 3) = -1 := by
    rw [ThreeAdic.v_div_three hc0, v_nat_of_not_dvd hc3]; norm_num
  have e : h 2 n = (c3spec n : ℚ) / 3 + (h 2 n - (c3spec n : ℚ) / 3) := by ring
  have hb : h 2 n - (c3spec n : ℚ) / 3 = 0
      ∨ padicValRat 3 ((c3spec n : ℚ) / 3) < padicValRat 3 (h 2 n - (c3spec n : ℚ) / 3) := by
    by_cases h0 : h 2 n - (c3spec n : ℚ) / 3 = 0
    · exact Or.inl h0
    · right; omega
  rw [e, ThreeAdic.v_add_eq (div_ne_zero hc0 ThreeAdic.three_ne) hb, hv]

set_option linter.unusedVariables false in
/-- **3-adic law, integral case.** If `3 ∣ c3spec n` then `h₂(n)` is 3-integral. -/
theorem h2_three_adic_nonneg (n : ℕ) (hn : 2 ≤ n) (hc : c3spec n % 3 = 0) :
    0 ≤ padicValRat 3 (h 2 n) := by
  have hD := ThreeAdic.h2_mod n
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hc
  have e : h 2 n = (h 2 n - (c3spec n : ℚ) / 3) + (k : ℚ) := by
    rw [hk]; push_cast; ring
  rw [e]
  exact nn_add hD (ThreeAdic.nn_nat k)

/-- If `3 ∤ c3spec n` then `h₂(n)` is not an integer. -/
theorem h2_not_int_of_c3 (n : ℕ) (hn : 2 ≤ n) (hc : c3spec n % 3 ≠ 0) :
    ¬ ∃ z : ℤ, h 2 n = z := by
  rintro ⟨z, hz⟩
  have hv := h2_three_adic_neg n hn hc
  rw [hz, padicValRat.of_int] at hv
  have := Int.natCast_nonneg (padicValInt 3 z)
  omega

/-- `h₂(n)` is not an integer for `9·27^s ≤ n < 27^(s+1)`. -/
theorem h2_not_int_range (s n : ℕ) (h1 : 9 * 27 ^ s ≤ n) (h2 : n < 27 ^ (s + 1)) :
    ¬ ∃ z : ℤ, h 2 n = z := by
  have hpos : 0 < 27 ^ s := by positivity
  exact h2_not_int_of_c3 n (by omega) (ThreeAdic.c3spec_range s n h1 h2)

end IteratedHarmonic
