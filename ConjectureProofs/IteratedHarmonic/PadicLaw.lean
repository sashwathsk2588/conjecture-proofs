import ConjectureProofs.IteratedHarmonic.PadicLawDefs

/-!
# The `p`-adic law for `h₂` at a prime carrying a `HarmonicCert`

Generalises `ThreeAdic.lean` from `p = 3` to a prime `p ≥ 5` with a finite certificate.
Notation: `v = padicValRat p`, `H k = h 1 k`, `t k = 1 / W 1 k`,
`R m = H (p m) - H m / p`.
-/

namespace IteratedHarmonic
open Finset

namespace PadicLaw

set_option linter.unusedSectionVars false

/-! ### Counting -/

lemma cnt_eq_sum (p c n M : ℕ) (hp2 : 2 ≤ p) (hc : 1 ≤ c) (hM : n + 1 ≤ M) :
    cnt p c n = ∑ i ∈ range M, (if c ≤ n / p ^ i then 1 else 0) := by
  have e : (∑ i ∈ range M, (if c ≤ n / p ^ i then 1 else 0)) =
      ((range M).filter fun i => c ≤ n / p ^ i).card := (Finset.card_filter _ _).symm
  rw [e]
  unfold cnt
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hi, h⟩
    exact ⟨by omega, h⟩
  · rintro ⟨hi, h⟩
    refine ⟨?_, h⟩
    have h1 : 1 ≤ n / p ^ i := le_trans hc h
    have h2 : 1 * p ^ i ≤ n := (Nat.le_div_iff_mul_le (pow_pos (by omega) i)).mp h1
    have h3 : i < p ^ i := Nat.lt_pow_self (by omega)
    omega

lemma cnt_rec (p c n : ℕ) (hp2 : 2 ≤ p) (hc : 1 ≤ c) (hn : 1 ≤ n) :
    cnt p c n = (if c ≤ n then 1 else 0) + cnt p c (n / p) := by
  have hlt : n / p < n := Nat.div_lt_self hn (by omega)
  rw [cnt_eq_sum p c n (n + 1) hp2 hc le_rfl, cnt_eq_sum p c (n / p) n hp2 hc (by omega),
    Finset.sum_range_succ']
  have e : ∀ i, n / p ^ (i + 1) = n / p / p ^ i := fun i => by
    rw [pow_succ', Nat.div_div_eq_div_mul]
  simp only [e, pow_zero, Nat.div_one]
  rw [add_comm]

lemma cnt_mul (p c n : ℕ) (hp2 : 2 ≤ p) (hc : 1 ≤ c) : cnt p (p * c) n = cnt p c (n / p) := by
  have hc' : 1 ≤ p * c := by nlinarith
  have hle : n / p ≤ n := Nat.div_le_self n p
  rw [cnt_eq_sum p (p * c) n (n + 1) hp2 hc' le_rfl,
    cnt_eq_sum p c (n / p) (n + 1) hp2 hc (by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpos : 0 < p ^ i := pow_pos (by omega) i
  have key : (p * c ≤ n / p ^ i) ↔ (c ≤ n / p / p ^ i) := by
    rw [Nat.le_div_iff_mul_le hpos, Nat.le_div_iff_mul_le hpos,
      Nat.le_div_iff_mul_le (by omega : 0 < p)]
    rw [show c * p ^ i * p = p * c * p ^ i by ring]
  exact if_congr key rfl rfl

lemma cnt_zero (p c : ℕ) (hc : 1 ≤ c) : cnt p c 0 = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  rw [Nat.zero_div]
  omega

/-! ### Valuation helpers -/

variable {p : ℕ} [hp : Fact p.Prime]

local notation "v" => padicValRat p

/-- `x = 0` or `k ≤ v x`. -/
abbrev Big (q : ℕ) [Fact q.Prime] (k : ℤ) (x : ℚ) : Prop := x = 0 ∨ k ≤ padicValRat q x

lemma Big.add {k : ℤ} {x y : ℚ} (hx : Big p k x) (hy : Big p k y) : Big p k (x + y) := by
  rcases hx with rfl | hx
  · rw [zero_add]; exact hy
  rcases hy with rfl | hy
  · rw [add_zero]; exact Or.inr hx
  by_cases h0 : x + y = 0
  · exact Or.inl h0
  · exact Or.inr (le_trans (le_min hx hy) (padicValRat.min_le_padicValRat_add h0))

lemma Big.neg {k : ℤ} {x : ℚ} (hx : Big p k x) : Big p k (-x) := by
  rcases hx with rfl | hx
  · left; simp
  · right; rwa [padicValRat.neg]

lemma Big.mono {k l : ℤ} {x : ℚ} (hkl : l ≤ k) (hx : Big p k x) : Big p l x := by
  rcases hx with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans hkl h)

lemma Big.mul_nn {k : ℤ} {x y : ℚ} (hx : Big p k x) (hy : 0 ≤ v y) : Big p k (x * y) := by
  by_cases hx0 : x = 0
  · left; simp [hx0]
  by_cases hy0 : y = 0
  · left; simp [hy0]
  right
  have hk := hx.resolve_left hx0
  rw [padicValRat.mul hx0 hy0]; omega

lemma Big.nn {k : ℤ} {x : ℚ} (hk : 0 ≤ k) (hx : Big p k x) : 0 ≤ v x := by
  rcases hx with rfl | h
  · simp
  · omega

lemma Big.sum {k : ℤ} (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i ∈ s, Big p k (f i)) :
    Big p k (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Big.add (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))

lemma nn_mul {q r : ℚ} (hq : 0 ≤ v q) (hr : 0 ≤ v r) : 0 ≤ v (q * r) := by
  by_cases hq0 : q = 0
  · simp [hq0]
  by_cases hr0 : r = 0
  · simp [hr0]
  rw [padicValRat.mul hq0 hr0]; omega

omit hp in
lemma nn_nat (n : ℕ) : 0 ≤ v (n : ℚ) := zero_le_padicValRat_of_nat n

lemma p_ne : (p : ℚ) ≠ 0 := by
  exact_mod_cast hp.out.ne_zero

lemma v_p : v (p : ℚ) = 1 := padicValRat.self hp.out.one_lt

lemma v_div_p {x : ℚ} (hx : x ≠ 0) : v (x / p) = v x - 1 := by
  rw [padicValRat.div hx p_ne, v_p]

lemma Big.p_mul {y : ℚ} (hy : 0 ≤ v y) : Big p 1 ((p : ℚ) * y) := by
  by_cases hy0 : y = 0
  · left; simp [hy0]
  right
  rw [padicValRat.mul p_ne hy0, v_p]; omega

lemma Big.div_p {k : ℤ} {x : ℚ} (hx : Big p k x) : Big p (k - 1) (x / p) := by
  by_cases h0 : x = 0
  · left; simp [h0]
  · right
    have := hx.resolve_left h0
    rw [v_div_p h0]; omega

/-- If `x - a` is `Big (v a + 1)`, then `x` has the valuation of `a ≠ 0`. -/
lemma v_eq_of_big {a x : ℚ} (ha : a ≠ 0) (h : Big p (v a + 1) (x - a)) : v x = v a := by
  have e : x = a + (x - a) := by ring
  by_cases hb : x - a = 0
  · have : x = a := by linarith
    rw [this]
  · have hb' := h.resolve_left hb
    have hx : x ≠ 0 := by
      intro hx0
      have h2 : x - a = -a := by rw [hx0]; ring
      rw [h2, padicValRat.neg] at hb'
      omega
    have hlt : v a < v (x - a) := by omega
    have hne : a + (x - a) ≠ 0 := by rw [← e]; exact hx
    calc v x = v (a + (x - a)) := by rw [← e]
      _ = v a := padicValRat.add_eq_of_lt hne ha hb hlt

lemma not_dvd_of_lt {i : ℕ} (h1 : 1 ≤ i) (h2 : i < p) : ¬ p ∣ i := by
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  omega

lemma not_dvd_add {m i : ℕ} (hi : ¬ p ∣ i) : ¬ p ∣ p * m + i :=
  fun h => hi ((Nat.dvd_add_right (dvd_mul_right p m)).mp h)

/-! ### Harmonic numbers -/

omit hp in
lemma h1_succ (n : ℕ) : h 1 (n + 1) = h 1 n + 1 / ((n + 1 : ℕ) : ℚ) := by
  rw [h_succ_n]; rfl

lemma h1_0 : h 1 0 = 0 := by
  simp [h]

lemma h1_pos {k : ℕ} (hk : 1 ≤ k) : 0 < h 1 k := lt_of_lt_of_le one_pos (h_ge_one 1 hk)

lemma h1_eq_sum (r : ℕ) : h 1 r = ∑ i ∈ Icc 1 r, 1 / (i : ℚ) := by
  unfold h; simp only [show 1 - 1 = 0 from rfl, W_zero_eq]

omit hp in
lemma h1_add (a r : ℕ) : h 1 (a + r) = h 1 a + ∑ i ∈ Icc 1 r, 1 / ((a + i : ℕ) : ℚ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← add_assoc, h1_succ, ih, Finset.sum_Icc_succ_top (by omega)]
    push_cast
    ring

lemma sq_sub_one (hp1 : 1 ≤ p) : p ^ 2 - 1 = p * (p - 1) + (p - 1) := by
  have h1 : p ^ 2 = p * (p - 1) + (p - 1) + 1 := by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [hq]; simp only [Nat.add_sub_cancel]; ring
  omega

lemma thresholds (hp5 : 5 ≤ p) : p - 1 < p * (p - 1) ∧ p * (p - 1) < p ^ 2 - 1 := by
  have h1 := sq_sub_one (p := p) (by omega)
  have h2 : 2 * (p - 1) ≤ p * (p - 1) := Nat.mul_le_mul_right _ (by omega)
  constructor <;> omega

/-- `R m = H (p m) - H m / p`. -/
noncomputable def R (p m : ℕ) : ℚ := h 1 (p * m) - h 1 m / p

lemma R_zero : R p 0 = 0 := by
  simp [R, h1_0]

lemma R_succ (m : ℕ) :
    R p (m + 1) = R p m + ∑ i ∈ Icc 1 (p - 1), 1 / ((p * m + i : ℕ) : ℚ) := by
  have hp1 : 1 ≤ p := hp.out.one_le
  have hpq : (p : ℚ) ≠ 0 := p_ne
  have e : p * (m + 1) = p * m + (p - 1) + 1 := by
    have : p * (m + 1) = p * m + p := by ring
    omega
  have hN : (m : ℚ) + 1 ≠ 0 := by positivity
  have hc : ((p * m + (p - 1) + 1 : ℕ) : ℚ) = (p : ℚ) * ((m : ℚ) + 1) := by
    rw [← e]; push_cast; ring
  unfold R
  rw [e, h1_succ (p * m + (p - 1)), h1_add (p * m) (p - 1), h1_succ m]
  push_cast at hc ⊢
  rw [hc]
  field_simp
  ring

/-! ### Step 1: Wolstenholme at every block -/

lemma R_big (hp5 : 5 ≤ p) (m : ℕ) : Big p 2 (R p m) := by
  induction m with
  | zero => left; exact R_zero
  | succ m ih => rw [R_succ]; exact Big.add ih (Or.inr (wolstenholme_block p hp5 m))

lemma block_big (hp5 : 5 ≤ p) (m : ℕ) :
    Big p 2 (h 1 (p * m + (p - 1)) - h 1 m / p) := by
  have e : h 1 (p * m + (p - 1)) - h 1 m / p
      = R p m + ∑ i ∈ Icc 1 (p - 1), 1 / ((p * m + i : ℕ) : ℚ) := by
    rw [h1_add]; unfold R; ring
  rw [e]
  exact Big.add (R_big hp5 m) (Or.inr (wolstenholme_block p hp5 m))

/-! ### Step 2: `H (p m + r) ≡ H m / p + H r` modulo `Big 1` -/

lemma term_diff (m i : ℕ) (h1 : 1 ≤ i) (h2 : i < p) :
    Big p 1 (1 / ((p * m + i : ℕ) : ℚ) - 1 / (i : ℚ)) := by
  have hi : ¬ p ∣ i := not_dvd_of_lt h1 h2
  have hpm := not_dvd_add (m := m) hi
  have hi0 : (i : ℚ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
  have hpm0 : (p : ℚ) * m + i ≠ 0 := by
    have : ((p * m + i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show p * m + i ≠ 0 by omega)
    push_cast at this
    exact this
  have e : 1 / ((p * m + i : ℕ) : ℚ) - 1 / (i : ℚ)
      = (p : ℚ) * (-((m : ℚ) * (1 / (i : ℚ)) * (1 / ((p * m + i : ℕ) : ℚ)))) := by
    push_cast
    field_simp
    ring
  rw [e]
  refine Big.p_mul ?_
  rw [padicValRat.neg]
  exact nn_mul (nn_mul (nn_nat m) (v_inv_nat_of_not_dvd hi)) (v_inv_nat_of_not_dvd hpm)

lemma step2 (hp5 : 5 ≤ p) (m r : ℕ) (hr : r < p) :
    Big p 1 (h 1 (p * m + r) - h 1 m / p - h 1 r) := by
  have e : h 1 (p * m + r) - h 1 m / p - h 1 r
      = R p m + ∑ i ∈ Icc 1 r, (1 / ((p * m + i : ℕ) : ℚ) - 1 / (i : ℚ)) := by
    rw [h1_add, h1_eq_sum r, Finset.sum_sub_distrib]; unfold R; ring
  rw [e]
  refine Big.add ((R_big hp5 m).mono (by norm_num)) (Big.sum _ _ fun i hi => ?_)
  rw [mem_Icc] at hi
  exact term_diff m i hi.1 (by omega)

/-! ### Step 3: descent -/

lemma vH_desc (hp5 : 5 ≤ p) (q r : ℕ) (hq : 1 ≤ q) (hr : r < p) (hv : v (h 1 q) ≤ 0) :
    v (h 1 (p * q + r)) = v (h 1 q) - 1 := by
  have hH : h 1 q ≠ 0 := (h1_pos hq).ne'
  have hpa : h 1 q / p ≠ 0 := div_ne_zero hH (p_ne (p := p))
  have hv' := v_div_p (p := p) hH
  have hxa : h 1 (p * q + r) - h 1 q / p
      = R p q + ∑ i ∈ Icc 1 r, 1 / ((p * q + i : ℕ) : ℚ) := by
    rw [h1_add]; unfold R; ring
  have hb : 0 ≤ v (R p q + ∑ i ∈ Icc 1 r, 1 / ((p * q + i : ℕ) : ℚ)) := by
    refine nn_add ((R_big hp5 q).nn (by norm_num)) (nn_sum _ _ fun i hi => ?_)
    rw [mem_Icc] at hi
    exact v_inv_nat_of_not_dvd (not_dvd_add (not_dvd_of_lt hi.1 (by omega)))
  have hbig : Big p (v (h 1 q / p) + 1) (h 1 (p * q + r) - h 1 q / p) :=
    Or.inr (by rw [hxa]; omega)
  rw [v_eq_of_big hpa hbig, hv']

/-- `v (H a) = v (H m) - 1` whenever `H a - H m / p` is `Big 2` and `v (H m) ≤ 2`. -/
lemma vH_of_big {m a : ℕ} (hm : 1 ≤ m) (hv : v (h 1 m) ≤ 2)
    (ha : Big p 2 (h 1 a - h 1 m / p)) : v (h 1 a) = v (h 1 m) - 1 := by
  have hH : h 1 m ≠ 0 := (h1_pos hm).ne'
  have hpa : h 1 m / p ≠ 0 := div_ne_zero hH (p_ne (p := p))
  have hv' := v_div_p (p := p) hH
  have hbig : Big p (v (h 1 m / p) + 1) (h 1 a - h 1 m / p) := ha.mono (by omega)
  rw [v_eq_of_big hpa hbig, hv']

lemma vH_p_mul (hp5 : 5 ≤ p) {m : ℕ} (hm : 1 ≤ m) (hv : v (h 1 m) ≤ 2) :
    v (h 1 (p * m)) = v (h 1 m) - 1 :=
  vH_of_big (a := p * m) hm hv (R_big hp5 m)

/-! ### Step 4: classification -/

lemma vH_alpha (hc : HarmonicCert p) : v (h 1 (p * (p - 1))) = 1 := by
  have hp5 := hc.five_le
  have hw := hc.wol_exact
  rw [vH_p_mul hp5 (by omega : 1 ≤ p - 1) hw.le, hw]
  norm_num

lemma vH_beta (hc : HarmonicCert p) : v (h 1 (p ^ 2 - 1)) = 1 := by
  have hp5 := hc.five_le
  have hw := hc.wol_exact
  rw [sq_sub_one (by omega : 1 ≤ p),
    vH_of_big (m := p - 1) (by omega : 1 ≤ p - 1) hw.le (block_big hp5 (p - 1)), hw]
  norm_num

lemma vH_le_zero (hc : HarmonicCert p) :
    ∀ k : ℕ, 1 ≤ k → k ≠ p - 1 → k ≠ p * (p - 1) → k ≠ p ^ 2 - 1 → v (h 1 k) ≤ 0 := by
  have hp5 := hc.five_le
  have hsq := sq_sub_one (p := p) (by omega)
  have hpR : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
  have hH1 : h 1 (p - 1) ≠ 0 := (h1_pos (by omega)).ne'
  have hApos : 0 < h 1 (p - 1) / (p : ℚ) ^ 2 := div_pos (h1_pos (by omega)) (pow_pos hpR 2)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hA hAl hB
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < p ∧ k = p * q + r :=
      ⟨k / p, k % p, Nat.mod_lt _ (by omega), (Nat.div_add_mod k p).symm⟩
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp only [Nat.mul_zero, Nat.zero_add] at hk hA ⊢
      rw [hc.unit_small r hk (by omega)]
    · by_cases hqA : q = p - 1
      · subst hqA
        have hr1 : 1 ≤ r := by
          by_contra hr0
          exact hAl (by omega)
        have hr2 : r ≤ p - 2 := by
          by_contra hr0
          exact hB (by omega)
        have hvr := hc.unit_small r hr1 hr2
        have hHr : h 1 r ≠ 0 := (h1_pos hr1).ne'
        have hbig : Big p (v (h 1 r) + 1) (h 1 (p * (p - 1) + r) - h 1 r) := by
          have e : h 1 (p * (p - 1) + r) - h 1 r
              = (h 1 (p * (p - 1) + r) - h 1 (p - 1) / p - h 1 r) + h 1 (p - 1) / p := by ring
          rw [hvr, e]
          refine (Big.add (step2 hp5 (p - 1) r hr) (Or.inr ?_)).mono (by norm_num)
          rw [v_div_p hH1, hc.wol_exact]
          norm_num
        have := v_eq_of_big hHr hbig
        omega
      · by_cases hq2 : q = p * (p - 1) ∨ q = p ^ 2 - 1
        · have hFq : Big p 2 (h 1 q - h 1 (p - 1) / p) := by
            rcases hq2 with h | h
            · rw [h]; exact R_big hp5 (p - 1)
            · rw [h, sq_sub_one (by omega : 1 ≤ p)]; exact block_big hp5 (p - 1)
          have hbq : Big p 1 (h 1 q / p - h 1 (p - 1) / (p : ℚ) ^ 2) := by
            have e : h 1 q / p - h 1 (p - 1) / (p : ℚ) ^ 2 = (h 1 q - h 1 (p - 1) / p) / p := by
              ring
            rw [e]
            exact hFq.div_p.mono (by norm_num)
          by_cases hrp : r = p - 1
          · subst hrp
            have hbk := block_big hp5 q
            have hA0 : v (h 1 (p - 1) / (p : ℚ) ^ 2) = 0 := by
              have := hc.no_child 0 (by omega)
              rwa [h1_0, add_zero] at this
            have hbig : Big p (v (h 1 (p - 1) / (p : ℚ) ^ 2) + 1)
                (h 1 (p * q + (p - 1)) - h 1 (p - 1) / (p : ℚ) ^ 2) := by
              have e : h 1 (p * q + (p - 1)) - h 1 (p - 1) / (p : ℚ) ^ 2
                  = (h 1 (p * q + (p - 1)) - h 1 q / p)
                    + (h 1 q / p - h 1 (p - 1) / (p : ℚ) ^ 2) := by ring
              rw [hA0, e]
              exact (Big.add (hbk.mono (by norm_num)) hbq).mono (by norm_num)
            have := v_eq_of_big hApos.ne' hbig
            omega
          · have hrle : r ≤ p - 2 := by omega
            have hs2 := step2 hp5 q r hr
            have hHr0 : 0 ≤ h 1 r := by
              rcases Nat.eq_zero_or_pos r with rfl | h0
              · rw [h1_0]
              · exact (h1_pos h0).le
            have hapos : 0 < h 1 (p - 1) / (p : ℚ) ^ 2 + h 1 r := add_pos_of_pos_of_nonneg hApos hHr0
            have hva : v (h 1 (p - 1) / (p : ℚ) ^ 2 + h 1 r) = 0 := hc.no_child r hrle
            have hbig : Big p (v (h 1 (p - 1) / (p : ℚ) ^ 2 + h 1 r) + 1)
                (h 1 (p * q + r) - (h 1 (p - 1) / (p : ℚ) ^ 2 + h 1 r)) := by
              have e : h 1 (p * q + r) - (h 1 (p - 1) / (p : ℚ) ^ 2 + h 1 r)
                  = (h 1 (p * q + r) - h 1 q / p - h 1 r)
                    + (h 1 q / p - h 1 (p - 1) / (p : ℚ) ^ 2) := by ring
              rw [hva, e]
              exact (Big.add hs2 hbq).mono (by norm_num)
            have := v_eq_of_big hapos.ne' hbig
            omega
        · push Not at hq2
          have hqk : q < p * q + r := by nlinarith
          have hq0 := ih q hqk hq hqA hq2.1 hq2.2
          rw [vH_desc hp5 q r hq hr hq0]
          omega

lemma vH_le_two (hc : HarmonicCert p) (k : ℕ) (hk : 1 ≤ k) : v (h 1 k) ≤ 2 := by
  by_cases hA : k = p - 1
  · rw [hA]; exact hc.wol_exact.le
  by_cases hAl : k = p * (p - 1)
  · rw [hAl]; have := vH_alpha hc; omega
  by_cases hB : k = p ^ 2 - 1
  · rw [hB]; have := vH_beta hc; omega
  have := vH_le_zero hc k hk hA hAl hB
  omega

/-! ### Step 5: `g k = v k + v (H k)` -/

lemma g_le_two (hc : HarmonicCert p) : ∀ m : ℕ, 1 ≤ m → v (m : ℚ) + v (h 1 m) ≤ 2 := by
  have hp5 := hc.five_le
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hd : p ∣ m
    · obtain ⟨q, rfl⟩ := hd
      have hq : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with rfl | h0
        · simp at hm
        · exact h0
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have e1 : v ((p * q : ℕ) : ℚ) = 1 + v (q : ℚ) := by
        rw [show ((p * q : ℕ) : ℚ) = (p : ℚ) * (q : ℚ) by push_cast; ring,
          padicValRat.mul p_ne hq0, v_p]
      have e2 := vH_p_mul hp5 hq (vH_le_two hc q hq)
      have hlt : q < p * q := by nlinarith
      have := ih q hlt hq
      omega
    · rw [v_nat_of_not_dvd hd]
      have := vH_le_two hc m hm
      omega

lemma vH_le_one_of (hc : HarmonicCert p) {m : ℕ} (hm : 1 ≤ m) (hnd : ¬ p ∣ m)
    (hne : m ≠ p - 1) : v (h 1 m) ≤ 1 := by
  by_cases hB : m = p ^ 2 - 1
  · rw [hB]; have := vH_beta hc; omega
  by_cases hAl : m = p * (p - 1)
  · exact absurd (by rw [hAl]; exact dvd_mul_right p (p - 1)) hnd
  · have := vH_le_zero hc m hm hne hAl hB
    omega

/-! ### Step 6: terms -/

lemma term_nn (hc : HarmonicCert p) (k : ℕ) (hk : 1 ≤ k) (hnd : ¬ p ∣ k) (hA : k ≠ p - 1)
    (hB : k ≠ p ^ 2 - 1) : 0 ≤ v (1 / W 1 k) := by
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hH0 : h 1 k ≠ 0 := (h1_pos hk).ne'
  have hAl : k ≠ p * (p - 1) := fun h => hnd (by rw [h]; exact dvd_mul_right p (p - 1))
  rw [W_one_eq, one_div, padicValRat.inv, padicValRat.mul hk0 hH0, v_nat_of_not_dvd hnd]
  have := vH_le_zero hc k hk hA hAl hB
  omega

/-! ### Step 7: stability -/

lemma stability (hc : HarmonicCert p) (m : ℕ) (hm : 1 ≤ m) (hne : m ≠ p - 1) :
    0 ≤ v (1 / W 1 (p * m) - 1 / W 1 m) := by
  have hp5 := hc.five_le
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hH : h 1 m ≠ 0 := (h1_pos hm).ne'
  have hpm1 : 1 ≤ p * m := by nlinarith
  have hH3 : h 1 (p * m) ≠ 0 := (h1_pos hpm1).ne'
  have hpq : (p : ℚ) ≠ 0 := p_ne
  have e : 1 / W 1 (p * m) - 1 / W 1 m = -(R p m) / (h 1 (p * m) * ((m : ℚ) * h 1 m)) := by
    rw [W_one_eq, W_one_eq]
    unfold R
    push_cast
    field_simp
    ring
  rw [e]
  by_cases hR : R p m = 0
  · rw [hR]; simp
  · have h1 : 2 ≤ v (R p m) := (R_big hp5 m).resolve_left hR
    have h2 := vH_le_two hc m hm
    have h3 := g_le_two hc m hm
    have h4 := vH_p_mul hp5 hm h2
    rw [padicValRat.div (neg_ne_zero.mpr hR) (mul_ne_zero hH3 (mul_ne_zero hm0 hH)),
      padicValRat.neg, padicValRat.mul hH3 (mul_ne_zero hm0 hH), padicValRat.mul hm0 hH]
    by_cases hd : p ∣ m
    · have h6 : 1 ≤ v (m : ℚ) := by
        rw [padicValRat.of_nat]
        have := one_le_multiplicity_of_dvd (p := p) (by omega) hd
        exact_mod_cast this
      omega
    · have h5 := vH_le_one_of hc hm hd hne
      have h7 := v_nat_of_not_dvd hd (p := p)
      omega

/-! ### Step 8: recursion -/

/-- The polar part contributed at level `n`. -/
noncomputable def E (p n : ℕ) : ℚ :=
  (if p - 1 ≤ n then tA p else 0) + (if p * (p - 1) ≤ n then tAlpha p - tA p else 0)
    + (if p ^ 2 - 1 ≤ n then tB p else 0)

lemma E_succ_same (hp5 : 5 ≤ p) (n : ℕ) (h1 : n + 1 ≠ p - 1) (h2 : n + 1 ≠ p * (p - 1))
    (h3 : n + 1 ≠ p ^ 2 - 1) : E p (n + 1) = E p n := by
  have t := thresholds hp5
  unfold E
  split_ifs <;> first | (exfalso; omega) | ring

lemma E_succ_A (hp5 : 5 ≤ p) (n : ℕ) (h : n + 1 = p - 1) : E p (n + 1) = E p n + tA p := by
  have t := thresholds hp5
  unfold E
  split_ifs <;> first | (exfalso; omega) | ring

lemma E_succ_alpha (hp5 : 5 ≤ p) (n : ℕ) (h : n + 1 = p * (p - 1)) :
    E p (n + 1) = E p n + (tAlpha p - tA p) := by
  have t := thresholds hp5
  unfold E
  split_ifs <;> first | (exfalso; omega) | ring

lemma E_succ_B (hp5 : 5 ≤ p) (n : ℕ) (h : n + 1 = p ^ 2 - 1) :
    E p (n + 1) = E p n + tB p := by
  have t := thresholds hp5
  unfold E
  split_ifs <;> first | (exfalso; omega) | ring

lemma E_zero (hp5 : 5 ≤ p) : E p 0 = 0 := by
  have t := thresholds hp5
  unfold E
  have h1 : ¬ p - 1 ≤ 0 := by omega
  have h2 : ¬ p * (p - 1) ≤ 0 := by omega
  have h3 : ¬ p ^ 2 - 1 ≤ 0 := by omega
  simp [h1, h2, h3]

lemma not_dvd_A (hp5 : 5 ≤ p) : ¬ p ∣ p - 1 := not_dvd_of_lt (by omega) (by omega)

lemma not_dvd_B (hp5 : 5 ≤ p) : ¬ p ∣ p ^ 2 - 1 := by
  intro hd
  rw [sq_sub_one (by omega : 1 ≤ p)] at hd
  exact not_dvd_A hp5 ((Nat.dvd_add_right (dvd_mul_right p (p - 1))).mp hd)

lemma h2_succ (n : ℕ) : h 2 (n + 1) = h 2 n + 1 / W 1 (n + 1) := h_succ_n 2 n

lemma h2_descent (hc : HarmonicCert p) (n : ℕ) : 0 ≤ v (h 2 n - h 2 (n / p) - E p n) := by
  have hp5 := hc.five_le
  have hpos : 0 < p := by omega
  induction n with
  | zero =>
    rw [E_zero hp5]
    simp [h]
  | succ n ih =>
    by_cases hd : p ∣ n + 1
    · obtain ⟨M, hM⟩ := hd
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by
        rcases Nat.eq_zero_or_pos M with rfl | h0
        · simp at hM
        · omega⟩
      have hmul : p * (M' + 1) = p * M' + p := by ring
      have hn : n = p * M' + (p - 1) := by omega
      have e2 : n / p = M' := by
        rw [hn, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega)]
        rfl
      have e1 : (n + 1) / p = M' + 1 := by
        rw [hM]; exact Nat.mul_div_cancel_left _ hpos
      rw [e2] at ih
      have key : h 2 (n + 1) - h 2 ((n + 1) / p) - E p (n + 1)
          = (h 2 n - h 2 M' - E p n)
            + (1 / W 1 (n + 1) - 1 / W 1 (M' + 1) - (E p (n + 1) - E p n)) := by
        rw [e1, h2_succ n, h2_succ M']; ring
      rw [key]
      refine nn_add ih ?_
      by_cases hMA : M' + 1 = p - 1
      · have hα : n + 1 = p * (p - 1) := by rw [hM, hMA]
        have ha : 1 / W 1 (n + 1) = tAlpha p := by rw [hα]; rfl
        have hb : 1 / W 1 (M' + 1) = tA p := by rw [hMA]; rfl
        rw [E_succ_alpha hp5 n hα, ha, hb]
        have : tAlpha p - tA p - (E p n + (tAlpha p - tA p) - E p n) = 0 := by ring
        rw [this]; simp
      · have h1 : n + 1 ≠ p - 1 := fun h0 => not_dvd_A hp5 (h0 ▸ ⟨M' + 1, hM⟩)
        have h2 : n + 1 ≠ p * (p - 1) := fun h0 => hMA (by
          have : p * (M' + 1) = p * (p - 1) := by rw [← hM, h0]
          exact Nat.eq_of_mul_eq_mul_left hpos this)
        have h3 : n + 1 ≠ p ^ 2 - 1 := fun h0 => not_dvd_B hp5 (h0 ▸ ⟨M' + 1, hM⟩)
        rw [E_succ_same hp5 n h1 h2 h3, sub_self, sub_zero, hM]
        exact stability hc (M' + 1) (by omega) hMA
    · have e1 : (n + 1) / p = n / p := Nat.succ_div_of_not_dvd hd
      have key : h 2 (n + 1) - h 2 ((n + 1) / p) - E p (n + 1)
          = (h 2 n - h 2 (n / p) - E p n) + (1 / W 1 (n + 1) - (E p (n + 1) - E p n)) := by
        rw [e1, h2_succ n]; ring
      rw [key]
      refine nn_add ih ?_
      by_cases hA : n + 1 = p - 1
      · have ha : 1 / W 1 (n + 1) = tA p := by rw [hA]; rfl
        rw [E_succ_A hp5 n hA, ha]
        have : tA p - (E p n + tA p - E p n) = 0 := by ring
        rw [this]; simp
      by_cases hB : n + 1 = p ^ 2 - 1
      · have ha : 1 / W 1 (n + 1) = tB p := by rw [hB]; rfl
        rw [E_succ_B hp5 n hB, ha]
        have : tB p - (E p n + tB p - E p n) = 0 := by ring
        rw [this]; simp
      have hAl : n + 1 ≠ p * (p - 1) := fun h0 => hd (by rw [h0]; exact dvd_mul_right p (p - 1))
      rw [E_succ_same hp5 n hA hAl hB, sub_self, sub_zero]
      exact term_nn hc (n + 1) (by omega) hd hA hB

/-! ### Step 9: counting and the law -/

lemma lawMain_zero (hp5 : 5 ≤ p) : lawMain p 0 = 0 := by
  have t := thresholds hp5
  unfold lawMain
  have h1 : ¬ p - 1 ≤ 0 := by omega
  rw [cnt_zero p _ (by omega), cnt_zero p _ (by omega)]
  simp [h1]

lemma lawMain_rec (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n) :
    lawMain p n = E p n + lawMain p (n / p) := by
  have t := thresholds hp5
  have hp2 : 2 ≤ p := by omega
  have hc1 : 1 ≤ p * (p - 1) := by omega
  have hc2 : 1 ≤ p ^ 2 - 1 := by omega
  have e : (p - 1 ≤ n / p) ↔ (p * (p - 1) ≤ n) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < p), mul_comm]
  unfold lawMain E
  rw [cnt_rec p _ n hp2 hc1 hn, cnt_rec p _ n hp2 hc2 hn]
  push_cast
  simp only [e]
  split_ifs <;> ring

end PadicLaw

open PadicLaw in
/-- **The `p`-adic law.** -/
theorem padic_law (p : ℕ) [Fact p.Prime] (hc : HarmonicCert p) (n : ℕ) :
    0 ≤ padicValRat p (h 2 n - lawMain p n) := by
  have hp5 := hc.five_le
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [lawMain_zero hp5]; simp [h]
    · have ih' := ih (n / p) (Nat.div_lt_self hn (by omega))
      have hd := h2_descent hc n
      have key : h 2 n - lawMain p n
          = (h 2 n - h 2 (n / p) - E p n) + (h 2 (n / p) - lawMain p (n / p)) := by
        rw [lawMain_rec hp5 n hn]; ring
      rw [key]
      exact nn_add hd ih'

open PadicLaw in
theorem h2_not_int_of_st (p : ℕ) [Fact p.Prime] (hc : HarmonicCert p) (rA rα rβ : ℕ)
    (hA : 0 ≤ padicValRat p (tA p - (rA : ℚ) / (p : ℚ) ^ 2))
    (hα : 0 ≤ padicValRat p (tAlpha p - (rα : ℚ) / (p : ℚ) ^ 2))
    (hB : 0 ≤ padicValRat p (tB p - (rβ : ℚ) / (p : ℚ) ^ 2))
    (n : ℕ) (hn : ¬ p ^ 2 ∣ st p rA rα rβ n) : ¬ ∃ z : ℤ, h 2 n = z := by
  rintro ⟨z, hz⟩
  have hd := padic_law p hc n
  have hp2q : (p : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 p_ne
  have e : lawMain p n - (st p rA rα rβ n : ℚ) / (p : ℚ) ^ 2
      = (if p - 1 ≤ n then tA p - (rA : ℚ) / (p : ℚ) ^ 2 else 0)
        + (cnt p (p * (p - 1)) n : ℚ) * (tAlpha p - (rα : ℚ) / (p : ℚ) ^ 2)
        + (cnt p (p ^ 2 - 1) n : ℚ) * (tB p - (rβ : ℚ) / (p : ℚ) ^ 2) := by
    unfold lawMain st
    push_cast
    split_ifs <;> ring
  have hl : 0 ≤ padicValRat p (lawMain p n - (st p rA rα rβ n : ℚ) / (p : ℚ) ^ 2) := by
    rw [e]
    refine nn_add (nn_add ?_ (nn_mul (nn_nat _) hα)) (nn_mul (nn_nat _) hB)
    split_ifs
    · exact hA
    · simp
  have htot : 0 ≤ padicValRat p (h 2 n - (st p rA rα rβ n : ℚ) / (p : ℚ) ^ 2) := by
    have := nn_add hd hl
    rwa [show h 2 n - lawMain p n + (lawMain p n - (st p rA rα rβ n : ℚ) / (p : ℚ) ^ 2)
      = h 2 n - (st p rA rα rβ n : ℚ) / (p : ℚ) ^ 2 by ring] at this
  rw [hz] at htot
  have hz0 : 0 ≤ padicValRat p (z : ℚ) := by
    rw [padicValRat.of_int]; exact Int.natCast_nonneg _
  have hs : 0 ≤ padicValRat p ((st p rA rα rβ n : ℚ) / (p : ℚ) ^ 2) := by
    have := nn_add hz0 (show 0 ≤ padicValRat p (-((z : ℚ) - (st p rA rα rβ n : ℚ) / (p : ℚ) ^ 2))
      by rwa [padicValRat.neg])
    rwa [show (z : ℚ) + -((z : ℚ) - (st p rA rα rβ n : ℚ) / (p : ℚ) ^ 2)
      = (st p rA rα rβ n : ℚ) / (p : ℚ) ^ 2 by ring] at this
  have hst : st p rA rα rβ n ≠ 0 := by
    intro h0
    exact hn (by rw [h0]; exact dvd_zero _)
  have hst0 : (st p rA rα rβ n : ℚ) ≠ 0 := by exact_mod_cast hst
  rw [padicValRat.div hst0 hp2q, padicValRat.pow, v_p, padicValRat.of_nat] at hs
  have h2 : 2 ≤ multiplicity p (st p rA rα rβ n) := by
    omega
  exact hn ((multiplicity_dvd_iff_le hst).mpr h2)

end IteratedHarmonic
