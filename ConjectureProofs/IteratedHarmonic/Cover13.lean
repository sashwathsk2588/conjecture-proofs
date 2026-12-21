import ConjectureProofs.IteratedHarmonic.PadicLawDefs

namespace IteratedHarmonic
open Finset

/-- `cnt` vanishes when `n < c`. -/
lemma cnt_eq_zero_of_lt (p c n : ℕ) (h : n < c) : cnt p c n = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  have : n / p ^ i ≤ n := Nat.div_le_self _ _
  omega

/-- One-step recursion for `cnt`. -/
lemma cnt_rec (p c n : ℕ) (hp : 2 ≤ p) (hc : 1 ≤ c) :
    cnt p c n = (if c ≤ n then 1 else 0) + cnt p c (n / p) := by
  have step : ((range n).filter fun i => c ≤ n / p ^ (i + 1))
      = (range (n / p + 1)).filter fun i => c ≤ n / p / p ^ i := by
    ext i
    have e : n / p ^ (i + 1) = n / p / p ^ i := by rw [pow_succ', Nat.div_div_eq_div_mul]
    simp only [mem_filter, mem_range, e]
    have key : c ≤ n / p / p ^ i → i < n / p + 1 := by
      intro hP
      have hle : p ^ i ≤ n / p := by
        have := (Nat.le_div_iff_mul_le (by positivity : 0 < p ^ i)).1 hP
        exact le_trans (Nat.le_mul_of_pos_left _ hc) this
      have : i < p ^ i := Nat.lt_pow_self (by omega)
      omega
    constructor
    · rintro ⟨-, hP⟩
      exact ⟨key hP, hP⟩
    · rintro ⟨hi, hP⟩
      have hle : p ^ i ≤ n / p := by
        have := (Nat.le_div_iff_mul_le (by positivity : 0 < p ^ i)).1 hP
        exact le_trans (Nat.le_mul_of_pos_left _ hc) this
      have : i < p ^ i := Nat.lt_pow_self (by omega)
      have : n / p ≤ n := Nat.div_le_self _ _
      exact ⟨by omega, hP⟩
  have hL : cnt p c n = ∑ i ∈ range (n + 1), (if c ≤ n / p ^ i then 1 else 0) :=
    Finset.card_filter _ _
  rw [hL, Finset.sum_range_succ', ← Finset.card_filter, step, pow_zero, Nat.div_one, add_comm]
  rfl

/-- `cnt p c n` counts exactly the exponents `i` with `c * p ^ i ≤ n`, as an initial segment. -/
lemma lt_cnt_iff (p c : ℕ) (hp : 2 ≤ p) (hc : 1 ≤ c) :
    ∀ (i n : ℕ), i < cnt p c n ↔ c * p ^ i ≤ n := by
  intro i
  induction i with
  | zero =>
    intro n
    rw [cnt_rec p c n hp hc]
    by_cases h : c ≤ n
    · simp [h]
    · have := cnt_eq_zero_of_lt p c (n / p) (by have := Nat.div_le_self n p; omega)
      simp [h, this]
  | succ i ih =>
    intro n
    rw [cnt_rec p c n hp hc]
    by_cases h : c ≤ n
    · have : i + 1 < 1 + cnt p c (n / p) ↔ i < cnt p c (n / p) := by omega
      simp only [h, ite_true]
      rw [this, ih, Nat.le_div_iff_mul_le (by omega), pow_succ]
      constructor <;> intro h' <;> nlinarith
    · have h0 : c * p ^ (i + 1) > n := by
        have : 1 ≤ p ^ (i + 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have := cnt_eq_zero_of_lt p c (n / p) (by have := Nat.div_le_self n p; omega)
      simp only [h, ite_false, this]
      omega

/-- Upper bound: if `c * p ^ k > n` then `cnt p c n ≤ k`. -/
lemma cnt_le_of (p c n k : ℕ) (hp : 2 ≤ p) (hc : 1 ≤ c) (h : n < c * p ^ k) :
    cnt p c n ≤ k := by
  by_contra hk
  have := (lt_cnt_iff p c hp hc k n).1 (by omega)
  omega

/-- Monotone in the threshold. -/
lemma cnt_le_cnt_of_le (p c c' n : ℕ) (hp : 2 ≤ p) (hc : 1 ≤ c) (hcc : c ≤ c') :
    cnt p c' n ≤ cnt p c n := by
  by_contra hk
  have h1 := (lt_cnt_iff p c' hp (by omega) (cnt p c n) n).1 (by omega)
  have h2 := (lt_cnt_iff p c hp hc (cnt p c n) n).2
    (le_trans (Nat.mul_le_mul_right _ hcc) h1)
  omega

theorem st13_not_dvd (n : ℕ) (h1 : 12 ≤ n) (h2 : n < 12 * 13 ^ 12) :
    ¬ 13 ^ 2 ∣ st 13 141 167 143 n := by
  have hd : cnt 13 156 n ≤ 11 := cnt_le_of 13 156 n 11 (by norm_num) (by norm_num) (by omega)
  have hbd : cnt 13 168 n ≤ cnt 13 156 n :=
    cnt_le_cnt_of_le 13 156 168 n (by norm_num) (by norm_num) (by norm_num)
  have hdb : cnt 13 156 n ≤ cnt 13 168 n + 1 := by
    by_contra hk
    have h := (lt_cnt_iff 13 156 (by norm_num) (by norm_num) (cnt 13 168 n + 1) n).1 (by omega)
    have : n < 168 * 13 ^ (cnt 13 168 n) := by
      have hh := (lt_cnt_iff 13 168 (by norm_num) (by norm_num) (cnt 13 168 n) n)
      by_contra hn
      have := hh.2 (by omega)
      omega
    rw [pow_succ] at h
    omega
  unfold st
  have e1 : (13 - 1 : ℕ) = 12 := rfl
  have e2 : 13 * (13 - 1) = 156 := rfl
  have e3 : 13 ^ 2 - 1 = 168 := rfl
  rw [e2, e3, e1, if_pos (by omega)]
  generalize cnt 13 156 n = d at hd hbd hdb
  generalize cnt 13 168 n = b at hbd hdb
  interval_cases d <;> (interval_cases b <;> omega)

end IteratedHarmonic
