import ConjectureProofs.IteratedHarmonic.Cover13

/-!
# The `5`- and `13`-adic laws are never silent together below `4 · 5^2154`

We sweep `n` upward through the pieces on which the four counts `cnt 5 20`, `cnt 5 24`,
`cnt 13 156`, `cnt 13 168` (and the flag `12 ≤ n`) are constant. The checker `go` keeps the
current left end `lo` and the four counters; the next piece ends at the least of the four next
thresholds, the end `N`, and `12` (while `lo < 12`). On each piece it checks that `25` does not
divide the `5`-residue or `169` does not divide the `13`-residue. Soundness is by induction on the
fuel; the check itself is discharged by `decide +kernel`.
-/

namespace IteratedHarmonic

/-- `k` counts exactly the thresholds `c * p ^ i` that are `≤ lo`. -/
def Inv (c p k lo : ℕ) : Prop := (k = 0 ∨ c * p ^ (k - 1) ≤ lo) ∧ lo < c * p ^ k

/-- Advance the counter past a threshold hit exactly by `hi`. -/
def adv (c p k hi : ℕ) : ℕ := if c * p ^ k = hi then k + 1 else k

lemma inv_adv (c p k lo hi : ℕ) (hc : 1 ≤ c) (hp : 2 ≤ p) (h : Inv c p k lo)
    (hle : hi ≤ c * p ^ k) (hlh : lo ≤ hi) : Inv c p (adv c p k hi) hi := by
  have hpos : 0 < c * p ^ k := Nat.mul_pos hc (Nat.pow_pos (by omega))
  unfold adv
  by_cases e : c * p ^ k = hi
  · rw [if_pos e]
    refine ⟨Or.inr ?_, ?_⟩
    · simpa using e.le
    · have : c * p ^ (k + 1) = c * p ^ k * p := by ring
      have : c * p ^ k * 2 ≤ c * p ^ k * p := Nat.mul_le_mul_left _ hp
      omega
  · rw [if_neg e]
    refine ⟨?_, by omega⟩
    rcases h.1 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (le_trans h0 hlh)

lemma cnt_eq_of_inv (c p k lo n : ℕ) (hp : 2 ≤ p) (hc : 1 ≤ c) (h : Inv c p k lo)
    (hn : lo ≤ n) (hn2 : n < c * p ^ k) : cnt p c n = k := by
  apply le_antisymm (cnt_le_of p c n k hp hc hn2)
  rcases h.1 with h0 | h0
  · omega
  · by_cases hk : k = 0
    · omega
    · have := (lt_cnt_iff p c hp hc (k - 1) n).2 (le_trans h0 hn)
      omega

/-- End of the current piece. -/
def nextHi (N lo d b D B : ℕ) : ℕ :=
  min (min (min (min (min N (20 * 5 ^ d)) (24 * 5 ^ b)) (156 * 13 ^ D)) (168 * 13 ^ B))
    (if lo < 12 then 12 else N)

/-- The checker. `go N fuel lo d b D B` sweeps from `lo` up to `N`. -/
def go (N : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, _, _, _, _ => decide (N ≤ lo)
  | f + 1, lo, d, b, D, B =>
    if N ≤ lo then true else
      (!((3 + 13 * d + 15 * b) % 25 == 0 &&
          ((if 12 ≤ lo then 141 else 0) + 167 * D + 143 * B) % 169 == 0)) &&
        go N f (nextHi N lo d b D B)
          (adv 20 5 d (nextHi N lo d b D B)) (adv 24 5 b (nextHi N lo d b D B))
          (adv 156 13 D (nextHi N lo d b D B)) (adv 168 13 B (nextHi N lo d b D B))

lemma go_sound (N : ℕ) : ∀ (f lo d b D B : ℕ), go N f lo d b D B = true → 4 ≤ lo →
    Inv 20 5 d lo → Inv 24 5 b lo → Inv 156 13 D lo → Inv 168 13 B lo →
    ∀ n, lo ≤ n → n < N →
      ¬ 5 ^ 2 ∣ st 5 3 13 15 n ∨ ¬ 13 ^ 2 ∣ st 13 141 167 143 n := by
  intro f
  induction f with
  | zero =>
    intro lo d b D B hg _ _ _ _ _ n hn hnN
    simp [go] at hg
    omega
  | succ f ih =>
    intro lo d b D B hg h4 i1 i2 i3 i4 n hn hnN
    have hNlo : ¬ N ≤ lo := by omega
    simp only [go, hNlo, if_false, Bool.and_eq_true, Bool.not_eq_true'] at hg
    obtain ⟨hchk, hrec⟩ := hg
    set hi := nextHi N lo d b D B with hhi
    have hhi1 : hi ≤ N := by unfold nextHi at hhi; omega
    have hhi2 : hi ≤ 20 * 5 ^ d := by unfold nextHi at hhi; omega
    have hhi3 : hi ≤ 24 * 5 ^ b := by unfold nextHi at hhi; omega
    have hhi4 : hi ≤ 156 * 13 ^ D := by unfold nextHi at hhi; omega
    have hhi5 : hi ≤ 168 * 13 ^ B := by unfold nextHi at hhi; omega
    have hhi6 : lo < 12 → hi ≤ 12 := by
      intro h; unfold nextHi at hhi; simp only [if_pos h] at hhi; omega
    have hlt : lo < hi := by
      have := i1.2; have := i2.2; have := i3.2; have := i4.2
      unfold nextHi at hhi
      split_ifs at hhi <;> omega
    by_cases hnh : n < hi
    · -- `n` lies in the current piece
      have c1 : cnt 5 20 n = d := cnt_eq_of_inv 20 5 d lo n (by norm_num) (by norm_num) i1 hn (by omega)
      have c2 : cnt 5 24 n = b := cnt_eq_of_inv 24 5 b lo n (by norm_num) (by norm_num) i2 hn (by omega)
      have c3 : cnt 13 156 n = D := cnt_eq_of_inv 156 13 D lo n (by norm_num) (by norm_num) i3 hn (by omega)
      have c4 : cnt 13 168 n = B := cnt_eq_of_inv 168 13 B lo n (by norm_num) (by norm_num) i4 hn (by omega)
      have hflag : (if 12 ≤ n then 141 else 0) = (if 12 ≤ lo then 141 else 0) := by
        by_cases h12 : 12 ≤ lo
        · have : 12 ≤ n := by omega
          simp [h12, this]
        · have := hhi6 (by omega)
          have : ¬ 12 ≤ n := by omega
          simp [h12, this]
      have e5 : st 5 3 13 15 n = 3 + 13 * d + 15 * b := by
        have : 5 - 1 ≤ n := by omega
        simp only [st, if_pos this]
        norm_num [c1, c2]
        ring
      have e13 : st 13 141 167 143 n =
          (if 12 ≤ lo then 141 else 0) + 167 * D + 143 * B := by
        simp only [st]
        norm_num [c3, c4, hflag]
        ring
      rw [e5, e13]
      simp only [Nat.dvd_iff_mod_eq_zero]
      have hchk' : ¬ ((3 + 13 * d + 15 * b) % 25 = 0 ∧
          ((if 12 ≤ lo then 141 else 0) + 167 * D + 143 * B) % 169 = 0) := by
        simpa using hchk
      by_cases h5 : (3 + 13 * d + 15 * b) % 25 = 0
      · right
        intro h
        exact hchk' ⟨h5, by simpa using h⟩
      · left
        simpa using h5
    · exact ih hi _ _ _ _ hrec (by omega)
        (inv_adv 20 5 d lo hi (by norm_num) (by norm_num) i1 hhi2 hlt.le)
        (inv_adv 24 5 b lo hi (by norm_num) (by norm_num) i2 hhi3 hlt.le)
        (inv_adv 156 13 D lo hi (by norm_num) (by norm_num) i3 hhi4 hlt.le)
        (inv_adv 168 13 B lo hi (by norm_num) (by norm_num) i4 hhi5 hlt.le) n (by omega) hnN

lemma go_cover (N f : ℕ) (hg : go N f 4 0 0 0 0 = true) (n : ℕ) (h4 : 4 ≤ n) (hn : n < N) :
    ¬ 5 ^ 2 ∣ st 5 3 13 15 n ∨ ¬ 13 ^ 2 ∣ st 13 141 167 143 n :=
  go_sound N f 4 0 0 0 0 hg le_rfl
    ⟨Or.inl rfl, by norm_num⟩ ⟨Or.inl rfl, by norm_num⟩
    ⟨Or.inl rfl, by norm_num⟩ ⟨Or.inl rfl, by norm_num⟩ n h4 hn

/-- The sweep over all `7010` pieces of `[4, 4 · 5^2154)` succeeds (`7011` steps, counting the final
one that sees the range is finished; fuel `7100` suffices). -/
theorem full_check : go (4 * 5 ^ 2154) 7100 4 0 0 0 0 = true := by decide +kernel

theorem st_cover_5_13 (n : ℕ) (h4 : 4 ≤ n) (hn : n < 4 * 5 ^ 2154) :
    ¬ 5 ^ 2 ∣ st 5 3 13 15 n ∨ ¬ 13 ^ 2 ∣ st 13 141 167 143 n :=
  go_cover _ _ full_check n h4 hn

end IteratedHarmonic
