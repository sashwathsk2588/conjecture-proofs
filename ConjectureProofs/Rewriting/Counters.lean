import Mathlib

/-!
# Three counters for the list system `[1, 3, 2, k + 1] → [2, 3, 1, 3, k]`

This file defines three counters `M1`, `M2`, `M3` on lists of natural numbers and records how
each of them changes under one rewriting step
`u ++ [1, 3, 2, k + 1] ++ v → u ++ [2, 3, 1, 3, k] ++ v`.

* `M1 l` is the sum of `t - 3` over the tokens `t` of `l`.
* `M2 l` counts the tokens `2` that are not followed by `3` and are not preceded by `0 3` or
  `1 3`.
* `M3 l` counts the tokens `1` that are not followed by `3`.
-/

namespace ConjectureProofs.Rewriting.OneRule

/-! ## The counters -/

/-- The sum of `t - 3` (truncated subtraction) over all tokens `t`. -/
def M1 (l : List ℕ) : ℕ := (l.map (· - 3)).sum

/-- `M2aux p2 p1 l` counts the qualifying `2`s of `l`, where `p1` is the token immediately before
`l` and `p2` the one before that. The value `9` stands for "no token". -/
def M2aux (p2 p1 : ℕ) : List ℕ → ℕ
  | [] => 0
  | t :: l =>
      (if t = 2 ∧ l.head? ≠ some 3 ∧ ¬(p1 = 3 ∧ p2 ≤ 1) then 1 else 0) + M2aux p1 t l

/-- The number of `2`s not followed by `3` and not preceded by `0 3` or `1 3`. -/
def M2 (l : List ℕ) : ℕ := M2aux 9 9 l

/-- The number of `1`s not followed by `3`. -/
def M3 : List ℕ → ℕ
  | [] => 0
  | t :: l => (if t = 1 ∧ l.head? ≠ some 3 then 1 else 0) + M3 l

/-! ## Checks against concrete values -/

example : M1 [1, 3, 2, 2] = 0 ∧ M2 [1, 3, 2, 2] = 1 ∧ M3 [1, 3, 2, 2] = 0 := by decide
example : M1 [2, 3, 1, 3, 1] = 0 ∧ M2 [2, 3, 1, 3, 1] = 0 ∧ M3 [2, 3, 1, 3, 1] = 1 := by decide
example : M1 [1, 3, 1, 3, 2, 2, 3] = 0 ∧ M2 [1, 3, 1, 3, 2, 2, 3] = 0 ∧
    M3 [1, 3, 1, 3, 2, 2, 3] = 0 := by decide
example : M1 [0, 3, 2, 2, 5] = 2 ∧ M2 [0, 3, 2, 2, 5] = 1 ∧ M3 [0, 3, 2, 2, 5] = 0 := by decide
example : M1 [4, 7, 2, 1, 6] = 8 ∧ M2 [4, 7, 2, 1, 6] = 1 ∧ M3 [4, 7, 2, 1, 6] = 1 := by decide
example : M1 [1, 3, 2, 5] = 2 ∧ M2 [1, 3, 2, 5] = 0 ∧ M3 [1, 3, 2, 5] = 0 := by decide
example : M1 [2, 3, 1, 3, 4] = 1 ∧ M2 [2, 3, 1, 3, 4] = 0 ∧ M3 [2, 3, 1, 3, 4] = 0 := by decide
example : M1 [1, 3, 2, 1] = 0 ∧ M2 [1, 3, 2, 1] = 0 ∧ M3 [1, 3, 2, 1] = 1 := by decide
example : M1 [2, 3, 1, 3, 0] = 0 ∧ M2 [2, 3, 1, 3, 0] = 0 ∧ M3 [2, 3, 1, 3, 0] = 0 := by decide
example : M1 [3, 2, 0, 3, 2, 1, 3, 1] = 0 ∧ M2 [3, 2, 0, 3, 2, 1, 3, 1] = 1 ∧
    M3 [3, 2, 0, 3, 2, 1, 3, 1] = 1 := by decide

/-! ## `M1` -/

private theorem M1_append (a b : List ℕ) : M1 (a ++ b) = M1 a + M1 b := by
  simp [M1]

theorem M1_step_lt (u v : List ℕ) (k : ℕ) (hk : 3 ≤ k) :
    M1 (u ++ [2, 3, 1, 3, k] ++ v) < M1 (u ++ [1, 3, 2, k + 1] ++ v) := by
  simp only [M1_append]
  simp [M1]
  omega

theorem M1_step_eq (u v : List ℕ) (k : ℕ) (hk : k ≤ 2) :
    M1 (u ++ [2, 3, 1, 3, k] ++ v) = M1 (u ++ [1, 3, 2, k + 1] ++ v) := by
  simp only [M1_append]
  simp [M1]
  omega

/-! ## `M2` -/

/-- The contribution to `M2aux` of a prefix whose following token is `n`. -/
private def M2pre (p2 p1 : ℕ) (n : Option ℕ) : List ℕ → ℕ
  | [] => 0
  | t :: l =>
      (if t = 2 ∧ l.head?.or n ≠ some 3 ∧ ¬(p1 = 3 ∧ p2 ≤ 1) then 1 else 0) + M2pre p1 t n l

/-- The last two tokens seen after reading a list. -/
private def last2 (p2 p1 : ℕ) : List ℕ → ℕ × ℕ
  | [] => (p2, p1)
  | t :: l => last2 p1 t l

private theorem M2aux_append (u w : List ℕ) (p2 p1 : ℕ) :
    M2aux p2 p1 (u ++ w) =
      M2pre p2 p1 w.head? u + M2aux (last2 p2 p1 u).1 (last2 p2 p1 u).2 w := by
  induction u generalizing p2 p1 with
  | nil => simp [M2pre, last2]
  | cons t u ih =>
      simp only [List.cons_append, M2aux, M2pre, last2, List.head?_append]
      rw [ih, Nat.add_assoc]

private theorem M2pre_congr (u : List ℕ) (p2 p1 : ℕ) {n m : Option ℕ} (hn : n ≠ some 3)
    (hm : m ≠ some 3) : M2pre p2 p1 n u = M2pre p2 p1 m u := by
  induction u generalizing p2 p1 with
  | nil => rfl
  | cons t u ih =>
      cases u with
      | nil => simp [M2pre, hn, hm]
      | cons s u =>
          exact congrArg₂ (· + ·) rfl (ih _ _)

/-- The part of `M2` after the rewritten window never goes up. -/
private theorem M2aux_tail_le (v : List ℕ) (k : ℕ) (hk : k ≤ 2) :
    M2aux 3 k v ≤ M2aux 2 (k + 1) v := by
  rcases v with _ | ⟨a, _ | ⟨b, v⟩⟩
  · simp [M2aux]
  · have h1 : k ≠ 3 := by omega
    simp [M2aux, h1]
  · have h1 : k ≠ 3 := by omega
    simp only [M2aux, List.head?_cons]
    refine Nat.add_le_add ?_ (Nat.add_le_add_right ?_ _)
    · simp [h1]
    · split_ifs <;> simp_all

private theorem M2_window_le (p2 p1 : ℕ) (v : List ℕ) (k : ℕ) (hk : k ≤ 2) :
    M2aux p2 p1 ([2, 3, 1, 3, k] ++ v) ≤ M2aux p2 p1 ([1, 3, 2, k + 1] ++ v) := by
  have h := M2aux_tail_le v k hk
  have hR : M2aux p2 p1 ([2, 3, 1, 3, k] ++ v) = M2aux 3 k v := by
    simp [M2aux]
  have hL : M2aux 2 (k + 1) v ≤ M2aux p2 p1 ([1, 3, 2, k + 1] ++ v) := by
    simp [M2aux]
  exact hR ▸ h.trans hL

/-- Both sides of a step start with a token other than `3`, so the prefix contributes equally. -/
private theorem M2_split (u v : List ℕ) (k j : ℕ) :
    M2 (u ++ [2, 3, 1, 3, k] ++ v) = M2pre 9 9 (some 2) u +
        M2aux (last2 9 9 u).1 (last2 9 9 u).2 ([2, 3, 1, 3, k] ++ v) ∧
      M2 (u ++ [1, 3, 2, j] ++ v) = M2pre 9 9 (some 2) u +
        M2aux (last2 9 9 u).1 (last2 9 9 u).2 ([1, 3, 2, j] ++ v) := by
  unfold M2
  refine ⟨?_, ?_⟩
  · rw [List.append_assoc, M2aux_append u]
    rfl
  · have h : M2pre 9 9 ([1, 3, 2, j] ++ v).head? u = M2pre 9 9 (some 2) u :=
      M2pre_congr u 9 9 (by simp) (by simp)
    rw [List.append_assoc, M2aux_append u, h]

theorem M2_step_le (u v : List ℕ) (k : ℕ) (hk : k ≤ 2) :
    M2 (u ++ [2, 3, 1, 3, k] ++ v) ≤ M2 (u ++ [1, 3, 2, k + 1] ++ v) := by
  rw [(M2_split u v k (k + 1)).1, (M2_split u v k (k + 1)).2]
  exact Nat.add_le_add_left (M2_window_le _ _ v k hk) _

theorem M2_step_lt (u v : List ℕ) (hv : v.head? ≠ some 3) :
    M2 (u ++ [2, 3, 1, 3, 1] ++ v) < M2 (u ++ [1, 3, 2, 2] ++ v) := by
  rw [(M2_split u v 1 2).1, (M2_split u v 1 2).2]
  apply Nat.add_lt_add_left
  generalize (last2 9 9 u).1 = p2
  generalize (last2 9 9 u).2 = p1
  have h := M2aux_tail_le v 1 (by omega)
  have hR : M2aux p2 p1 ([2, 3, 1, 3, 1] ++ v) = M2aux 3 1 v := by
    simp [M2aux]
  have hL : M2aux p2 p1 ([1, 3, 2, 2] ++ v) = 1 + M2aux 2 2 v := by
    simp [M2aux, hv]
  rw [hR, hL]
  exact Nat.lt_one_add_iff.mpr h

/-! ## `M3` -/

/-- The contribution to `M3` of a prefix whose following token is `n`. -/
private def M3pre (n : Option ℕ) : List ℕ → ℕ
  | [] => 0
  | t :: l => (if t = 1 ∧ l.head?.or n ≠ some 3 then 1 else 0) + M3pre n l

private theorem M3_append (u w : List ℕ) : M3 (u ++ w) = M3pre w.head? u + M3 w := by
  induction u with
  | nil => simp [M3pre]
  | cons t u ih =>
      simp only [List.cons_append, M3, M3pre, List.head?_append]
      rw [ih, Nat.add_assoc]

private theorem M3pre_congr (u : List ℕ) {n m : Option ℕ} (hn : n ≠ some 3) (hm : m ≠ some 3) :
    M3pre n u = M3pre m u := by
  induction u with
  | nil => rfl
  | cons t u ih =>
      cases u with
      | nil => simp [M3pre, hn, hm]
      | cons s u =>
          exact congrArg₂ (· + ·) rfl ih

/-- Both sides of a step start with a token other than `3`, so the prefix contributes equally. -/
private theorem M3_split (u v : List ℕ) (k j : ℕ) :
    M3 (u ++ [2, 3, 1, 3, k] ++ v) = M3pre (some 2) u + M3 ([2, 3, 1, 3, k] ++ v) ∧
      M3 (u ++ [1, 3, 2, j] ++ v) = M3pre (some 2) u + M3 ([1, 3, 2, j] ++ v) := by
  refine ⟨?_, ?_⟩
  · rw [List.append_assoc, M3_append u]
    rfl
  · rw [List.append_assoc, M3_append u,
      M3pre_congr u (n := ([1, 3, 2, j] ++ v).head?) (m := some 2) (by simp) (by simp)]

theorem M3_step_eq_three (u v : List ℕ) :
    M3 (u ++ [2, 3, 1, 3, 2] ++ v) = M3 (u ++ [1, 3, 2, 3] ++ v) := by
  rw [(M3_split u v 2 3).1, (M3_split u v 2 3).2]
  simp [M3]

theorem M3_step_eq_two (u v : List ℕ) :
    M3 (u ++ [2, 3, 1, 3, 1] ++ 3 :: v) = M3 (u ++ [1, 3, 2, 2] ++ 3 :: v) := by
  rw [(M3_split u (3 :: v) 1 2).1, (M3_split u (3 :: v) 1 2).2]
  simp [M3]

theorem M3_step_eq_one (u v : List ℕ) :
    M3 (u ++ [2, 3, 1, 3, 0] ++ 3 :: v) = M3 (u ++ [1, 3, 2, 1] ++ 3 :: v) := by
  rw [(M3_split u (3 :: v) 0 1).1, (M3_split u (3 :: v) 0 1).2]
  simp [M3]

theorem M3_step_lt (u v : List ℕ) (hv : v.head? ≠ some 3) :
    M3 (u ++ [2, 3, 1, 3, 0] ++ v) < M3 (u ++ [1, 3, 2, 1] ++ v) := by
  rw [(M3_split u v 0 1).1, (M3_split u v 0 1).2]
  simp [M3, hv]

end ConjectureProofs.Rewriting.OneRule
