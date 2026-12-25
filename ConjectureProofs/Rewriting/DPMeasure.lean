import Mathlib
import ConjectureProofs.Rewriting.OneRule

/-!
# A dependency-pair measure for the list system

An abstract termination criterion for `TStep`. The measure is three natural-number counters,
followed by a multiset (in the Dershowitz–Manna order) with one pair of weights for every token
`1` that is not followed by `3, 0`. The weights are read off two monotone interpretations of the
part of the list after that `1`.
-/

namespace ConjectureProofs.Rewriting.OneRule

open Multiset

/-! ## Facts about the Dershowitz–Manna order -/

section Multisets

variable {α : Type*} [PartialOrder α]

/-- Adding elements `b ≤ a` to the two sides preserves a decrease. -/
theorem dm_cons_le_cons {M N : Multiset α} {a b : α} (h : IsDershowitzMannaLT N M)
    (hba : b ≤ a) : IsDershowitzMannaLT (b ::ₘ N) (a ::ₘ M) := by
  obtain ⟨X, Y, Z, hZ, hN, hM, hYZ⟩ := h
  rcases hba.eq_or_lt with rfl | hlt
  · exact ⟨b ::ₘ X, Y, Z, hZ, by rw [hN, cons_add], by rw [hM, cons_add], hYZ⟩
  · refine ⟨X, b ::ₘ Y, a ::ₘ Z, cons_ne_zero, by rw [hN, add_cons], by rw [hM, add_cons], ?_⟩
    intro y hy
    rcases mem_cons.1 hy with rfl | hy
    · exact ⟨a, mem_cons_self _ _, hlt⟩
    · obtain ⟨z, hz, hyz⟩ := hYZ y hy
      exact ⟨z, mem_cons_of_mem hz, hyz⟩

/-- Replacing `Z ≠ 0` by smaller elements, next to a common part `X`, is a decrease. -/
theorem dm_add_of_forall_lt {X Y Z : Multiset α} (hZ : Z ≠ 0) (h : ∀ y ∈ Y, ∃ z ∈ Z, y < z) :
    IsDershowitzMannaLT (Y + X) (Z + X) :=
  ⟨X, Y, Z, hZ, add_comm _ _, add_comm _ _, h⟩

end Multisets

/-! ## The multiset component -/

/-- True exactly when the list starts with `3, 0`. -/
def excl : List ℕ → Bool
  | 3 :: 0 :: _ => true
  | _ => false

section Weights

variable {V : Type*} (f0 f1 : ℕ → V → V) (m0 m1 : V → ℕ) (e0 e1 : V)

/-- The pair of weights of the suffix `l`. -/
def wt (l : List ℕ) : ℕ ×ₗ ℕ :=
  toLex (m0 (List.foldr f0 e0 l), m1 (List.foldr f1 e1 l))

/-- One pair for every `1` that is not followed by `3, 0`. -/
def ws : List ℕ → Multiset (ℕ ×ₗ ℕ)
  | [] => 0
  | t :: l =>
    (if t = 1 ∧ excl l = false then {wt f0 f1 m0 m1 e0 e1 l} else 0) + ws l

/-- A decrease of `ws` on the redex survives any prefix `u`. -/
theorem ws_prefix (le : V → V → Prop)
    (mono0 : ∀ t x y, le x y → le (f0 t x) (f0 t y))
    (mono1 : ∀ t x y, le x y → le (f1 t x) (f1 t y))
    (mm0 : ∀ x y, le x y → m0 x ≤ m0 y)
    (mm1 : ∀ x y, le x y → m1 x ≤ m1 y)
    {α β : List ℕ} (hex : ∀ r, excl (r ++ β) = excl (r ++ α))
    (h0 : le (List.foldr f0 e0 β) (List.foldr f0 e0 α))
    (h1 : le (List.foldr f1 e1 β) (List.foldr f1 e1 α))
    (hdm : IsDershowitzMannaLT (ws f0 f1 m0 m1 e0 e1 β) (ws f0 f1 m0 m1 e0 e1 α))
    (u : List ℕ) :
    IsDershowitzMannaLT (ws f0 f1 m0 m1 e0 e1 (u ++ β)) (ws f0 f1 m0 m1 e0 e1 (u ++ α)) := by
  induction u with
  | nil => exact hdm
  | cons t r ih =>
    have le_foldr : ∀ (f : ℕ → V → V), (∀ t x y, le x y → le (f t x) (f t y)) →
        ∀ x y, le x y → ∀ l : List ℕ, le (List.foldr f x l) (List.foldr f y l) := by
      intro f mono x y h l
      induction l with
      | nil => exact h
      | cons s l ihl => exact mono s _ _ ihl
    have hle : wt f0 f1 m0 m1 e0 e1 (r ++ β) ≤ wt f0 f1 m0 m1 e0 e1 (r ++ α) := by
      have a0 : m0 (List.foldr f0 e0 (r ++ β)) ≤ m0 (List.foldr f0 e0 (r ++ α)) := by
        rw [List.foldr_append, List.foldr_append]
        exact mm0 _ _ (le_foldr f0 mono0 _ _ h0 r)
      have a1 : m1 (List.foldr f1 e1 (r ++ β)) ≤ m1 (List.foldr f1 e1 (r ++ α)) := by
        rw [List.foldr_append, List.foldr_append]
        exact mm1 _ _ (le_foldr f1 mono1 _ _ h1 r)
      exact Prod.Lex.toLex_mono ⟨a0, a1⟩
    simp only [List.cons_append, ws, hex r]
    split
    · simpa only [singleton_add] using dm_cons_le_cons ih hle
    · simpa only [zero_add] using ih

/-- Inside any prefix the two sides of a step are excluded alike. -/
theorem excl_step (k : ℕ) (v r : List ℕ) :
    excl (r ++ ([2, 3, 1, 3, k] ++ v)) = excl (r ++ ([1, 3, 2, k + 1] ++ v)) := by
  match r with
  | [] => simp [excl]
  | [x] => simp [excl]
  | x :: y :: r => by_cases hx : x = 3 <;> by_cases hy : y = 0 <;> simp [excl, hx, hy]

/-- Rule `1323 → 23132`. -/
theorem ws_rule_a
    (pa0 : ∀ x, m0 (List.foldr f0 x [3, 2]) ≤ m0 (List.foldr f0 x [3, 2, 3]))
    (pa1 : ∀ x, m1 (List.foldr f1 x [3, 2]) < m1 (List.foldr f1 x [3, 2, 3]))
    (w : List ℕ) :
    IsDershowitzMannaLT (ws f0 f1 m0 m1 e0 e1 ([2, 3, 1, 3, 2] ++ w))
      (ws f0 f1 m0 m1 e0 e1 ([1, 3, 2, 3] ++ w)) := by
  have hα : ws f0 f1 m0 m1 e0 e1 ([1, 3, 2, 3] ++ w)
      = {wt f0 f1 m0 m1 e0 e1 ([3, 2, 3] ++ w)} + ws f0 f1 m0 m1 e0 e1 w := by
    simp [ws, excl]
  have hβ : ws f0 f1 m0 m1 e0 e1 ([2, 3, 1, 3, 2] ++ w)
      = {wt f0 f1 m0 m1 e0 e1 ([3, 2] ++ w)} + ws f0 f1 m0 m1 e0 e1 w := by
    simp [ws, excl]
  have hlt : wt f0 f1 m0 m1 e0 e1 ([3, 2] ++ w) < wt f0 f1 m0 m1 e0 e1 ([3, 2, 3] ++ w) := by
    simp only [wt, List.foldr_append, Prod.Lex.toLex_lt_toLex]
    rcases (pa0 (List.foldr f0 e0 w)).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, pa1 _⟩
  rw [hα, hβ]
  refine dm_add_of_forall_lt (singleton_ne_zero _) fun y hy => ?_
  rw [mem_singleton] at hy
  exact ⟨_, mem_singleton_self _, hy ▸ hlt⟩

/-- Rule `13223 → 231313`. -/
theorem ws_rule_b
    (pb1 : ∀ x, m0 (List.foldr f0 x [3, 1, 3]) < m0 (List.foldr f0 x [3, 2, 2, 3]))
    (pb2 : ∀ x, m0 (List.foldr f0 x [3]) < m0 (List.foldr f0 x [3, 2, 2, 3]))
    (w : List ℕ) :
    IsDershowitzMannaLT (ws f0 f1 m0 m1 e0 e1 ([2, 3, 1, 3, 1, 3] ++ w))
      (ws f0 f1 m0 m1 e0 e1 ([1, 3, 2, 2, 3] ++ w)) := by
  have hα : ws f0 f1 m0 m1 e0 e1 ([1, 3, 2, 2, 3] ++ w)
      = {wt f0 f1 m0 m1 e0 e1 ([3, 2, 2, 3] ++ w)} + ws f0 f1 m0 m1 e0 e1 w := by
    simp [ws, excl]
  have hβ : ws f0 f1 m0 m1 e0 e1 ([2, 3, 1, 3, 1, 3] ++ w)
      = ({wt f0 f1 m0 m1 e0 e1 ([3, 1, 3] ++ w)}
          + (if excl ([3] ++ w) = false then {wt f0 f1 m0 m1 e0 e1 ([3] ++ w)} else 0))
        + ws f0 f1 m0 m1 e0 e1 w := by
    have h : excl (3 :: 1 :: 3 :: w) = false := by simp [excl]
    simp [ws, h]
  have key : ∀ s : List ℕ, m0 (List.foldr f0 (List.foldr f0 e0 w) s)
        < m0 (List.foldr f0 (List.foldr f0 e0 w) [3, 2, 2, 3]) →
      wt f0 f1 m0 m1 e0 e1 (s ++ w) < wt f0 f1 m0 m1 e0 e1 ([3, 2, 2, 3] ++ w) := by
    intro s h
    simp only [wt, List.foldr_append, Prod.Lex.toLex_lt_toLex]
    exact Or.inl h
  rw [hα, hβ]
  refine dm_add_of_forall_lt (singleton_ne_zero _) fun y hy =>
    ⟨_, mem_singleton_self _, ?_⟩
  rcases mem_add.1 hy with hy | hy
  · rw [mem_singleton] at hy
    exact hy ▸ key _ (pb1 _)
  · split at hy
    · rw [mem_singleton] at hy
      exact hy ▸ key _ (pb2 _)
    · exact absurd hy (notMem_zero _)

/-- Rule `13213 → 231303`: all pairs of the redex disappear. -/
theorem ws_rule_c (w : List ℕ) :
    IsDershowitzMannaLT (ws f0 f1 m0 m1 e0 e1 ([2, 3, 1, 3, 0, 3] ++ w))
      (ws f0 f1 m0 m1 e0 e1 ([1, 3, 2, 1, 3] ++ w)) := by
  have hα : ws f0 f1 m0 m1 e0 e1 ([1, 3, 2, 1, 3] ++ w)
      = ({wt f0 f1 m0 m1 e0 e1 ([3, 2, 1, 3] ++ w)}
          + (if excl ([3] ++ w) = false then {wt f0 f1 m0 m1 e0 e1 ([3] ++ w)} else 0))
        + ws f0 f1 m0 m1 e0 e1 w := by
    have h : excl (3 :: 2 :: 1 :: 3 :: w) = false := by simp [excl]
    simp [ws, h]
  have hβ : ws f0 f1 m0 m1 e0 e1 ([2, 3, 1, 3, 0, 3] ++ w)
      = 0 + ws f0 f1 m0 m1 e0 e1 w := by
    simp [ws, excl]
  rw [hα, hβ]
  refine dm_add_of_forall_lt ?_ fun y hy => absurd hy (notMem_zero _)
  rw [singleton_add]
  exact cons_ne_zero

end Weights

/-! ## The termination criterion -/

theorem terminating_tstep_of_dp
    {V : Type*} (le : V → V → Prop)
    (f0 f1 : ℕ → V → V) (m0 m1 : V → ℕ) (e0 e1 : V)
    (M1 M2 M3 : List ℕ → ℕ)
    -- counters
    (hM1lt : ∀ (u v : List ℕ) (k : ℕ), 3 ≤ k →
      M1 (u ++ [2, 3, 1, 3, k] ++ v) < M1 (u ++ [1, 3, 2, k + 1] ++ v))
    (hM1eq : ∀ (u v : List ℕ) (k : ℕ), k ≤ 2 →
      M1 (u ++ [2, 3, 1, 3, k] ++ v) = M1 (u ++ [1, 3, 2, k + 1] ++ v))
    (hM2le : ∀ (u v : List ℕ) (k : ℕ), k ≤ 2 →
      M2 (u ++ [2, 3, 1, 3, k] ++ v) ≤ M2 (u ++ [1, 3, 2, k + 1] ++ v))
    (hM2lt : ∀ (u v : List ℕ), v.head? ≠ some 3 →
      M2 (u ++ [2, 3, 1, 3, 1] ++ v) < M2 (u ++ [1, 3, 2, 2] ++ v))
    (hM3a : ∀ (u v : List ℕ), M3 (u ++ [2, 3, 1, 3, 2] ++ v) = M3 (u ++ [1, 3, 2, 3] ++ v))
    (hM3b : ∀ (u v : List ℕ),
      M3 (u ++ [2, 3, 1, 3, 1] ++ 3 :: v) = M3 (u ++ [1, 3, 2, 2] ++ 3 :: v))
    (hM3c : ∀ (u v : List ℕ),
      M3 (u ++ [2, 3, 1, 3, 0] ++ 3 :: v) = M3 (u ++ [1, 3, 2, 1] ++ 3 :: v))
    (hM3lt : ∀ (u v : List ℕ), v.head? ≠ some 3 →
      M3 (u ++ [2, 3, 1, 3, 0] ++ v) < M3 (u ++ [1, 3, 2, 1] ++ v))
    -- monotone interpretations
    (mono0 : ∀ t x y, le x y → le (f0 t x) (f0 t y))
    (mono1 : ∀ t x y, le x y → le (f1 t x) (f1 t y))
    (mm0 : ∀ x y, le x y → m0 x ≤ m0 y)
    (mm1 : ∀ x y, le x y → m1 x ≤ m1 y)
    -- the three rules are weakly decreasing
    (ra0 : ∀ x, le (List.foldr f0 x [2, 3, 1, 3, 2]) (List.foldr f0 x [1, 3, 2, 3]))
    (rb0 : ∀ x, le (List.foldr f0 x [2, 3, 1, 3, 1, 3]) (List.foldr f0 x [1, 3, 2, 2, 3]))
    (rc0 : ∀ x, le (List.foldr f0 x [2, 3, 1, 3, 0, 3]) (List.foldr f0 x [1, 3, 2, 1, 3]))
    (ra1 : ∀ x, le (List.foldr f1 x [2, 3, 1, 3, 2]) (List.foldr f1 x [1, 3, 2, 3]))
    (rb1 : ∀ x, le (List.foldr f1 x [2, 3, 1, 3, 1, 3]) (List.foldr f1 x [1, 3, 2, 2, 3]))
    (rc1 : ∀ x, le (List.foldr f1 x [2, 3, 1, 3, 0, 3]) (List.foldr f1 x [1, 3, 2, 1, 3]))
    -- dependency pairs
    (pa0 : ∀ x, m0 (List.foldr f0 x [3, 2]) ≤ m0 (List.foldr f0 x [3, 2, 3]))
    (pa1 : ∀ x, m1 (List.foldr f1 x [3, 2]) < m1 (List.foldr f1 x [3, 2, 3]))
    (pb1 : ∀ x, m0 (List.foldr f0 x [3, 1, 3]) < m0 (List.foldr f0 x [3, 2, 2, 3]))
    (pb2 : ∀ x, m0 (List.foldr f0 x [3]) < m0 (List.foldr f0 x [3, 2, 2, 3])) :
    Terminating TStep := by
  have wf : WellFounded (Prod.Lex (α := ℕ) (· < ·) (Prod.Lex (α := ℕ) (· < ·)
      (Prod.Lex (α := ℕ) (· < ·)
        (IsDershowitzMannaLT : Multiset (ℕ ×ₗ ℕ) → Multiset (ℕ ×ₗ ℕ) → Prop)))) :=
    WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex wellFounded_lt
      (WellFounded.prod_lex wellFounded_lt wellFounded_isDershowitzMannaLT))
  refine Subrelation.wf ?_
    (InvImage.wf (fun l => (M1 l, M2 l, M3 l, ws f0 f1 m0 m1 e0 e1 l)) wf)
  intro y x h
  cases h with
  | mk u v k =>
    simp only [InvImage]
    by_cases hk : 3 ≤ k
    · exact Prod.Lex.left _ _ (hM1lt u v k hk)
    have hk2 : k ≤ 2 := by omega
    rw [hM1eq u v k hk2]
    refine Prod.Lex.right _ ?_
    rcases (hM2le u v k hk2).lt_or_eq with h2 | h2
    · exact Prod.Lex.left _ _ h2
    rw [h2]
    refine Prod.Lex.right _ ?_
    -- a decrease of `ws` on the redex, with weakly decreasing values, finishes the case
    have finish : ∀ α β : List ℕ, (∀ r, excl (r ++ β) = excl (r ++ α)) →
        le (List.foldr f0 e0 β) (List.foldr f0 e0 α) →
        le (List.foldr f1 e1 β) (List.foldr f1 e1 α) →
        IsDershowitzMannaLT (ws f0 f1 m0 m1 e0 e1 β) (ws f0 f1 m0 m1 e0 e1 α) →
        IsDershowitzMannaLT (ws f0 f1 m0 m1 e0 e1 (u ++ β)) (ws f0 f1 m0 m1 e0 e1 (u ++ α)) :=
      fun α β hex h0 h1 hdm =>
        ws_prefix f0 f1 m0 m1 e0 e1 le mono0 mono1 mm0 mm1 hex h0 h1 hdm u
    have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk3 with rfl | rfl | rfl
    · by_cases hv : v.head? = some 3
      · obtain ⟨w, rfl⟩ := List.head?_eq_some_iff.1 hv
        rw [hM3c u w]
        refine Prod.Lex.right _ ?_
        rw [List.append_assoc, List.append_assoc]
        refine finish _ _ (excl_step 0 _) ?_ ?_ (ws_rule_c f0 f1 m0 m1 e0 e1 w)
        · simpa only [List.foldr_append, List.foldr_cons, List.foldr_nil]
            using rc0 (List.foldr f0 e0 w)
        · simpa only [List.foldr_append, List.foldr_cons, List.foldr_nil]
            using rc1 (List.foldr f1 e1 w)
      · exact Prod.Lex.left _ _ (hM3lt u v hv)
    · by_cases hv : v.head? = some 3
      · obtain ⟨w, rfl⟩ := List.head?_eq_some_iff.1 hv
        rw [hM3b u w]
        refine Prod.Lex.right _ ?_
        rw [List.append_assoc, List.append_assoc]
        refine finish _ _ (excl_step 1 _) ?_ ?_ (ws_rule_b f0 f1 m0 m1 e0 e1 pb1 pb2 w)
        · simpa only [List.foldr_append, List.foldr_cons, List.foldr_nil]
            using rb0 (List.foldr f0 e0 w)
        · simpa only [List.foldr_append, List.foldr_cons, List.foldr_nil]
            using rb1 (List.foldr f1 e1 w)
      · exact absurd h2 (hM2lt u v hv).ne
    · rw [hM3a u v]
      refine Prod.Lex.right _ ?_
      rw [List.append_assoc, List.append_assoc]
      refine finish _ _ (excl_step 2 _) ?_ ?_ (ws_rule_a f0 f1 m0 m1 e0 e1 pa0 pa1 v)
      · simpa only [List.foldr_append] using ra0 (List.foldr f0 e0 v)
      · simpa only [List.foldr_append] using ra1 (List.foldr f1 e1 v)

end ConjectureProofs.Rewriting.OneRule
