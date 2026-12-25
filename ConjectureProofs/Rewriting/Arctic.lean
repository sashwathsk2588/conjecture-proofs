import Mathlib

/-!
# Two max-plus interpretations with three-dimensional vectors

Minus infinity is encoded as `0` and a finite value `n` as `n + 1`, so everything stays in `ℕ`.
This file records two such interpretations of the tokens, their monotonicity, the weak decrease
of three rules, and the comparisons for the dependency pairs.
-/

namespace ConjectureProofs.Rewriting.OneRule

/-- Adding the constant `c` to an encoded value (`0` encodes minus infinity). -/
def sh (c x : ℕ) : ℕ := if x = 0 then 0 else x + c

/-- Encoded vectors. -/
abbrev Vec := ℕ × ℕ × ℕ

/-- Componentwise order. -/
def Vle (x y : Vec) : Prop := x.1 ≤ y.1 ∧ x.2.1 ≤ y.2.1 ∧ x.2.2 ≤ y.2.2

/-- First interpretation of a token. Tokens other than 1, 2, 3 act like 0. -/
def f0 (t : ℕ) (x : Vec) : Vec :=
  match t with
  | 1 => (1, max (max x.2.1 x.2.2) 7, max (max (sh 5 x.2.1) x.2.2) 6)
  | 2 => (max x.2.1 1, max x.1 x.2.2, max (sh 5 x.1) 5)
  | 3 => (max (max (sh 6 x.1) x.2.1) 7, x.1, x.2.2)
  | _ => (2, 0, 0)

/-- Second interpretation of a token. -/
def f1 (t : ℕ) (x : Vec) : Vec :=
  match t with
  | 1 => (1, 2, 2)
  | 2 => (1, x.1, x.1)
  | 3 => (max (max (max (sh 1 x.1) x.2.1) x.2.2) 2, max x.1 x.2.2, max x.1 x.2.1)
  | _ => (1, 0, 0)

/-- Value of a marked `1` under the first interpretation. -/
def m0 (x : Vec) : ℕ := max (max (sh 5 x.2.1) x.2.2) 1

/-- Value of a marked `1` under the second interpretation. -/
def m1 (x : Vec) : ℕ := max (max (sh 1 x.2.1) (sh 1 x.2.2)) 1

/-! ## Monotonicity -/

theorem sh_mono {c x y : ℕ} (h : x ≤ y) : sh c x ≤ sh c y := by
  unfold sh
  split_ifs <;> omega

theorem f0_mono (t : ℕ) (x y : Vec) (h : Vle x y) : Vle (f0 t x) (f0 t y) := by
  obtain ⟨h1, h2, h3⟩ := h
  have s1 : sh 5 x.1 ≤ sh 5 y.1 := sh_mono h1
  have s2 : sh 6 x.1 ≤ sh 6 y.1 := sh_mono h1
  have s3 : sh 5 x.2.1 ≤ sh 5 y.2.1 := sh_mono h2
  match t with
  | 0 | 1 | 2 | 3 | (n+4) =>
    simp only [f0, Vle]
    omega

theorem f1_mono (t : ℕ) (x y : Vec) (h : Vle x y) : Vle (f1 t x) (f1 t y) := by
  obtain ⟨h1, h2, h3⟩ := h
  have s1 : sh 1 x.1 ≤ sh 1 y.1 := sh_mono h1
  match t with
  | 0 | 1 | 2 | 3 | (n+4) =>
    simp only [f1, Vle]
    omega

theorem m0_mono (x y : Vec) (h : Vle x y) : m0 x ≤ m0 y := by
  obtain ⟨_, h2, h3⟩ := h
  have s : sh 5 x.2.1 ≤ sh 5 y.2.1 := sh_mono h2
  unfold m0
  omega

theorem m1_mono (x y : Vec) (h : Vle x y) : m1 x ≤ m1 y := by
  obtain ⟨_, h2, h3⟩ := h
  have s1 : sh 1 x.2.1 ≤ sh 1 y.2.1 := sh_mono h2
  have s2 : sh 1 x.2.2 ≤ sh 1 y.2.2 := sh_mono h3
  unfold m1
  omega

/-! ## The three rules are weakly decreasing under both interpretations -/

theorem f0_rule_a (x : Vec) :
    Vle (List.foldr f0 x [2, 3, 1, 3, 2]) (List.foldr f0 x [1, 3, 2, 3]) := by
  obtain ⟨a, b, c⟩ := x
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
    simp [f0, sh, Vle] <;> omega

theorem f0_rule_b (x : Vec) :
    Vle (List.foldr f0 x [2, 3, 1, 3, 1, 3]) (List.foldr f0 x [1, 3, 2, 2, 3]) := by
  obtain ⟨a, b, c⟩ := x
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
    simp [f0, sh, Vle] <;> omega

theorem f0_rule_c (x : Vec) :
    Vle (List.foldr f0 x [2, 3, 1, 3, 0, 3]) (List.foldr f0 x [1, 3, 2, 1, 3]) := by
  obtain ⟨a, b, c⟩ := x
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
    simp [f0, sh, Vle]

theorem f1_rule_a (x : Vec) :
    Vle (List.foldr f1 x [2, 3, 1, 3, 2]) (List.foldr f1 x [1, 3, 2, 3]) := by
  obtain ⟨a, b, c⟩ := x
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
    simp [f1, sh, Vle]

theorem f1_rule_b (x : Vec) :
    Vle (List.foldr f1 x [2, 3, 1, 3, 1, 3]) (List.foldr f1 x [1, 3, 2, 2, 3]) := by
  obtain ⟨a, b, c⟩ := x
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
    simp [f1, sh, Vle]

theorem f1_rule_c (x : Vec) :
    Vle (List.foldr f1 x [2, 3, 1, 3, 0, 3]) (List.foldr f1 x [1, 3, 2, 1, 3]) := by
  obtain ⟨a, b, c⟩ := x
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
    simp [f1, sh, Vle]

/-! ## The dependency pairs -/

theorem pair_a0 (x : Vec) : m0 (List.foldr f0 x [3, 2]) ≤ m0 (List.foldr f0 x [3, 2, 3]) := by
  obtain ⟨a, b, c⟩ := x
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
    simp [f0, sh, m0] <;> omega

theorem pair_a1 (x : Vec) : m1 (List.foldr f1 x [3, 2]) < m1 (List.foldr f1 x [3, 2, 3]) := by
  obtain ⟨a, b, c⟩ := x
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
    simp [f1, sh, m1]

theorem pair_b1 (x : Vec) : m0 (List.foldr f0 x [3, 1, 3]) < m0 (List.foldr f0 x [3, 2, 2, 3]) := by
  obtain ⟨a, b, c⟩ := x
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
    simp [f0, sh, m0] <;> omega

theorem pair_b2 (x : Vec) : m0 (List.foldr f0 x [3]) < m0 (List.foldr f0 x [3, 2, 2, 3]) := by
  obtain ⟨a, b, c⟩ := x
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
    simp [f0, sh, m0] <;> omega

/-! ## Sanity checks on the definitions -/

example : f0 3 (1, 0, 0) = (7, 1, 0) := by decide
example : f1 2 (4, 9, 9) = (1, 4, 4) := by decide
example : m0 (0, 3, 0) = 8 := by decide
example : m1 (0, 0, 0) = 1 := by decide

end ConjectureProofs.Rewriting.OneRule
