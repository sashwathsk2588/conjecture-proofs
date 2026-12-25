import Mathlib

/-!
# The one-rule string rewriting system `ababbbabbab → abbabbbababbba`

The rule may be applied anywhere in a word over `{a, b}`. Writing a word as
`b^e₀ a b^e₁ a b^e₂ … a b^eₙ`, it acts on the list of block lengths `(e₁, …, eₙ)` as

`u ++ [1, 3, 2, k + 1] ++ v → u ++ [2, 3, 1, 3, k] ++ v`,

and leaves `e₀` unchanged. This file proves that translation, deduces that termination of the
list system implies termination of the word system, and reduces termination of the list system to
finding a monotone interpretation, read in either direction.

No claim is made here that either system terminates.
-/

namespace ConjectureProofs.Rewriting.OneRule

/-- The two-letter alphabet. -/
inductive Letter : Type
  | a
  | b
  deriving DecidableEq, Repr

open Letter

/-- The left side `ababbbabbab` of the rule. -/
def lhs : List Letter := [a, b, a, b, b, b, a, b, b, a, b]

/-- The right side `abbabbbababbba` of the rule. -/
def rhs : List Letter := [a, b, b, a, b, b, b, a, b, a, b, b, b, a]

/-- One rewriting step on words: the rule applied at any position. -/
inductive Step : List Letter → List Letter → Prop
  | mk (u v : List Letter) : Step (u ++ lhs ++ v) (u ++ rhs ++ v)

/-- One rewriting step on lists of block lengths. -/
inductive TStep : List ℕ → List ℕ → Prop
  | mk (u v : List ℕ) (k : ℕ) :
      TStep (u ++ [1, 3, 2, k + 1] ++ v) (u ++ [2, 3, 1, 3, k] ++ v)

/-- A reduction relation is terminating when it has no infinite chain `x → y → ⋯`. -/
def Terminating {α : Type*} (r : α → α → Prop) : Prop :=
  WellFounded (fun y x => r x y)

/-! ## The block encoding -/

/-- `blocks s` is the number of leading `b`s of `s`, followed by the number of `b`s after each
`a` of `s`. -/
def blocks : List Letter → ℕ × List ℕ
  | [] => (0, [])
  | b :: s => ((blocks s).1 + 1, (blocks s).2)
  | a :: s => (0, (blocks s).1 :: (blocks s).2)

/-- Appending a word that has no leading `b` leaves the blocks of the prefix untouched. -/
theorem blocks_append {w : List Letter} {l : List ℕ} (hw : blocks w = (0, l)) (u : List Letter) :
    blocks (u ++ w) = ((blocks u).1, (blocks u).2 ++ l) := by
  induction u with
  | nil => simpa [blocks] using hw
  | cons c u ih => cases c <;> simp [blocks, ih]

theorem blocks_lhs_append (v : List Letter) :
    blocks (lhs ++ v) = (0, 1 :: 3 :: 2 :: ((blocks v).1 + 1) :: (blocks v).2) := by
  simp [lhs, blocks]

theorem blocks_rhs_append (v : List Letter) :
    blocks (rhs ++ v) = (0, 2 :: 3 :: 1 :: 3 :: (blocks v).1 :: (blocks v).2) := by
  simp [rhs, blocks]

/-- A step on words keeps the leading `b`s and is a step on the block lengths. -/
theorem step_blocks {s s' : List Letter} (h : Step s s') :
    (blocks s).1 = (blocks s').1 ∧ TStep (blocks s).2 (blocks s').2 := by
  cases h with
  | mk u v =>
    rw [List.append_assoc, List.append_assoc,
      blocks_append (blocks_lhs_append v), blocks_append (blocks_rhs_append v)]
    refine ⟨rfl, ?_⟩
    have h := TStep.mk (blocks u).2 (blocks v).2 (blocks v).1
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

/-- Termination of the list system implies termination of the word system. -/
theorem terminating_step_of_tstep (h : Terminating TStep) : Terminating Step :=
  Subrelation.wf (fun {_ _} hs => (step_blocks hs).2) (InvImage.wf (fun s => (blocks s).2) h)

/-! ## Interpretations of the list system

A token `t` of a list is interpreted by a map `f t : V → V`, and a list by the composite of those
maps applied to a start value `v0`. It is enough that every `f t` is monotone and that the rule
decreases the value, for a well-founded `lt`.

`foldr` applies the last token first (right to left); `foldl` applies the first token first
(left to right). -/

section Interpretation

variable {V : Type*} {lt : V → V → Prop} {f : ℕ → V → V} {v0 : V} {Inv : V → Prop}

/-- A right-to-left interpretation preserves the invariant. -/
theorem inv_foldr (hf : ∀ t x, Inv x → Inv (f t x)) {x : V} (hx : Inv x) (l : List ℕ) :
    Inv (List.foldr f x l) := by
  induction l with
  | nil => exact hx
  | cons t l ih => exact hf t _ ih

/-- A right-to-left interpretation is monotone on every list. -/
theorem lt_foldr (hf : ∀ t x, Inv x → Inv (f t x))
    (mono : ∀ t x y, Inv x → Inv y → lt x y → lt (f t x) (f t y))
    {x y : V} (hx : Inv x) (hy : Inv y) (hxy : lt x y) (l : List ℕ) :
    lt (List.foldr f x l) (List.foldr f y l) := by
  induction l with
  | nil => exact hxy
  | cons t l ih => exact mono t _ _ (inv_foldr hf hx l) (inv_foldr hf hy l) ih

/-- Right-to-left interpretation, with monotonicity and the rule inequality required only on
values satisfying an invariant. -/
theorem terminating_tstep_of_foldr_inv (wf : WellFounded lt) (h0 : Inv v0)
    (hf : ∀ t x, Inv x → Inv (f t x))
    (mono : ∀ t x y, Inv x → Inv y → lt x y → lt (f t x) (f t y))
    (rule : ∀ k x, Inv x →
      lt (List.foldr f x [2, 3, 1, 3, k]) (List.foldr f x [1, 3, 2, k + 1])) :
    Terminating TStep := by
  refine Subrelation.wf (r := InvImage lt (List.foldr f v0)) ?_ (InvImage.wf _ wf)
  intro y x h
  cases h with
  | mk u v k =>
    have hv : Inv (List.foldr f v0 v) := inv_foldr hf h0 v
    simp only [InvImage, List.foldr_append]
    exact lt_foldr hf mono (inv_foldr hf hv _) (inv_foldr hf hv _) (rule k _ hv) u

/-- Right-to-left interpretation. -/
theorem terminating_tstep_of_foldr (wf : WellFounded lt)
    (mono : ∀ t x y, lt x y → lt (f t x) (f t y))
    (rule : ∀ k x, lt (List.foldr f x [2, 3, 1, 3, k]) (List.foldr f x [1, 3, 2, k + 1]))
    (v0 : V) : Terminating TStep :=
  terminating_tstep_of_foldr_inv (Inv := fun _ => True) (v0 := v0) wf trivial
    (fun _ _ _ => trivial) (fun t x y _ _ h => mono t x y h) (fun k x _ => rule k x)

/-- A left-to-right interpretation preserves the invariant. -/
theorem inv_foldl (hf : ∀ t x, Inv x → Inv (f t x)) {x : V} (hx : Inv x) (l : List ℕ) :
    Inv (List.foldl (fun x t => f t x) x l) := by
  induction l generalizing x with
  | nil => exact hx
  | cons t l ih => exact ih (hf t _ hx)

/-- A left-to-right interpretation is monotone on every list. -/
theorem lt_foldl (hf : ∀ t x, Inv x → Inv (f t x))
    (mono : ∀ t x y, Inv x → Inv y → lt x y → lt (f t x) (f t y))
    {x y : V} (hx : Inv x) (hy : Inv y) (hxy : lt x y) (l : List ℕ) :
    lt (List.foldl (fun x t => f t x) x l) (List.foldl (fun x t => f t x) y l) := by
  induction l generalizing x y with
  | nil => exact hxy
  | cons t l ih => exact ih (hf t _ hx) (hf t _ hy) (mono t _ _ hx hy hxy)

/-- Left-to-right interpretation, with monotonicity and the rule inequality required only on
values satisfying an invariant. -/
theorem terminating_tstep_of_foldl_inv (wf : WellFounded lt) (h0 : Inv v0)
    (hf : ∀ t x, Inv x → Inv (f t x))
    (mono : ∀ t x y, Inv x → Inv y → lt x y → lt (f t x) (f t y))
    (rule : ∀ k x, Inv x →
      lt (List.foldl (fun x t => f t x) x [2, 3, 1, 3, k])
        (List.foldl (fun x t => f t x) x [1, 3, 2, k + 1])) :
    Terminating TStep := by
  refine Subrelation.wf (r := InvImage lt (List.foldl (fun x t => f t x) v0)) ?_
    (InvImage.wf _ wf)
  intro y x h
  cases h with
  | mk u v k =>
    have hu : Inv (List.foldl (fun x t => f t x) v0 u) := inv_foldl hf h0 u
    simp only [InvImage, List.foldl_append]
    exact lt_foldl hf mono (inv_foldl hf hu _) (inv_foldl hf hu _) (rule k _ hu) v

/-- Left-to-right interpretation. -/
theorem terminating_tstep_of_foldl (wf : WellFounded lt)
    (mono : ∀ t x y, lt x y → lt (f t x) (f t y))
    (rule : ∀ k x,
      lt (List.foldl (fun x t => f t x) x [2, 3, 1, 3, k])
        (List.foldl (fun x t => f t x) x [1, 3, 2, k + 1]))
    (v0 : V) : Terminating TStep :=
  terminating_tstep_of_foldl_inv (Inv := fun _ => True) (v0 := v0) wf trivial
    (fun _ _ _ => trivial) (fun t x y _ _ h => mono t x y h) (fun k x _ => rule k x)

end Interpretation

/-! ## Guards on the definitions -/

example : lhs.length = 11 ∧ rhs.length = 14 := by decide

example : Step lhs rhs := Step.mk [] []

/-- One step on the word `b · lhs · bb`. -/
example : Step ([b] ++ lhs ++ [b, b]) ([b] ++ rhs ++ [b, b]) := Step.mk [b] [b, b]

example : blocks ([b] ++ lhs ++ [b, b]) = (1, [1, 3, 2, 3]) := by decide

example : blocks ([b] ++ rhs ++ [b, b]) = (1, [2, 3, 1, 3, 2]) := by decide

example : TStep [1, 3, 2, 3] [2, 3, 1, 3, 2] := TStep.mk [] [] 2

end ConjectureProofs.Rewriting.OneRule
