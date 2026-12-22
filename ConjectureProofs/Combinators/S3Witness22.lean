import ConjectureProofs.Combinators.S3

/-!
# A 22-leaf term with an infinite `S₃` reduction

`T22 = X(X(X(X(XXX))))XXX(XXX)X(XXXX)(XXXX)` reduces in 17 steps to a term with 278 leaves that
contains `b (Q (Q (Q b)))`, that is `T 3` of `S3.lean`. Hence `T22` is not strongly normalising.

The reduction is checked by a small computable replay: each step is given by the position of the
contracted redex (`false` for the function part, `true` for the argument part), a soundness lemma
turns a successful replay into `Step3` steps, and the kernel evaluates the replay.
-/

namespace SoleCombinator
open Term

namespace W22

/-- Contract an `S₃` redex at the root, if there is one. -/
def rootStep : Term → Option Term
  | .app (.app (.app (.app (.app .X x) y) z) w) v => some (x ⬝ y ⬝ (z ⬝ v) ⬝ (w ⬝ v))
  | _ => none

/-- Contract the redex at the given position. -/
def stepAt : List Bool → Term → Option Term
  | [], t => rootStep t
  | false :: p, .app f a => (stepAt p f).map (· ⬝ a)
  | true :: p, .app f a => (stepAt p a).map (f ⬝ ·)
  | _ :: _, .X => none

/-- Contract the redexes at the given positions, in order. -/
def run : List (List Bool) → Term → Option Term
  | [], t => some t
  | p :: ps, t => (stepAt p t).bind (run ps)

/-- The subterm at the given position. -/
def subAt : List Bool → Term → Option Term
  | [], t => some t
  | false :: p, .app f _ => subAt p f
  | true :: p, .app _ a => subAt p a
  | _ :: _, .X => none

theorem rootStep_sound {t t' : Term} (h : rootStep t = some t') : Step3 t t' := by
  unfold rootStep at h
  split at h
  · cases h
    exact Step3.root _ _ _ _ _
  · cases h

theorem stepAt_sound (p : List Bool) :
    ∀ t t' : Term, stepAt p t = some t' → Step3 t t' := by
  induction p with
  | nil => exact fun t t' h => rootStep_sound h
  | cons d p ih =>
    intro t t' h
    cases t with
    | X => cases d <;> simp [stepAt] at h
    | app f a =>
      cases d with
      | false =>
        simp only [stepAt, Option.map_eq_some_iff] at h
        obtain ⟨u, hu, rfl⟩ := h
        exact Step3.appL _ (ih _ _ hu)
      | true =>
        simp only [stepAt, Option.map_eq_some_iff] at h
        obtain ⟨u, hu, rfl⟩ := h
        exact Step3.appR _ (ih _ _ hu)

theorem run_sound (ps : List (List Bool)) :
    ∀ t t' : Term, run ps t = some t' → Relation.ReflTransGen Step3 t t' := by
  induction ps with
  | nil =>
    intro t t' h
    cases h
    exact Relation.ReflTransGen.refl
  | cons p ps ih =>
    intro t t' h
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, hr⟩ := h
    exact Relation.ReflTransGen.head (stepAt_sound p _ _ hu) (ih _ _ hr)

theorem subAt_sound (p : List Bool) :
    ∀ t s : Term, subAt p t = some s → Sub s t := by
  induction p with
  | nil =>
    intro t s h
    cases h
    exact Sub.refl _
  | cons d p ih =>
    intro t s h
    cases t with
    | X => cases d <;> simp [subAt] at h
    | app f a =>
      cases d with
      | false => exact Sub.appL _ (ih _ _ h)
      | true => exact Sub.appR _ (ih _ _ h)

/-- The positions of the 17 contracted redexes. -/
def path : List (List Bool) :=
  [[false, false, false],
   [false, false],
   [false],
   [],
   [],
   [true],
   [true],
   [true, true],
   [true, true, true],
   [true, true, true],
   [true, true, true, true],
   [true, true, true, true, true],
   [true, true, true, true, true, true],
   [true, true, true, true, true, true],
   [true, true, true, true, true, true, true],
   [true, true, true, true, true, true, true, true],
   [true, true, true, true, true, true, true, true, true]]

end W22

/-- `X(X(X(X(XXX))))XXX(XXX)X(XXXX)(XXXX)`, 22 leaves. -/
def T22 : Term :=
  X ⬝ (X ⬝ (X ⬝ (X ⬝ (X ⬝ X ⬝ X)))) ⬝ X ⬝ X ⬝ X ⬝ (X ⬝ X ⬝ X) ⬝ X ⬝ (X ⬝ X ⬝ X ⬝ X) ⬝ (X ⬝ X ⬝ X ⬝ X)

/-- `T22` reduces to a term that contains `b (Q (Q (Q b)))`. -/
theorem T22_reaches : ∃ t', Relation.ReflTransGen Step3 T22 t' ∧ Sub (T 3) t' := by
  have key : (W22.run W22.path T22).bind
      (W22.subAt [true, true, true, true, true, true, true, true, true, true]) = some (T 3) := by
    decide
  obtain ⟨t', hr, hs⟩ := Option.bind_eq_some_iff.mp key
  exact ⟨t', W22.run_sound _ _ _ hr, W22.subAt_sound _ _ _ hs⟩

/-- `T22` is not strongly normalising. -/
theorem S3_T22_not_acc : ¬ Acc (fun t' t => Step3 t t') T22 := fun h => by
  obtain ⟨t', hr, hs⟩ := T22_reaches
  exact no_acc_aux h t' hr ⟨3, hs⟩

end SoleCombinator
