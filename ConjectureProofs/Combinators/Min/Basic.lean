import ConjectureProofs.Combinators.Defs

/-!
# Smallest non-terminating terms: basic notions

`leaves t` counts the occurrences of `X` in `t`. `ldSum t` is the sum, over the leaves of `t`, of
their *left depth* (the number of function-part edges on the path from the root). It is the
second component of the `S₃` measure (see `Min/Measure.lean`).

`Normal R t`, `WN R t` and `SN R t` are the usual notions for a relation on terms. `SN R t` is
written with `Acc` exactly as in the target theorems.
-/

namespace SoleCombinator
open Term

/-- The number of occurrences of `X` in a term. -/
def leaves : Term → ℕ
  | X => 1
  | app a b => leaves a + leaves b

namespace Min

/-- Sum over the leaves of their left depth. -/
def ldSum : Term → ℕ
  | X => 0
  | app a b => ldSum a + leaves a + ldSum b

/-- The number of arguments on the left spine: `spineLen (h a₁ … aₖ) = k` when `h = X`. -/
def spineLen : Term → ℕ
  | X => 0
  | app f _ => spineLen f + 1

/-- `t` has no reduct. -/
def Normal (R : Term → Term → Prop) (t : Term) : Prop := ∀ u, ¬ R t u

/-- `t` reduces to a normal form. -/
def WN (R : Term → Term → Prop) (t : Term) : Prop :=
  ∃ n, Relation.ReflTransGen R t n ∧ Normal R n

/-- `t` admits no infinite reduction, in the form used by the target theorems. -/
def SN (R : Term → Term → Prop) (t : Term) : Prop := Acc (fun t' t => R t t') t

theorem leaves_pos (t : Term) : 1 ≤ leaves t := by
  induction t with
  | X => simp [leaves]
  | app a b iha _ => simp only [leaves]; omega

theorem leaves_eq_one {t : Term} (h : leaves t = 1) : t = X := by
  cases t with
  | X => rfl
  | app a b =>
    have := leaves_pos a; have := leaves_pos b
    simp only [leaves] at h; omega

/-- `ldSum t ≤ leaves t ^ 2`: every left depth is below the number of leaves. -/
theorem ldSum_le (t : Term) : ldSum t ≤ leaves t ^ 2 := by
  induction t with
  | X => simp [ldSum]
  | app a b iha ihb =>
    simp only [ldSum, leaves]
    have := leaves_pos a; have := leaves_pos b
    nlinarith

end Min
end SoleCombinator
