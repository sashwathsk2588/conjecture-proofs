import Mathlib

/-!
# Sole combinatory calculi: definitions

Terms are built from one combinator `X` by application. A combinator is given by one rewrite rule,
applicable at any position of a term. This file fixes the terms and the two rules studied here,
both taken from Figure 1 of K. Nakano and M. Iwami, *Disproving Termination of Non-Erasing Sole
Combinatory Calculus with Tree Automata* (CIAA 2024; arXiv:2406.14305), where their termination is
left open:

* `S₃ x y z w v → x y (z v) (w v)`
* `S₄ x y z w v → z (x w v) (y w v)`

These are Smullyan's combinators of that name. They are not the family `Sₙ` of Curry and Feys.
-/

namespace SoleCombinator

/-- Terms over a single combinator `X`. -/
inductive Term : Type
  | X : Term
  | app : Term → Term → Term
  deriving DecidableEq, Repr

@[inherit_doc] infixl:70 " ⬝ " => Term.app

open Term

/-- One-step reduction for `S₃`: `X x y z w v → x y (z v) (w v)`, at any position. -/
inductive Step3 : Term → Term → Prop
  | root (x y z w v : Term) : Step3 (X ⬝ x ⬝ y ⬝ z ⬝ w ⬝ v) (x ⬝ y ⬝ (z ⬝ v) ⬝ (w ⬝ v))
  | appL {f f' : Term} (a : Term) : Step3 f f' → Step3 (f ⬝ a) (f' ⬝ a)
  | appR (f : Term) {a a' : Term} : Step3 a a' → Step3 (f ⬝ a) (f ⬝ a')

/-- One-step reduction for `S₄`: `X x y z w v → z (x w v) (y w v)`, at any position. -/
inductive Step4 : Term → Term → Prop
  | root (x y z w v : Term) : Step4 (X ⬝ x ⬝ y ⬝ z ⬝ w ⬝ v) (z ⬝ (x ⬝ w ⬝ v) ⬝ (y ⬝ w ⬝ v))
  | appL {f f' : Term} (a : Term) : Step4 f f' → Step4 (f ⬝ a) (f' ⬝ a)
  | appR (f : Term) {a a' : Term} : Step4 a a' → Step4 (f ⬝ a) (f ⬝ a')

/-- A reduction relation is terminating when it admits no infinite reduction sequence. -/
def Terminating (R : Term → Term → Prop) : Prop :=
  ¬ ∃ f : ℕ → Term, ∀ n, R (f n) (f (n + 1))

/-- `Q = X X X X`. -/
def Q : Term := X ⬝ X ⬝ X ⬝ X

/-- `b = X (X X X) X Q Q`, a normal form with 13 leaves. -/
def b : Term := X ⬝ (X ⬝ X ⬝ X) ⬝ X ⬝ Q ⬝ Q

end SoleCombinator
