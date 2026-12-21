import ConjectureProofs.Combinators.S3

/-!
# Sole combinatory calculi: acceptance check

This file proves nothing new. It restates the results independently of the file that proves them,
so that a change to a statement or a definition breaks the build here, and it fails the build if a
theorem picks up an axiom beyond those listed.
-/

open SoleCombinator Term

/-- The rule is `X x y z w v → x y (z v) (w v)`, as in Figure 1 of Nakano and Iwami (arXiv:2406.14305). -/
example (x y z w v : Term) : Step3 (X ⬝ x ⬝ y ⬝ z ⬝ w ⬝ v) (x ⬝ y ⬝ (z ⬝ v) ⬝ (w ⬝ v)) :=
  Step3.root x y z w v

/-- The witness written out: `b b` with `b = X (X X X) X (X X X X) (X X X X)`, 26 leaves. -/
example : b ⬝ b =
    (X ⬝ (X ⬝ X ⬝ X) ⬝ X ⬝ (X ⬝ X ⬝ X ⬝ X) ⬝ (X ⬝ X ⬝ X ⬝ X)) ⬝
      (X ⬝ (X ⬝ X ⬝ X) ⬝ X ⬝ (X ⬝ X ⬝ X ⬝ X) ⬝ (X ⬝ X ⬝ X ⬝ X)) := rfl

/-- `b b` is not strongly normalising. -/
example : ¬ Acc (fun t' t => Step3 t t') (b ⬝ b) := S3_bb_not_acc

/-- An infinite reduction sequence starts at `b b`. -/
example : ∃ f : ℕ → Term, f 0 = b ⬝ b ∧ ∀ n, Step3 (f n) (f (n + 1)) := S3_infinite_reduction

/-- `S₃` is not terminating. -/
example : ¬ Terminating Step3 := S3_not_terminating

/-- info: 'SoleCombinator.S3_bb_not_acc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms S3_bb_not_acc

/-- info: 'SoleCombinator.S3_infinite_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms S3_infinite_reduction

/-- info: 'SoleCombinator.S3_not_terminating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms S3_not_terminating
