import ConjectureProofs.Combinators.S3
import ConjectureProofs.Combinators.S4.Main
import ConjectureProofs.Combinators.MinWitness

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

/-! ## `S₄` -/

/-- The rule is `X x y z w v → z (x w v) (y w v)`, as in Figure 1 of Nakano and Iwami (arXiv:2406.14305). -/
example (x y z w v : Term) : Step4 (X ⬝ x ⬝ y ⬝ z ⬝ w ⬝ v) (z ⬝ (x ⬝ w ⬝ v) ⬝ (y ⬝ w ⬝ v)) :=
  Step4.root x y z w v

/-- The witness written out: `U X X X` with `U = X X P N V`, `P = X X X`, `N = X P X`, `V = X X X N N`;
26 leaves. -/
example : U ⬝ X ⬝ X ⬝ X =
    X ⬝ X ⬝ (X ⬝ X ⬝ X) ⬝ (X ⬝ (X ⬝ X ⬝ X) ⬝ X) ⬝
      (X ⬝ X ⬝ X ⬝ (X ⬝ (X ⬝ X ⬝ X) ⬝ X) ⬝ (X ⬝ (X ⬝ X ⬝ X) ⬝ X)) ⬝ X ⬝ X ⬝ X := rfl

/-- `U X X X` is not strongly normalising. -/
example : ¬ Acc (fun t' t => Step4 t t') (U ⬝ X ⬝ X ⬝ X) := S4_not_acc

/-- An infinite reduction sequence starts at `U X X X`. -/
example : ∃ f : ℕ → Term, f 0 = U ⬝ X ⬝ X ⬝ X ∧ ∀ n, Step4 (f n) (f (n + 1)) := S4_infinite_reduction

/-- `S₄` is not terminating. -/
example : ¬ Terminating Step4 := S4_not_terminating

/-- info: 'SoleCombinator.S4_not_acc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms S4_not_acc

/-- info: 'SoleCombinator.S4_infinite_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms S4_infinite_reduction

/-- info: 'SoleCombinator.S4_not_terminating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms S4_not_terminating

/-! The two certificate checkers are proved sound without `Classical.choice`. -/

/-- info: 'SoleCombinator.S4.Cert.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms S4.Cert.sound

/-- info: 'SoleCombinator.S4.ICert.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms S4.ICert.sound

/-! ## Smallest terms with an infinite reduction -/

/-- The leaf count used in the bounds: the number of occurrences of `X`. -/
example : SoleCombinator.leaves X = 1 ∧ ∀ a b : Term, SoleCombinator.leaves (a ⬝ b) = SoleCombinator.leaves a + SoleCombinator.leaves b :=
  ⟨rfl, fun _ _ => rfl⟩

/-- For both rules, a term that reaches a normal form has no infinite reduction. -/
example (t : Term) (h : ∃ n, Relation.ReflTransGen Step4 t n ∧ ∀ u, ¬ Step4 n u) :
    Acc (fun t' t => Step4 t t') t := S4_sn_of_wn t h

example (t : Term) (h : ∃ n, Relation.ReflTransGen Step3 t n ∧ ∀ u, ¬ Step3 n u) :
    Acc (fun t' t => Step3 t t') t := S3_sn_of_wn t h

/-- `S₄`: no term with at most 13 leaves has an infinite reduction; the 16-leaf term
`X X X (X (X X) X (X X) X) X X X X X X` has one. -/
example :
    (∀ t : Term, SoleCombinator.leaves t ≤ 13 → Acc (fun t' t => Step4 t t') t) ∧
    SoleCombinator.leaves (X ⬝ X ⬝ X ⬝ (X ⬝ (X ⬝ X) ⬝ X ⬝ (X ⬝ X) ⬝ X) ⬝ X ⬝ X ⬝ X ⬝ X ⬝ X ⬝ X) = 16 ∧
    ¬ Acc (fun t' t => Step4 t t')
      (X ⬝ X ⬝ X ⬝ (X ⬝ (X ⬝ X) ⬝ X ⬝ (X ⬝ X) ⬝ X) ⬝ X ⬝ X ⬝ X ⬝ X ⬝ X ⬝ X) :=
  S4_min_witness_bounds

/-- `S₃`: no term with at most 13 leaves has an infinite reduction; the 22-leaf term
`X(X(X(X(XXX))))XXX(XXX)X(XXXX)(XXXX)` has one. -/
example :
    (∀ t : Term, SoleCombinator.leaves t ≤ 13 → Acc (fun t' t => Step3 t t') t) ∧
    SoleCombinator.leaves (X ⬝ (X ⬝ (X ⬝ (X ⬝ (X ⬝ X ⬝ X)))) ⬝ X ⬝ X ⬝ X ⬝ (X ⬝ X ⬝ X) ⬝ X ⬝
      (X ⬝ X ⬝ X ⬝ X) ⬝ (X ⬝ X ⬝ X ⬝ X)) = 22 ∧
    ¬ Acc (fun t' t => Step3 t t')
      (X ⬝ (X ⬝ (X ⬝ (X ⬝ (X ⬝ X ⬝ X)))) ⬝ X ⬝ X ⬝ X ⬝ (X ⬝ X ⬝ X) ⬝ X ⬝
        (X ⬝ X ⬝ X ⬝ X) ⬝ (X ⬝ X ⬝ X ⬝ X)) :=
  S3_min_witness_bounds

/-- info: 'SoleCombinator.S4_min_witness_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms S4_min_witness_bounds

/-- info: 'SoleCombinator.S3_min_witness_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms S3_min_witness_bounds

/-- info: 'SoleCombinator.S4_sn_of_wn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms S4_sn_of_wn

/-- info: 'SoleCombinator.S3_sn_of_wn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms S3_sn_of_wn
