import ConjectureProofs.Combinators.S4.Main

/-!
# A 16-leaf term with an infinite `S₄` reduction

`T16 = X X X (X (X X) X (X X) X) X X X X X X` reduces in four steps to `U X X X`, the 26-leaf term
of `S4/Main.lean`, so it is not strongly normalising either.

The four steps (the redex is the head `X` with its first five arguments, except in the last step,
where it is the fifth argument of the head):

    X X X A X X · X X X X            →  A P P · X X X X              with A = X (X X) X (X X) X
    X (X X) X (X X) X P · P X X X X  →  X X (X X X P) (X X P) · P X X X X
    X X (X X X P) (X X P) P X · X X X →  X X P N (X X X P P X) · X X X
    X X P N (X X X P P X) X X X      →  X X P N (P N N) X X X  =  U X X X
-/

namespace SoleCombinator
open Term

/-- `X X X (X (X X) X (X X) X) X X X X X X`, 16 leaves. -/
def T16 : Term :=
  X ⬝ X ⬝ X ⬝ (X ⬝ (X ⬝ X) ⬝ X ⬝ (X ⬝ X) ⬝ X) ⬝ X ⬝ X ⬝ X ⬝ X ⬝ X ⬝ X

/-- `T16` reduces to `U X X X` in four steps. -/
theorem T16_reaches_UXXX : Relation.TransGen Step4 T16 (U ⬝ X ⬝ X ⬝ X) := by
  have s1 : Step4 T16
      ((X ⬝ (X ⬝ X) ⬝ X ⬝ (X ⬝ X) ⬝ X) ⬝ (X ⬝ X ⬝ X) ⬝ (X ⬝ X ⬝ X) ⬝ X ⬝ X ⬝ X ⬝ X) :=
    Step4.appL _ (Step4.appL _ (Step4.appL _ (Step4.appL _
      (Step4.root X X (X ⬝ (X ⬝ X) ⬝ X ⬝ (X ⬝ X) ⬝ X) X X))))
  have s2 : Step4
      ((X ⬝ (X ⬝ X) ⬝ X ⬝ (X ⬝ X) ⬝ X) ⬝ (X ⬝ X ⬝ X) ⬝ (X ⬝ X ⬝ X) ⬝ X ⬝ X ⬝ X ⬝ X)
      (X ⬝ X ⬝ (X ⬝ X ⬝ X ⬝ P) ⬝ (X ⬝ X ⬝ P) ⬝ P ⬝ X ⬝ X ⬝ X ⬝ X) :=
    Step4.appL _ (Step4.appL _ (Step4.appL _ (Step4.appL _ (Step4.appL _
      (Step4.root (X ⬝ X) X (X ⬝ X) X P)))))
  have s3 : Step4
      (X ⬝ X ⬝ (X ⬝ X ⬝ X ⬝ P) ⬝ (X ⬝ X ⬝ P) ⬝ P ⬝ X ⬝ X ⬝ X ⬝ X)
      (X ⬝ X ⬝ P ⬝ N ⬝ (X ⬝ X ⬝ X ⬝ P ⬝ P ⬝ X) ⬝ X ⬝ X ⬝ X) :=
    Step4.appL _ (Step4.appL _ (Step4.appL _
      (Step4.root X (X ⬝ X ⬝ X ⬝ P) (X ⬝ X ⬝ P) P X)))
  have s4 : Step4
      (X ⬝ X ⬝ P ⬝ N ⬝ (X ⬝ X ⬝ X ⬝ P ⬝ P ⬝ X) ⬝ X ⬝ X ⬝ X)
      (U ⬝ X ⬝ X ⬝ X) :=
    Step4.appL _ (Step4.appL _ (Step4.appL _ (Step4.appR _ (Step4.root X X P P X))))
  exact ((Relation.TransGen.single s1).tail s2 |>.tail s3).tail s4

/-- `T16` is not strongly normalising. -/
theorem S4_T16_not_acc : ¬ Acc (fun t' t => Step4 t t') T16 := by
  intro h
  have key : ∀ {a b : Term}, Relation.TransGen Step4 a b →
      Acc (fun t' t => Step4 t t') a → Acc (fun t' t => Step4 t t') b := by
    intro a b hab
    induction hab with
    | single s => exact fun ha => ha.inv s
    | tail _ s ih => exact fun ha => (ih ha).inv s
  exact S4_not_acc (key T16_reaches_UXXX h)

end SoleCombinator
