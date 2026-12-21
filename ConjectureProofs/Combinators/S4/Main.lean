import ConjectureProofs.Combinators.S4.Invariant

/-!
# The sole combinatory calculus `S₄` is not terminating

**Result.** `U X X X`, with `U = X X P N V`, `P = X X X`, `N = X P X`, `V = X X X N N`, has an
infinite reduction for `S₄ x y z w v → z (x w v) (y w v)`.

The proof is `computations/combinators/s4/fresh/PROOF.md` (audited in `../audit/AUDIT.md`). The
finite computations (Lemmas U, T, C, B) are certificates checked by the kernel
(`S4/Data/Cert*.lean`), read back through the soundness theorems of `S4/Claims.lean` and
`S4/InstEq.lean`. The invariant argument is `S4/Invariant.lean`. This file is the glue.
-/

namespace SoleCombinator
open Term

def P : Term := X ⬝ X ⬝ X
def N : Term := X ⬝ P ⬝ X
def V : Term := X ⬝ X ⬝ X ⬝ N ⬝ N
def U : Term := X ⬝ X ⬝ P ⬝ N ⬝ V

theorem U_XXX_eq : U ⬝ X ⬝ X ⬝ X = S4.UXXX := rfl

theorem S4_not_acc : ¬ Acc (fun t' t => Step4 t t') (U ⬝ X ⬝ X ⬝ X) := by
  rw [U_XXX_eq]
  exact S4.not_acc_UXXX

theorem S4_infinite_reduction : ∃ f : ℕ → Term, f 0 = U ⬝ X ⬝ X ⬝ X ∧ ∀ n, Step4 (f n) (f (n + 1)) := by
  have key : ∀ t : {t : Term // ¬ Acc (fun t' t => Step4 t t') t},
      ∃ t' : {t : Term // ¬ Acc (fun t' t => Step4 t t') t}, Step4 t.1 t'.1 := by
    rintro ⟨t, ht⟩
    by_contra hcon
    push Not at hcon
    apply ht
    refine Acc.intro t fun u hu => ?_
    by_contra hu'
    exact hcon ⟨u, hu'⟩ hu
  choose g hg using key
  refine ⟨fun n => (g^[n] ⟨U ⬝ X ⬝ X ⬝ X, S4_not_acc⟩).1, rfl, fun n => ?_⟩
  show Step4 (g^[n] ⟨U ⬝ X ⬝ X ⬝ X, S4_not_acc⟩).1 (g^[n + 1] ⟨U ⬝ X ⬝ X ⬝ X, S4_not_acc⟩).1
  rw [Function.iterate_succ_apply']
  exact hg _

theorem S4_not_terminating : ¬ Terminating Step4 := by
  intro h
  exact h (by obtain ⟨f, -, hf⟩ := S4_infinite_reduction; exact ⟨f, hf⟩)

end SoleCombinator
