import ConjectureProofs.Combinators.Defs

/-! Frozen statements for the S₃ result. Bodies are `sorry` here; `ConjectureProofs/Combinators/S3.lean`
must prove exactly these, with these names. -/
namespace SoleCombinator
open Term

/-- The term `b b` is not strongly normalising: it is not accessible for the converse of `Step3`. -/
theorem S3_bb_not_acc : ¬ Acc (fun t' t => Step3 t t') (b ⬝ b) := sorry

/-- There is an infinite `S₃` reduction sequence starting at `b b`. -/
theorem S3_infinite_reduction : ∃ f : ℕ → Term, f 0 = b ⬝ b ∧ ∀ n, Step3 (f n) (f (n + 1)) := sorry

/-- `S₃` is not terminating. -/
theorem S3_not_terminating : ¬ Terminating Step3 := sorry

end SoleCombinator
