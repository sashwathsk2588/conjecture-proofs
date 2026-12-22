import ConjectureProofs.Combinators.Min.Main
import ConjectureProofs.Combinators.S4.Witness16
import ConjectureProofs.Combinators.S3Witness22

/-!
# How small can a term with an infinite reduction be?

Two-sided bounds on the least number of leaves of a term that is not strongly normalising.

* `S₄`: no term with at most 13 leaves; one with 16 leaves. So the least size is 14, 15 or 16.
* `S₃`: no term with at most 13 leaves; one with 22 leaves. So the least size is between 14 and 22.

The lower ends are what the kernel checks here. An exhaustive search outside Lean
(`computations/combinators/s3/min/`) finds a normal form for every `S₃` term with at most 21
leaves; together with `S3_sn_of_wn` that would give exactly 22, but the search itself is not
checked by Lean.
-/

namespace SoleCombinator
open Term Min

/-- `S₄`: every term with at most 13 leaves is strongly normalising, and the 16-leaf term `T16`
is not. -/
theorem S4_min_witness_bounds :
    (∀ t : Term, leaves t ≤ 13 → Acc (fun t' t => Step4 t t') t) ∧
    leaves T16 = 16 ∧ ¬ Acc (fun t' t => Step4 t t') T16 :=
  ⟨S4_sn_of_leaves_le, by decide, S4_T16_not_acc⟩

/-- `S₃`: every term with at most 13 leaves is strongly normalising, and the 22-leaf term `T22`
is not. -/
theorem S3_min_witness_bounds :
    (∀ t : Term, leaves t ≤ 13 → Acc (fun t' t => Step3 t t') t) ∧
    leaves T22 = 22 ∧ ¬ Acc (fun t' t => Step3 t t') T22 :=
  ⟨S3_sn_of_leaves_le, by decide, S3_T22_not_acc⟩

end SoleCombinator
