import ConjectureProofs.Combinators.Min.SN
import ConjectureProofs.Combinators.Min.TablesSound
import ConjectureProofs.Combinators.Min.Data.S4
import ConjectureProofs.Combinators.Min.Data.S3

/-!
# Lower bounds on the size of a non-terminating `S₃` / `S₄` term

Every `S₄` term with at most 13 leaves, and every `S₃` term with at most 13 leaves, is strongly
normalising. Weak normalisation is kernel-checked by a certificate (`Cert.check`,
`decide +kernel`, data in `Data/S4.lean`, `Data/S3.lean`); strong normalisation follows by
Klop's lemma (`SN.lean`).

The pipeline theorems `*_of_leaves_le_data` hold at whatever bound the data module carries.
`S4_bound_ok` / `S3_bound_ok` are the only gap between them and the final statements: they
are `by decide`. The data is generated at bound 13 for both rules; a larger bound for `S₃` is
possible but costs build time (about 31 minutes at 14 by projection).
-/

namespace SoleCombinator
open _root_.SoleCombinator.Min

theorem S4_wn_of_leaves_le_data (t : Term) (h : leaves t ≤ Data.S4.bound) :
    ∃ n, Relation.ReflTransGen Step4 t n ∧ ∀ u, ¬ Step4 n u := by
  have := Cert.wn_of_check (rl := .s4) Data.S4.check_ok (t := t) h
  rw [step4_eq]; exact this

theorem S3_wn_of_leaves_le_data (t : Term) (h : leaves t ≤ Data.S3.bound) :
    ∃ n, Relation.ReflTransGen Step3 t n ∧ ∀ u, ¬ Step3 n u := by
  have := Cert.wn_of_check (rl := .s3) Data.S3.check_ok (t := t) h
  rw [step3_eq]; exact this

theorem S4_bound_ok : 13 ≤ Data.S4.bound := by
  decide

theorem S3_bound_ok : 13 ≤ Data.S3.bound := by
  decide

theorem S4_wn_of_leaves_le (t : Term) (h : leaves t ≤ 13) :
    ∃ n, Relation.ReflTransGen Step4 t n ∧ ∀ u, ¬ Step4 n u :=
  S4_wn_of_leaves_le_data t (h.trans S4_bound_ok)

theorem S3_wn_of_leaves_le (t : Term) (h : leaves t ≤ 13) :
    ∃ n, Relation.ReflTransGen Step3 t n ∧ ∀ u, ¬ Step3 n u :=
  S3_wn_of_leaves_le_data t (h.trans S3_bound_ok)

theorem S4_sn_of_leaves_le (t : Term) (h : leaves t ≤ 13) : Acc (fun t' t => Step4 t t') t :=
  S4_sn_of_wn t (S4_wn_of_leaves_le t h)

theorem S3_sn_of_leaves_le (t : Term) (h : leaves t ≤ 13) : Acc (fun t' t => Step3 t t') t :=
  S3_sn_of_wn t (S3_wn_of_leaves_le t h)

end SoleCombinator
