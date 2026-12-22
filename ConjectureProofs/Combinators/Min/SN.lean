import ConjectureProofs.Combinators.Min.Measure

/-!
# Weak normalisation implies strong normalisation, for `S₃` and `S₄`

Klop's lemma (`Min/Klop.lean`) with local confluence (`Min/Rule.lean`) and the increasing
measures (`Min/Measure.lean`): `leaves` for `S₄`, `mu3 = leaves ^ 3 - ldSum` for `S₃`.
This replaces the cited theorem "orthogonal + non-erasing: WN ⇒ SN" for these two systems.
-/

namespace SoleCombinator
open _root_.SoleCombinator.Min

theorem S4_sn_of_wn (t : Term)
    (h : ∃ n, Relation.ReflTransGen Step4 t n ∧ ∀ u, ¬ Step4 n u) :
    Acc (fun t' t => Step4 t t') t := by
  obtain ⟨n, htn, hn⟩ := h
  exact klop leaves (fun _ _ => leaves_lt4) wcr4 htn hn

theorem S3_sn_of_wn (t : Term)
    (h : ∃ n, Relation.ReflTransGen Step3 t n ∧ ∀ u, ¬ Step3 n u) :
    Acc (fun t' t => Step3 t t') t := by
  obtain ⟨n, htn, hn⟩ := h
  exact klop mu3 (fun _ _ => mu3_lt) wcr3 htn hn

end SoleCombinator
