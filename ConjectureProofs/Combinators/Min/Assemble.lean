import ConjectureProofs.Combinators.Min.Cert

/-!
# Assembling `Cert.check` from kernel-checked pieces

Measured: one `decide +kernel` costs about 1 ms and 200 KB of kernel memory per checked object
(store node, claim, pair), and the memory is released between declarations. The full check at
`S₄`, bound 13 (about 200 000 objects) needs about 40 GB in one declaration, so it is cut into
pieces of at most ~5 000 objects, each `decide +kernel`, and reassembled here by ordinary proofs.

Pieces are `Tr.allAux p d b w = true` for a named sub-trie `d` of the store, the claims or a
table (the generator knows each sub-trie's `base` and `w`). A named node `d := node d₁ d₂` is
assembled from its children by `allAux_node`. The three `*_of` lemmas then rebuild `check`.
-/

namespace SoleCombinator.Min
open SoleCombinator.S4 (Tr)

theorem allAux_node {α : Type} (p : ℕ → α → Bool) (l r : Tr α) (b w : ℕ) :
    Tr.allAux p (.node l r) b w = (Tr.allAux p l b (2 * w) && Tr.allAux p r (b + w) (2 * w)) :=
  rfl

/-- Assembly step for a named trie node: both halves checked ⇒ the node is checked. -/
theorem allAux_node_of {α : Type} {p : ℕ → α → Bool} {l r : Tr α} {b w : ℕ}
    (hl : Tr.allAux p l b (2 * w) = true) (hr : Tr.allAux p r (b + w) (2 * w) = true) :
    Tr.allAux p (.node l r) b w = true := by
  rw [allAux_node, hl, hr]; rfl

namespace Cert

theorem pairOK_of {c : Cert} {i j : ℕ} {tj tk ti : Tr ℕ} {rij : Tr (Tr (ℕ × ℕ))}
    (hj : c.tabs.get j = some tj) (hk : c.tabs.get (i - j) = some tk)
    (hi : c.tabs.get i = some ti) (hr : (c.res.get i).bind (·.get j) = some rij)
    (h : tj.all (c.pairBody i tk ti rij) = true) : c.pairOK i j = true := by
  simp [pairOK, hj, hk, hi, hr, h]

theorem allBelow_of {n : ℕ} {f : ℕ → Bool} (h : ∀ k, k < n → f k = true) :
    allBelow n f = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n), ih fun k hk => h k (Nat.lt_succ_of_lt hk)⟩

theorem pairsOK_of {c : Cert}
    (h : ∀ i j, 2 ≤ i → i ≤ c.N → 1 ≤ j → j < i → c.pairOK i j = true) : c.pairsOK = true := by
  unfold pairsOK
  refine allBelow_of fun i hi => ?_
  rcases Nat.lt_or_ge i 2 with h2 | h2
  · simp [Nat.ble_eq, show i ≤ 1 by omega]
  · refine Bool.or_eq_true_iff.mpr (Or.inr (allBelow_of fun j hj => ?_))
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rfl
    · exact Bool.or_eq_true_iff.mpr (Or.inr (h i j h2 (by omega) hj0 hj))

theorem check_of {rl : Rl} {c : Cert} (h1 : c.store.wf = true)
    (h2 : c.claims.all (c.checkClaim rl) = true) (h3 : c.tab1OK = true)
    (h4 : c.pairsOK = true) : c.check rl = true := by
  simp [check, h1, h2, h3, h4]

end Cert
end SoleCombinator.Min
