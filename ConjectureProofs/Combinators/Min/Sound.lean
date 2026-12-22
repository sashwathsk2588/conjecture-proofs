import ConjectureProofs.Combinators.Min.Cert

/-!
# Soundness of `Cert.check`

If `c.check rl = true`, every term with at most `c.N` leaves is weakly normalising for
`RStep rl.rho` (that is `Step3` or `Step4`, by `step3_eq` / `step4_eq`).

Layers:
1. this file: term facts (`normal_app`, `spineLen_succ_le_leaves`) and store facts
   (`denote_app`, `spine4_sound`, `tag_sound`: tag `≤ 4` ⇒ normal);
2. `ClaimsSound.lean`: every checked claim `(u, b, r)` gives `⟦u⟧ ⟦b⟧ →* ⟦r⟧`;
3. `TablesSound.lean`: every term with `i ≤ N` leaves reduces to a normal form (`tables_sound`),
   hence `wn_of_check`.
-/

namespace SoleCombinator.Min
open Term Relation
open SoleCombinator.S4 (Tr)

/-- A normal function part with fewer than four arguments and a normal argument: normal. -/
theorem normal_app {ρ : Term → Term → Term → Term → Term → Term} {f a : Term}
    (hf : Normal (RStep ρ) f) (ha : Normal (RStep ρ) a) (hs : spineLen f < 4) :
    Normal (RStep ρ) (f ⬝ a) := by
  intro u h
  rcases h with ⟨x, y, z, w, v⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · simp [spineLen] at hs
  · exact hf _ h
  · exact ha _ h

/-- A redex has six leaves, so a term with a step has at least six. -/
theorem six_le_leaves {ρ : Term → Term → Term → Term → Term → Term} {t u : Term}
    (h : RStep ρ t u) : 6 ≤ leaves t := by
  induction h with
  | root x y z w v =>
    simp only [leaves]
    have := leaves_pos x; have := leaves_pos y; have := leaves_pos z
    have := leaves_pos w; have := leaves_pos v; omega
  | appL a _ ih => simp only [leaves]; omega
  | appR f _ ih => simp only [leaves]; omega

theorem spineLen_lt_leaves (t : Term) : spineLen t < leaves t := by
  induction t with
  | X => simp [spineLen, leaves]
  | app f a ihf _ => have := leaves_pos a; simp only [spineLen, leaves]; omega

/-- A normal form with at most four spine arguments has more leaves than arguments, and so has
every term reducing to it (a term with a step has at least six leaves). -/
theorem spineLen_succ_le_leaves {ρ : Term → Term → Term → Term → Term → Term} {t n : Term}
    (h : ReflTransGen (RStep ρ) t n) (hn : spineLen n ≤ 4) : spineLen n + 1 ≤ leaves t := by
  rcases h.cases_head with rfl | ⟨t', ht, _⟩
  · exact spineLen_lt_leaves t
  · have := six_le_leaves ht; omega

namespace MStore
variable {s : MStore}

theorem denote_x {i : ℕ} (h : s.node i = .x) : s.denote i = X := by
  rw [denote, h]

/-- The wf check, read at one node. -/
theorem wf_app (hs : s.wf = true) {i f a t : ℕ} (h : s.node i = .app f a t) :
    f < i ∧ a < i ∧ t = s.tagOf f a := by
  have hg : s.get i = some (.app f a t) := by
    unfold node at h
    cases hgi : s.get i with
    | none => simp [hgi] at h
    | some n => simp [hgi] at h; rw [h]
  have hp := S4.Tr.all_get hs hg
  simp only [Bool.and_eq_true, Nat.blt_eq] at hp
  exact ⟨hp.1.1, hp.1.2, Nat.eq_of_beq_eq_true hp.2⟩

/-- In a well-formed store an application node denotes the application of its children. -/
theorem denote_app (hs : s.wf = true) {i f a t : ℕ} (h : s.node i = .app f a t) :
    s.denote i = s.denote f ⬝ s.denote a := by
  obtain ⟨hf, ha, -⟩ := wf_app hs h
  rw [denote, h]
  simp [hf, ha]

theorem spine4_sound (hs : s.wf = true) {u c1 c2 c3 c4 : ℕ}
    (h : s.spine4 u = some (c1, c2, c3, c4)) :
    s.denote u = X ⬝ s.denote c1 ⬝ s.denote c2 ⬝ s.denote c3 ⬝ s.denote c4 := by
  unfold spine4 at h
  split at h <;> simp at h
  rename_i u3 d4 t4 h4
  split at h <;> try simp at h
  rename_i u2 d3 t3 h3
  split at h <;> try simp at h
  rename_i u1 d2 t2 h2
  split at h <;> try simp at h
  rename_i u0 d1 t1 h1
  split at h <;> simp at h
  rename_i h0
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rw [denote_app hs h4, denote_app hs h3, denote_app hs h2, denote_app hs h1, denote_x h0]

/-- A tag `≤ 4` means: a normal form with `tag` arguments on its spine. -/
theorem tag_sound (hs : s.wf = true) (ρ : Term → Term → Term → Term → Term → Term) {i : ℕ}
    (h : s.tag i ≤ 4) : spineLen (s.denote i) = s.tag i ∧ Normal (RStep ρ) (s.denote i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    cases hn : s.node i with
    | x =>
      rw [denote_x hn]
      refine ⟨by simp [tag, hn, spineLen], fun u hu => ?_⟩
      cases hu
    | app f a t =>
      obtain ⟨hf, ha, ht⟩ := wf_app hs hn
      have htag : s.tag i = t := by simp [tag, hn]
      rw [htag] at h ⊢
      rw [denote_app hs hn]
      unfold tagOf at ht
      split_ifs at ht with hc
      · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
        obtain ⟨h1, h2⟩ := ih f hf (by omega)
        obtain ⟨-, h4⟩ := ih a ha hc.2
        exact ⟨by simp [spineLen, h1, ht], normal_app h2 h4 (by omega)⟩
      · omega

end MStore

end SoleCombinator.Min
