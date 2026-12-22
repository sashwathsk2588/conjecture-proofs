import ConjectureProofs.Combinators.Min.Sound

/-!
# Soundness of the claims

A claim `(u, b, r)` that passes `Cert.checkClaim` asserts `⟦u⟧ ⟦b⟧ →* ⟦r⟧`.
-/

namespace SoleCombinator.Min
open Term Relation
open SoleCombinator.S4 (Tr)

namespace Cert

/-- What claim `cl` asserts. -/
def Sem (rl : Rl) (c : Cert) (cl : Claim) : Prop :=
  ReflTransGen (RStep rl.rho) (c.store.denote cl.u ⬝ c.store.denote cl.b) (c.store.denote cl.r)

/-- A sub-claim reference that `Cert.sub` accepts is a smaller claim about `(u, b)`. -/
theorem sub_spec {c : Cert} {bound k u b r : ℕ} (h : c.sub bound k u b = some r) :
    k < bound ∧ ∃ cl, c.claims.get k = some cl ∧ cl.u = u ∧ cl.b = b ∧ cl.r = r := by
  unfold sub at h
  split_ifs at h with h1
  · cases hg : c.claims.get k with
    | none => simp [hg] at h
    | some cl =>
      simp only [hg] at h
      split_ifs at h with h2
      · simp only [Bool.and_eq_true, Nat.beq_eq] at h2
        cases h
        exact ⟨by simpa using h1, cl, rfl, h2.1, h2.2, rfl⟩

private theorem sub_sem {rl : Rl} {c : Cert} {k k' u b r : ℕ}
    (IH : ∀ j < k, ∀ cl, c.claims.get j = some cl → Sem rl c cl)
    (h : c.sub k k' u b = some r) :
    ReflTransGen (RStep rl.rho) (c.store.denote u ⬝ c.store.denote b) (c.store.denote r) := by
  obtain ⟨hk, cl, hg, h1, h2, h3⟩ := sub_spec h
  have := IH k' hk cl hg
  unfold Sem at this
  rw [h1, h2, h3] at this
  exact this

private theorem red4_sound {c : Cert} (hs : c.store.wf = true)
    (IH : ∀ j < k, ∀ cl, c.claims.get j = some cl → Sem .s4 c cl)
    {u b r : ℕ} {ks : List ℕ} (h : c.red4 k u b ks = some r) :
    ReflTransGen (RStep ρ4) (c.store.denote u ⬝ c.store.denote b) (c.store.denote r) := by
  match ks, h with
  | [k1, k2, k3, k4, k5, k6], h =>
    simp only [red4] at h
    rcases hsp : c.store.spine4 u with _ | ⟨c1, c2, c3, c4⟩
    · simp [hsp] at h
    simp only [hsp] at h
    rcases e1 : c.sub k k1 c1 c4 with _ | r1
    · simp [e1] at h
    simp only [e1] at h
    rcases e2 : c.sub k k2 r1 b with _ | r2
    · simp [e2] at h
    simp only [e2] at h
    rcases e3 : c.sub k k3 c2 c4 with _ | r3
    · simp [e3] at h
    simp only [e3] at h
    rcases e4 : c.sub k k4 r3 b with _ | r4
    · simp [e4] at h
    simp only [e4] at h
    rcases e5 : c.sub k k5 c3 r2 with _ | r5
    · simp [e5] at h
    simp only [e5] at h
    have s1 := sub_sem (rl := .s4) IH e1
    have s2 := sub_sem (rl := .s4) IH e2
    have s3 := sub_sem (rl := .s4) IH e3
    have s4 := sub_sem (rl := .s4) IH e4
    have s5 := sub_sem (rl := .s4) IH e5
    have s6 := sub_sem (rl := .s4) IH h
    have sp := MStore.spine4_sound hs hsp
    rw [sp]
    refine ReflTransGen.head (RStep.root _ _ _ _ _) ?_
    show ReflTransGen (RStep ρ4) (ρ4 _ _ _ _ _) _
    unfold ρ4
    have a2 : ReflTransGen (RStep ρ4) (c.store.denote c1 ⬝ c.store.denote c4 ⬝ c.store.denote b)
        (c.store.denote r2) :=
      (rt_app s1 .refl).trans s2
    have a4 : ReflTransGen (RStep ρ4) (c.store.denote c2 ⬝ c.store.denote c4 ⬝ c.store.denote b)
        (c.store.denote r4) :=
      (rt_app s3 .refl).trans s4
    exact (rt_app (rt_app .refl a2) a4).trans ((rt_app s5 .refl).trans s6)

private theorem red3_sound {c : Cert} (hs : c.store.wf = true)
    (IH : ∀ j < k, ∀ cl, c.claims.get j = some cl → Sem .s3 c cl)
    {u b r : ℕ} {ks : List ℕ} (h : c.red3 k u b ks = some r) :
    ReflTransGen (RStep ρ3) (c.store.denote u ⬝ c.store.denote b) (c.store.denote r) := by
  match ks, h with
  | [k1, k2, k3, k4, k5], h =>
    simp only [red3] at h
    rcases hsp : c.store.spine4 u with _ | ⟨c1, c2, c3, c4⟩
    · simp [hsp] at h
    simp only [hsp] at h
    rcases e1 : c.sub k k1 c1 c2 with _ | r1
    · simp [e1] at h
    simp only [e1] at h
    rcases e2 : c.sub k k2 c3 b with _ | r2
    · simp [e2] at h
    simp only [e2] at h
    rcases e3 : c.sub k k3 r1 r2 with _ | r3
    · simp [e3] at h
    simp only [e3] at h
    rcases e4 : c.sub k k4 c4 b with _ | r4
    · simp [e4] at h
    simp only [e4] at h
    have s1 := sub_sem (rl := .s3) IH e1
    have s2 := sub_sem (rl := .s3) IH e2
    have s3 := sub_sem (rl := .s3) IH e3
    have s4 := sub_sem (rl := .s3) IH e4
    have s5 := sub_sem (rl := .s3) IH h
    have sp := MStore.spine4_sound hs hsp
    rw [sp]
    refine ReflTransGen.head (RStep.root _ _ _ _ _) ?_
    show ReflTransGen (RStep ρ3) (ρ3 _ _ _ _ _) _
    unfold ρ3
    exact (rt_app ((rt_app s1 s2).trans s3) s4).trans s5

/-- Every claim that passes its local check holds. Strong induction on the claim index;
`triv` is reflexivity and `denote_app`; `red` is one root step (`spine4_sound`, `RStep.root`
with `ρ3` or `ρ4`) followed by `rt_app` congruences through the sub-claims (`sub_spec` and the
induction hypothesis). -/
theorem claims_sound {rl : Rl} {c : Cert} (hs : c.store.wf = true)
    (h : c.claims.all (c.checkClaim rl) = true) :
    ∀ k cl, c.claims.get k = some cl → Sem rl c cl := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro cl hk
    have hc := Tr.all_get h hk
    cases cl with
    | triv u b r =>
      unfold checkClaim at hc
      cases hn : c.store.node r with
      | x => simp [hn] at hc
      | app f a t =>
        simp only [hn, Bool.and_eq_true, Nat.beq_eq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        unfold Sem
        simp only [Claim.u, Claim.b, Claim.r]
        rw [MStore.denote_app hs hn]
    | red u b r ks =>
      unfold checkClaim at hc
      cases hr : c.red rl k u b ks with
      | none => simp [hr] at hc
      | some r' =>
        simp only [hr, Nat.beq_eq] at hc
        subst hc
        unfold Sem
        simp only [Claim.u, Claim.b, Claim.r]
        cases rl with
        | s4 => exact red4_sound hs ih hr
        | s3 => exact red3_sound hs ih hr

end Cert
end SoleCombinator.Min
