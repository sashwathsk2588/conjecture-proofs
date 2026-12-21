import ConjectureProofs.Combinators.S4.Frame
import ConjectureProofs.Combinators.S4.Claims
import ConjectureProofs.Combinators.S4.InstEq
import ConjectureProofs.Combinators.S4.Data.CertT

/-!
# Lemma T (transition, 112 digits), schematic in `z1..z24`

Certificate: `Data.CertT` (1041 reduction claims; instance equalities `fr`, `w1`, `v27`, `np`,
`npvars`, and the closedness certificate `closed` for `c1..c26` and `R*`).
Every statement below holds for every valuation `z`, because the certificate is checked for an
arbitrary valuation `σ` and we take `σ := zv z`.
-/

namespace SoleCombinator.S4
open Term Data

/-- `Σθ →⁺ C[Fr θ]` (reduction claims + `ie_fr`). Proved here from the soundness theorems, as
the worked example of a bridge proof for the other lemmas. -/
theorem trans_step (z : ℕ → Term) : Reach4 (Sig z) (F (frT z)) := by
  have h := Cert.sound_asserts (c := CertT.red) G_wf CertT.red_ok CertT.red_top (zv z)
  have e := ICert.sound (s := G) (c := CertT.ie_fr) (σ := zv z) (ρ := fv (frT z)) G_wf
    CertT.ie_fr_ok CertT.ie_fr_top (by
    intro k v hk
    simp only [CertT.ie_fr, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
    have hv1 : G.node 1 = .var 1 := by decide +kernel
    have hv2 : G.node 15 = .var 2 := by decide +kernel
    have hv3 : G.node 21 = .var 3 := by decide +kernel
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hk
    · rw [Store.denote_var hv1]; rfl
    · rw [Store.denote_var hv2]; rfl
    · rw [Store.denote_var hv3]; rfl
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    all_goals (rw [fv_of (by omega) (by omega)]; rfl))
  have h' : Reach4 (G.denote (zv z) idSIG) (G.denote (zv z) idFR) := h
  have e' : G.denote (zv z) idFR = F (frT z) := e
  rw [e'] at h'
  exact h'

/-- `Fr.v4..v9 = c4..c9`: the register nodes are the very nodes `c4..c9` (`decide` on ids), which
are closed (`ie_closed`). -/
theorem d_var1 (σ : ℕ → Term) : G.denote σ 1 = σ 1 :=
  Store.denote_var (by decide +kernel)

theorem d_var2 (σ : ℕ → Term) : G.denote σ 15 = σ 2 :=
  Store.denote_var (by decide +kernel)

theorem d_var3 (σ : ℕ → Term) : G.denote σ 21 = σ 3 :=
  Store.denote_var (by decide +kernel)

/-- A node certified closed reads the same under `zv z` and `σX`. -/
theorem closed_eq (z : ℕ → Term) {k n : ℕ} (h : CertT.ie_closed.asserts k n n = true) :
    G.denote (zv z) n = G.denote σX n := by
  refine ICert.sound (s := G) (c := CertT.ie_closed) (σ := zv z) (ρ := σX) G_wf
    CertT.ie_closed_ok h ?_
  intro k' v hk
  simp only [CertT.ie_closed, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [d_var1]; simp [σX, zv]
  · rw [d_var2]; simp [σX, zv]
  · rw [d_var3]; simp [σX, zv]

theorem closed_c (z : ℕ → Term) {i : ℕ} (h4 : 4 ≤ i) (h9 : i ≤ 9) :
    G.denote (zv z) (idCTab i) = c i := by
  unfold c
  interval_cases i
  · exact closed_eq z CertT.ie_closed_55
  · exact closed_eq z CertT.ie_closed_268
  · exact closed_eq z CertT.ie_closed_273
  · exact closed_eq z CertT.ie_closed_318
  · exact closed_eq z CertT.ie_closed_372
  · exact closed_eq z CertT.ie_closed_373

/-- Agreement of `zv (thP z)` with the `z1..z23` entries of a certificate's `θ`. -/
theorem agrees_thP (z : ℕ → Term) {θ : List (ℕ × ℕ)}
    (key : ∀ p ∈ θ, (p.1 = 1 ∧ p.2 = 1) ∨ (p.1 = 2 ∧ p.2 = 15) ∨ (p.1 = 3 ∧ p.2 = 21) ∨
      (401 ≤ p.1 ∧ p.1 ≤ 423 ∧ p.2 = idTHPTab (p.1 - 400))) :
    ICert.Agrees G θ (zv z) (zv (thP z)) := by
  intro k v hk
  have h := key (k, v) hk
  dsimp only at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, hv⟩
  · rw [d_var1]; simp [zv]
  · rw [d_var2]; simp [zv]
  · rw [d_var3]; simp [zv]
  · rw [hv, zv_of (z := thP z) (k := k) (by omega) (by omega)]
    rfl

theorem frT_const (z : ℕ → Term) {i : ℕ} (h4 : 4 ≤ i) (h9 : i ≤ 9) : frT z i = c i := by
  have hid : idFRTTab i = idCTab i := by interval_cases i <;> rfl
  unfold frT
  rw [hid]
  exact closed_c z h4 h9

/-- `Fr.v1 = W(NP; …)` with `e4..e9 = c4..c9` (`ie_w1`, `ie_closed`). -/
theorem frT_one (z : ℕ → Term) :
    frT z 1 = W (NP z) (fun i => if 4 ≤ i ∧ i ≤ 9 then c i else frW z i) := by
  have key : ∀ p ∈ CertT.ie_w1.θ, (p.1 = 1 ∧ p.2 = 1) ∨ (p.1 = 2 ∧ p.2 = 15) ∨
      (p.1 = 3 ∧ p.2 = 21) ∨ (p.1 = 600 ∧ p.2 = 1548) ∨
      (602 ≤ p.1 ∧ p.1 ≤ 616 ∧
        ((4 ≤ p.1 - 600 ∧ p.1 - 600 ≤ 9 ∧ p.2 = idCTab (p.1 - 600)) ∨
         ((p.1 - 600 < 4 ∨ 9 < p.1 - 600) ∧ p.2 = idFRWTab (p.1 - 600)))) := by
    decide +kernel
  have e := ICert.sound (s := G) (c := CertT.ie_w1) (σ := zv z)
    (ρ := wv (NP z) (fun i => if 4 ≤ i ∧ i ≤ 9 then c i else frW z i)) G_wf
    CertT.ie_w1_ok CertT.ie_w1_top (by
    intro k v hk
    have h := key (k, v) hk
    dsimp only at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, h3 | h3⟩
    · rw [d_var1]; simp [wv, zv]
    · rw [d_var2]; simp [wv, zv]
    · rw [d_var3]; simp [wv, zv]
    · rw [wv_hole]; rfl
    · obtain ⟨a, b, hv⟩ := h3
      rw [hv, wv_of h1 h2, closed_c z a b]
      rw [if_pos ⟨a, b⟩]
    · obtain ⟨a, hv⟩ := h3
      rw [hv, wv_of h1 h2]
      rw [if_neg (by omega)]
      rfl)
  exact e

/-- `Fr.v27 = Σ.v27 θ'` (`ie_v27`). -/
theorem frT_27 (z : ℕ → Term) : frT z 27 = sig27 (thP z) := by
  have key : ∀ p ∈ CertT.ie_v27.θ, (p.1 = 1 ∧ p.2 = 1) ∨ (p.1 = 2 ∧ p.2 = 15) ∨
      (p.1 = 3 ∧ p.2 = 21) ∨ (401 ≤ p.1 ∧ p.1 ≤ 423 ∧ p.2 = idTHPTab (p.1 - 400)) := by
    decide +kernel
  have e := ICert.sound (s := G) (c := CertT.ie_v27) (σ := zv z) (ρ := zv (thP z)) G_wf
    CertT.ie_v27_ok CertT.ie_v27_top (agrees_thP z key)
  exact e

/-- `NP θ' = Fr.v1` (`ie_np`). -/
theorem NP_thP (z : ℕ → Term) : NP (thP z) = frT z 1 := by
  have key : ∀ p ∈ CertT.ie_np.θ, (p.1 = 1 ∧ p.2 = 1) ∨ (p.1 = 2 ∧ p.2 = 15) ∨
      (p.1 = 3 ∧ p.2 = 21) ∨ (401 ≤ p.1 ∧ p.1 ≤ 423 ∧ p.2 = idTHPTab (p.1 - 400)) := by
    decide +kernel
  have e := ICert.sound (s := G) (c := CertT.ie_np) (σ := zv z) (ρ := zv (thP z)) G_wf
    CertT.ie_np_ok CertT.ie_np_top (agrees_thP z key)
  exact e.symm

/-- `vars(NP) ⊆ V27 = {z1..z23}` (`ie_npvars`). -/
theorem NP_congr {z z' : ℕ → Term} (h : ∀ j, 1 ≤ j → j ≤ 23 → z j = z' j) : NP z = NP z' := by
  have key : ∀ p ∈ CertT.ie_npvars.θ, (p.1 = 1 ∧ p.2 = 1) ∨ (p.1 = 2 ∧ p.2 = 15) ∨
      (p.1 = 3 ∧ p.2 = 21) ∨ (401 ≤ p.1 ∧ p.1 ≤ 423 ∧ G.node p.2 = Node.var p.1) := by
    decide +kernel
  have e := ICert.sound (s := G) (c := CertT.ie_npvars) (σ := zv z') (ρ := zv z) G_wf
    CertT.ie_npvars_ok CertT.ie_npvars_top (by
    intro k v hk
    have hh := key (k, v) hk
    dsimp only at hh
    rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, hv⟩
    · rw [d_var1]; simp [zv]
    · rw [d_var2]; simp [zv]
    · rw [d_var3]; simp [zv]
    · rw [Store.denote_var hv, zv_of (z := z) (k := k) (by omega) (by omega),
        zv_of (z := z') (k := k) (by omega) (by omega)]
      exact h _ (by omega) (by omega))
  exact e.symm

end SoleCombinator.S4
