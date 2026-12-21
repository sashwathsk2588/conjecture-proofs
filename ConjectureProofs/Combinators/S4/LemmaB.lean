import ConjectureProofs.Combinators.S4.Frame
import ConjectureProofs.Combinators.S4.Claims
import ConjectureProofs.Combinators.S4.InstEq
import ConjectureProofs.Combinators.S4.Data.CertB

/-!
# Lemma B (base, `nf(U a b)` then 1308 digits)

Certificate: `Data.CertB` (11551 reduction claims; instance equalities `e6`, `nest6`, `lvl6`,
`lvl5`, `lvl4`). Valuation `σX` (so `a = b = c = X`). The start node is matched against the
literal term below by `Store.termEq` (kernel `decide`).
-/

namespace SoleCombinator.S4
open Term Data

/-- `U X X X`, written out (26 leaves). `Main.lean` proves `U ⬝ X ⬝ X ⬝ X = UXXX` by `rfl`. -/
def UXXX : Term :=
  X ⬝ X ⬝ (X ⬝ X ⬝ X) ⬝ (X ⬝ (X ⬝ X ⬝ X) ⬝ X) ⬝
    (X ⬝ X ⬝ X ⬝ (X ⬝ (X ⬝ X ⬝ X) ⬝ X) ⬝ (X ⬝ (X ⬝ X ⬝ X) ⬝ X)) ⬝ X ⬝ X ⬝ X

theorem db_var1 (σ : ℕ → Term) : G.denote σ 1 = σ 1 :=
  Store.denote_var (by decide +kernel)

theorem db_var2 (σ : ℕ → Term) : G.denote σ 15 = σ 2 :=
  Store.denote_var (by decide +kernel)

theorem db_var3 (σ : ℕ → Term) : G.denote σ 21 = σ 3 :=
  Store.denote_var (by decide +kernel)

/-- Agreement of `zv z6` with the `θ` of `ie_e6` / `ie_nest6`. -/
theorem agrees_z6 {θ : List (ℕ × ℕ)}
    (key : ∀ p ∈ θ, (p.1 = 1 ∧ p.2 = 1) ∨ (p.1 = 2 ∧ p.2 = 15) ∨ (p.1 = 3 ∧ p.2 = 21) ∨
      (401 ≤ p.1 ∧ p.1 ≤ 424 ∧ p.2 = idTH6Tab (p.1 - 400))) :
    ICert.Agrees G θ σX (zv z6) := by
  intro k v hk
  have h := key (k, v) hk
  dsimp only at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
  · rw [db_var1]; simp [σX, zv]
  · rw [db_var2]; simp [σX, zv]
  · rw [db_var3]; simp [σX, zv]
  · rw [zv_of (z := z6) (k := k) (by omega) (by omega), h3]
    rfl

/-- One wrapper level of the base nest: `denote σX n = W (denote σX hid) (pe k)`. -/
theorem lvl_gen {ic : ICert} {k n hid : ℕ} (hk : 4 ≤ k ∧ k ≤ 6)
    (hok : ic.ok G = true) (htop : ic.asserts 80 180 n = true)
    (key : ∀ p ∈ ic.θ, (p.1 = 1 ∧ p.2 = 1) ∨ (p.1 = 2 ∧ p.2 = 15) ∨ (p.1 = 3 ∧ p.2 = 21) ∨
      (p.1 = 600 ∧ p.2 = hid) ∨
      (602 ≤ p.1 ∧ p.1 ≤ 616 ∧
        ((4 ≤ p.1 - 600 ∧ p.1 - 600 ≤ 9 ∧ p.2 = idCTab (p.1 - 600)) ∨
         ((p.1 - 600 < 4 ∨ 9 < p.1 - 600) ∧ p.2 = idPETab k (p.1 - 600))))) :
    G.denote σX n = W (G.denote σX hid) (pe k) := by
  have e := ICert.sound (s := G) (c := ic) (σ := σX) (ρ := wv (G.denote σX hid) (pe k)) G_wf
    hok htop (by
    intro k' v hk'
    have h := key (k', v) hk'
    dsimp only at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, h3 | h3⟩
    · rw [db_var1]; simp [wv, σX]
    · rw [db_var2]; simp [wv, σX]
    · rw [db_var3]; simp [wv, σX]
    · rw [wv_hole]
    · obtain ⟨a, b, hv⟩ := h3
      rw [wv_of h1 h2, hv]
      simp only [pe, if_pos (show 4 ≤ k' - 600 ∧ k' - 600 ≤ 9 from ⟨a, b⟩)]
      unfold c
      rfl
    · obtain ⟨a, hv⟩ := h3
      rw [wv_of h1 h2, hv]
      unfold pe
      rw [if_neg (by omega)])
  exact e

/-- **Lemma B.**`U X X X →⁺ C[Σθ6]`. -/
theorem base_step : Reach4 UXXX (Sig z6) := by
  have h := Cert.sound_asserts (c := CertB.red) G_wf CertB.red_ok CertB.red_top σX
  have hs : G.denote σX 5791 = UXXX :=
    Store.termEq_sound G_wf (fun _ _ _ => rfl) (by decide +kernel)
  have e := ICert.sound (s := G) (c := CertB.ie_e6) (σ := σX) (ρ := zv z6) G_wf
    CertB.ie_e6_ok CertB.ie_e6_top (agrees_z6 (by decide +kernel))
  have h' : Reach4 (G.denote σX 5791) (G.denote σX 20589) := h
  have e' : G.denote σX 20589 = Sig z6 := e
  rw [hs, e'] at h'
  exact h'

/-- `nest6 = W(W(W(nest3; p4); p5); p6)`, each level with `e4..e9 = c4..c9`
(`ie_nest6`, `ie_lvl6`, `ie_lvl5`, `ie_lvl4`). -/
theorem nest6_eq : nest6 = W (W (W nest3 (pe 4)) (pe 5)) (pe 6) := by
  have e := ICert.sound (s := G) (c := CertB.ie_nest6) (σ := σX) (ρ := zv z6) G_wf
    CertB.ie_nest6_ok CertB.ie_nest6_top (agrees_z6 (by decide +kernel))
  have l6 := lvl_gen (ic := CertB.ie_lvl6) (k := 6) (n := 13522) (hid := 11295) (by decide)
    CertB.ie_lvl6_ok CertB.ie_lvl6_top (by decide +kernel)
  have l5 := lvl_gen (ic := CertB.ie_lvl5) (k := 5) (n := 11295) (hid := 3326) (by decide)
    CertB.ie_lvl5_ok CertB.ie_lvl5_top (by decide +kernel)
  have l4 := lvl_gen (ic := CertB.ie_lvl4) (k := 4) (n := 3326) (hid := 2453) (by decide)
    CertB.ie_lvl4_ok CertB.ie_lvl4_top (by decide +kernel)
  have n3 : nest3 = G.denote σX 2453 := rfl
  have e' : nest6 = G.denote σX 13522 := e.symm
  rw [e', l6, l5, l4, n3]

end SoleCombinator.S4
