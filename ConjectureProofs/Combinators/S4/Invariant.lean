import ConjectureProofs.Combinators.S4.LemmaU
import ConjectureProofs.Combinators.S4.LemmaT
import ConjectureProofs.Combinators.S4.LemmaC
import ConjectureProofs.Combinators.S4.LemmaB

/-!
# S4: the invariant (`PROOF.md` §3 Corollary U*, §4)

`Inv t :⇔ ∃ θ, t = Σθ ∧ NestOK (NP θ)`. From the four lemmas:
* `unitStar` (Corollary U*): induction on `NestOK`, Lemma U at each level, three units at the base;
* `inv_step`: Lemma T, then U*, then Lemma C;
* `inv_base`: Lemma B;
* `not_acc_UXXX`: the `Acc` argument of `S3.lean`, with `Good t :⇔ ∃ s, Sub s t ∧ Inv s`.

Everything in this file is proved from the statements of the lemma files.
-/

namespace SoleCombinator.S4
open Term

/-- The counter: a stack of wrappers over `nest6`, each with `e4..e9 = c4..c9`. -/
inductive NestOK : Term → Prop
  | base : NestOK nest6
  | wrap {x : Term} (e : ℕ → Term) (he : ∀ i, 4 ≤ i → i ≤ 9 → e i = c i) :
      NestOK x → NestOK (W x e)

/-- Registers after Corollary U*: `R*`, then the unchanged history, then some `b'`. -/
def finalRegs (r27 b' : Term) : ℕ → Term :=
  fun i => if i ≤ 26 then Rstar i else if i = 27 then r27 else b'

private theorem wrap_eq {r : ℕ → Term} (hc : ∀ i, 4 ≤ i → i ≤ 9 → r i = c i) (x : Term)
    {e : ℕ → Term} (he : ∀ i, 4 ≤ i → i ≤ 9 → e i = c i) :
    W x e = W x (fun i => if 4 ≤ i ∧ i ≤ 9 then r i else e i) := by
  apply W_congr
  intro i _ _
  split_ifs with h
  · rw [he i h.1 h.2, hc i h.1 h.2]
  · rfl

private theorem pe_const (k : ℕ) : ∀ i, 4 ≤ i → i ≤ 9 → pe k i = c i := by
  intro i h4 h9
  simp [pe, h4, h9]

/-- **Corollary U\*.** -/
theorem unitStar {x : Term} (hx : NestOK x) :
    ∀ r : ℕ → Term, r 1 = x → (∀ i, 4 ≤ i → i ≤ 9 → r i = c i) →
      ∃ b', Reach4 (F r) (F (finalRegs (r 27) b')) := by
  induction hx with
  | wrap e he _ ih =>
    rename_i x _
    intro r h1 hc
    obtain ⟨b₁, hb₁⟩ := unit_step r x e (h1.trans (wrap_eq hc x he))
    obtain ⟨b₂, hb₂⟩ := ih (shift r x e b₁) (by simp [shift])
      (fun i h4 h9 => by
        simp only [shift, show i ≠ 1 by omega, show 4 ≤ i ∧ i ≤ 9 from ⟨h4, h9⟩, ↓reduceIte]
        exact hc i h4 h9)
    refine ⟨b₂, hb₁.trans ?_⟩
    have h27 : shift r x e b₁ 27 = r 27 := by simp [shift]
    rwa [h27] at hb₂
  | base =>
    intro r h1 hc
    have h1' := h1.trans nest6_eq
    -- level 6
    obtain ⟨b₁, hb₁⟩ := unit_step r (W (W nest3 (pe 4)) (pe 5)) (pe 6)
      (h1'.trans (wrap_eq hc _ (pe_const 6)))
    set r₁ := shift r (W (W nest3 (pe 4)) (pe 5)) (pe 6) b₁ with hr₁
    have hc₁ : ∀ i, 4 ≤ i → i ≤ 9 → r₁ i = c i := fun i h4 h9 => by
      simp only [hr₁, shift, show i ≠ 1 by omega, show 4 ≤ i ∧ i ≤ 9 from ⟨h4, h9⟩,
        ↓reduceIte]
      exact hc i h4 h9
    -- level 5
    obtain ⟨b₂, hb₂⟩ := unit_step r₁ (W nest3 (pe 4)) (pe 5)
      ((show r₁ 1 = _ by simp [hr₁, shift]).trans (wrap_eq hc₁ _ (pe_const 5)))
    set r₂ := shift r₁ (W nest3 (pe 4)) (pe 5) b₂ with hr₂
    have hc₂ : ∀ i, 4 ≤ i → i ≤ 9 → r₂ i = c i := fun i h4 h9 => by
      simp only [hr₂, shift, show i ≠ 1 by omega, show 4 ≤ i ∧ i ≤ 9 from ⟨h4, h9⟩,
        ↓reduceIte]
      exact hc₁ i h4 h9
    -- level 4
    obtain ⟨b₃, hb₃⟩ := unit_step r₂ nest3 (pe 4)
      ((show r₂ 1 = _ by simp [hr₂, shift]).trans (wrap_eq hc₂ _ (pe_const 4)))
    have hfin : F (shift r₂ nest3 (pe 4) b₃) = F (finalRegs (r 27) b₃) := by
      apply F_congr
      intro i hi1 hi28
      have h49 : 4 ≤ i → i ≤ 9 → r i = c i := hc i
      interval_cases i <;> simp_all [shift, finalRegs, Rstar, bank, pe]
    exact ⟨b₃, hb₁.trans (hb₂.trans (hfin ▸ hb₃))⟩

/-- `Σθ` with a well-formed counter. -/
def Inv (t : Term) : Prop := ∃ z : ℕ → Term, t = Sig z ∧ NestOK (NP z)

/-- **Step.** `Inv t → ∃ t', t →⁺ C[t'] ∧ Inv t'`. -/
theorem inv_step {t : Term} (h : Inv t) : ∃ t', Reach4 t t' ∧ Inv t' := by
  obtain ⟨z, rfl, hn⟩ := h
  have hx : NestOK (frT z 1) := by
    rw [frT_one]
    exact NestOK.wrap _ (fun i h4 h9 => by simp [h4, h9]) hn
  obtain ⟨b', h2⟩ := unitStar hx (frT z) rfl (fun i h4 h9 => frT_const z h4 h9)
  rw [frT_27] at h2
  have h3 := close_step (thP z) b'
  refine ⟨Sig (Function.update (thP z) 24 b'), (trans_step z).trans (h2.trans h3), _, rfl, ?_⟩
  rw [NP_congr (z' := thP z) (fun j _ hj => by simp [Function.update, show j ≠ 24 by omega]),
    NP_thP]
  exact hx

/-- **Base.** `U X X X →⁺ C[E6]` and `Inv E6`. -/
theorem inv_base : ∃ t, Reach4 UXXX t ∧ Inv t :=
  ⟨Sig z6, base_step, z6, rfl, NestOK.base⟩

/-- A term containing a term satisfying the invariant. -/
def Good (t : Term) : Prop := ∃ s, Sub s t ∧ Inv s

theorem good_step {t : Term} (h : Good t) : ∃ t', Relation.TransGen Step4 t t' ∧ Good t' := by
  obtain ⟨s, hs, hinv⟩ := h
  obtain ⟨s', ⟨u, hu, hsub⟩, hinv'⟩ := inv_step hinv
  obtain ⟨t', ht', hsub'⟩ := lift_sub4_tg hs hu
  exact ⟨t', ht', s', hsub.trans hsub', hinv'⟩

theorem no_acc_aux {t : Term} (hacc : Acc (fun t' t => Step4 t t') t) :
    ∀ t', Relation.ReflTransGen Step4 t t' → Good t' → False := by
  induction hacc with
  | intro t _ ih =>
    intro t' hrt hg
    obtain ⟨t'', htg, hg''⟩ := good_step hg
    obtain ⟨u, hu, hut⟩ := Relation.TransGen.head'_iff.mp (Relation.TransGen.trans_right hrt htg)
    exact ih u hu t'' hut hg''

theorem not_acc_UXXX : ¬ Acc (fun t' t => Step4 t t') UXXX := fun h => by
  obtain ⟨t, ⟨u, hu, hsub⟩, hinv⟩ := inv_base
  obtain ⟨v, hv, hvu⟩ := Relation.TransGen.head'_iff.mp hu
  exact no_acc_aux (h.inv hv) u hvu ⟨t, hsub, hinv⟩

end SoleCombinator.S4
