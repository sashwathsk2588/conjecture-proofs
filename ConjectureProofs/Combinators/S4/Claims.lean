import ConjectureProofs.Combinators.S4.Store
import ConjectureProofs.Combinators.S4.Basics

/-!
# S4 certificates: reduction claims and their checker

A certificate is a trie of *claims*. Claim `k` asserts a relation between two node ids and gives
a rule that justifies it from claims with smaller indices. The checker `Cert.ok` looks at each
claim locally (a few trie lookups), so its cost is linear in the number of claims. Claims are
about node ids, hence about every occurrence of a shared subterm at once: a claim proved once is
used by every parent that refers to that node. This is where sharing pays.

Relations (for a valuation `σ`, writing `⟦i⟧` for `s.denote σ i`):
* `rt`:  `ReflTransGen Step4 ⟦src⟧ ⟦dst⟧`
* `tg`:  `TransGen Step4 ⟦src⟧ ⟦dst⟧`
* `ctx`: `Reach4 ⟦src⟧ ⟦dst⟧`, i.e. `⟦src⟧ →⁺ C[⟦dst⟧]`
-/

namespace SoleCombinator.S4
open Term

inductive Rel : Type
  | rt | tg | ctx
  deriving DecidableEq, Repr

/-- The relation obtained by composing two claims. -/
def Rel.comp : Rel → Rel → Rel
  | .ctx, _ => .ctx
  | _, .ctx => .ctx
  | .tg, _ => .tg
  | _, .tg => .tg
  | .rt, .rt => .rt

def Rel.beq : Rel → Rel → Bool
  | .rt, .rt => true
  | .tg, .tg => true
  | .ctx, .ctx => true
  | _, _ => false

inductive Rule : Type
  /-- `rt`, `src = dst`. -/
  | refl
  /-- `tg`: `src` is `X x y z w v` and `dst` is `z (x w v) (y w v)`, one root step. -/
  | root
  /-- `rt`: `src = f a`, `dst = f' a'`, claim `c₁ : f ⇒ f'`, claim `c₂ : a ⇒ a'` (`rt` or `tg`). -/
  | cong (c₁ c₂ : ℕ)
  /-- `src ⇒ m` by `c₁` and `m ⇒ dst` by `c₂`; the relation is `Rel.comp`. -/
  | trans (c₁ c₂ : ℕ)
  /-- `ctx`: claim `c : src ⇒ r` with `tg` or `ctx`, and `dst` is at path `p` in `r`. -/
  | sub (c : ℕ) (p : List Bool)
  deriving Repr

structure Claim : Type where
  rel : Rel
  src : ℕ
  dst : ℕ
  rule : Rule
  deriving Repr

/-- A certificate: a store and its claims. -/
structure Cert : Type where
  store : Store
  claims : Tr Claim

namespace Cert

def claim (c : Cert) (k : ℕ) : Claim := (c.claims.get k).getD ⟨.rt, 0, 0, .refl⟩

/-- `s = X x y z w v` and `t = z (x w v) (y w v)`. Twelve lookups. -/
def isRootStep (s : Store) (i j : ℕ) : Bool :=
  match s.node i with
  | .app i4 v => match s.node i4 with
    | .app i3 w => match s.node i3 with
      | .app i2 z => match s.node i2 with
        | .app i1 y => match s.node i1 with
          | .app i0 x => match s.node i0 with
            | .x => match s.node j with
              | .app j1 q => match s.node j1 with
                | .app z' p => match s.node p with
                  | .app p1 v' => match s.node p1 with
                    | .app x' w' => match s.node q with
                      | .app q1 v'' => match s.node q1 with
                        | .app y' w'' =>
                          Nat.beq z z' && Nat.beq x x' && Nat.beq w w' && Nat.beq v v' &&
                          Nat.beq y y' && Nat.beq w w'' && Nat.beq v v''
                        | _ => false
                      | _ => false
                    | _ => false
                  | _ => false
                | _ => false
              | _ => false
            | _ => false
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  | _ => false

/-- The local check of claim `k`. Every referenced claim has a smaller index. -/
def checkClaim (c : Cert) (k : ℕ) (cl : Claim) : Bool :=
  match cl.rule with
  | .refl => Rel.beq cl.rel .rt && Nat.beq cl.src cl.dst
  | .root => Rel.beq cl.rel .tg && isRootStep c.store cl.src cl.dst
  | .cong c₁ c₂ =>
    Rel.beq cl.rel .rt && Nat.blt c₁ k && Nat.blt c₂ k &&
    (match c.store.node cl.src, c.store.node cl.dst with
     | .app f a, .app f' a' =>
       let k₁ := c.claim c₁
       let k₂ := c.claim c₂
       !(Rel.beq k₁.rel .ctx) && !(Rel.beq k₂.rel .ctx) &&
       Nat.beq k₁.src f && Nat.beq k₁.dst f' && Nat.beq k₂.src a && Nat.beq k₂.dst a'
     | _, _ => false)
  | .trans c₁ c₂ =>
    let k₁ := c.claim c₁
    let k₂ := c.claim c₂
    Nat.blt c₁ k && Nat.blt c₂ k && Rel.beq cl.rel (k₁.rel.comp k₂.rel) &&
    Nat.beq k₁.src cl.src && Nat.beq k₁.dst k₂.src && Nat.beq k₂.dst cl.dst
  | .sub c₁ p =>
    let k₁ := c.claim c₁
    Rel.beq cl.rel .ctx && Nat.blt c₁ k && !(Rel.beq k₁.rel .rt) && Nat.beq k₁.src cl.src &&
    (match c.store.follow k₁.dst p with
     | some j => Nat.beq j cl.dst
     | none => false)

/-- Every claim checks locally. The store's well-formedness `c.store.wf` is checked once,
separately, because all certificates share one store. -/
def ok (c : Cert) : Bool := c.claims.all c.checkClaim

/-- Claim `k` exists and asserts `rel src dst`. -/
def asserts (c : Cert) (k : ℕ) (rel : Rel) (src dst : ℕ) : Bool :=
  match c.claims.get k with
  | some cl => Rel.beq cl.rel rel && Nat.beq cl.src src && Nat.beq cl.dst dst
  | none => false

/-- The meaning of a claim under a valuation. -/
def Holds (s : Store) (σ : ℕ → Term) (cl : Claim) : Prop :=
  match cl.rel with
  | .rt => Relation.ReflTransGen Step4 (s.denote σ cl.src) (s.denote σ cl.dst)
  | .tg => Relation.TransGen Step4 (s.denote σ cl.src) (s.denote σ cl.dst)
  | .ctx => Reach4 (s.denote σ cl.src) (s.denote σ cl.dst)

theorem isRootStep_sound {s : Store} (hs : s.wf = true) {i j : ℕ} (σ : ℕ → Term)
    (h : isRootStep s i j = true) :
    Relation.TransGen Step4 (s.denote σ i) (s.denote σ j) := by
  unfold isRootStep at h
  split at h <;> try (simp at h; done)
  rename_i i4 v e1
  split at h <;> try (simp at h; done)
  rename_i i3 w e2
  split at h <;> try (simp at h; done)
  rename_i i2 z e3
  split at h <;> try (simp at h; done)
  rename_i i1 y e4
  split at h <;> try (simp at h; done)
  rename_i i0 x e5
  split at h <;> try (simp at h; done)
  rename_i e6
  split at h <;> try (simp at h; done)
  rename_i j1 q f1
  split at h <;> try (simp at h; done)
  rename_i z' p f2
  split at h <;> try (simp at h; done)
  rename_i p1 v' f3
  split at h <;> try (simp at h; done)
  rename_i x' w' f4
  split at h <;> try (simp at h; done)
  rename_i q1 v'' f5
  split at h <;> try (simp at h; done)
  rename_i y' w'' f6
  simp only [Bool.and_eq_true, Nat.beq_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  have h2 := Nat.eq_of_beq_eq_true h2
  have h3 := Nat.eq_of_beq_eq_true h3
  have h4 := Nat.eq_of_beq_eq_true h4
  have h5 := Nat.eq_of_beq_eq_true h5
  have h6 := Nat.eq_of_beq_eq_true h6
  have h7 := Nat.eq_of_beq_eq_true h7
  subst h1 h2 h3 h4 h5 h6 h7
  rw [Store.denote_app hs e1, Store.denote_app hs e2, Store.denote_app hs e3,
    Store.denote_app hs e4, Store.denote_app hs e5,
    Store.denote_x e6, Store.denote_app hs f1, Store.denote_app hs f2, Store.denote_app hs f3,
    Store.denote_app hs f4, Store.denote_app hs f5, Store.denote_app hs f6]
  exact Relation.TransGen.single (Step4.root _ _ _ _ _)

theorem Rel.eq_of_beq {a b : Rel} (h : Rel.beq a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [Rel.beq]

theorem holds_trans {s : Store} {σ : ℕ → Term} {r₁ r₂ : Rel} {a b c' : ℕ} {u₁ u₂ u : Rule}
    (h₁ : Holds s σ ⟨r₁, a, b, u₁⟩) (h₂ : Holds s σ ⟨r₂, b, c', u₂⟩) :
    Holds s σ ⟨r₁.comp r₂, a, c', u⟩ := by
  cases r₁ <;> cases r₂ <;> simp only [Holds, Rel.comp] at h₁ h₂ ⊢
  · exact h₁.trans h₂
  · exact Relation.TransGen.trans_right h₁ h₂
  · exact Reach4.rt_left h₁ h₂
  · exact Relation.TransGen.trans_left h₁ h₂
  · exact h₁.trans h₂
  · exact Reach4.trans (Reach4.of_tg h₁) h₂
  · exact Reach4.rt_right h₁ h₂
  · exact Reach4.trans h₁ (Reach4.of_tg h₂)
  · exact Reach4.trans h₁ h₂

theorem holds_rt {s : Store} {σ : ℕ → Term} {cl : Claim} (h : Holds s σ cl)
    (hn : (!(Rel.beq cl.rel .ctx)) = true) :
    Relation.ReflTransGen Step4 (s.denote σ cl.src) (s.denote σ cl.dst) := by
  obtain ⟨r, a, b, u⟩ := cl
  cases r <;> simp [Rel.beq] at hn <;> simp only [Holds] at h
  · exact h
  · exact h.to_reflTransGen

/-- **Soundness.** If the certificate checks, every stored claim holds under every valuation.
Proof: strong induction on the claim index; each rule is one of the lemmas of `Basics`
(root step, `ReflTransGen` congruence, composition, `Reach4` from a step and a path). -/
theorem sound {c : Cert} (hs : c.store.wf = true) (h : c.ok = true) {k : ℕ} {cl : Claim} (hk : c.claims.get k = some cl)
    (σ : ℕ → Term) : Holds c.store σ cl := by
  induction k using Nat.strong_induction_on generalizing cl with
  | _ k ih =>
  have ih' : ∀ m, m < k → Holds c.store σ (c.claim m) := by
    intro m hm
    unfold claim
    cases hg : c.claims.get m with
    | none => exact Relation.ReflTransGen.refl
    | some cl' => exact ih m hm hg
  have hc : c.checkClaim k cl = true := Tr.all_get h hk
  obtain ⟨rel, src, dst, rule⟩ := cl
  cases rule with
  | refl =>
    simp only [checkClaim, Bool.and_eq_true] at hc
    obtain ⟨hr, hsd⟩ := hc
    have := Rel.eq_of_beq hr
    have hsd := Nat.eq_of_beq_eq_true hsd
    subst this hsd
    exact Relation.ReflTransGen.refl
  | root =>
    simp only [checkClaim, Bool.and_eq_true] at hc
    obtain ⟨hr, hroot⟩ := hc
    have := Rel.eq_of_beq hr
    subst this
    exact isRootStep_sound hs σ hroot
  | cong c₁ c₂ =>
    simp only [checkClaim, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hr, hb1⟩, hb2⟩, hm⟩ := hc
    have := Rel.eq_of_beq hr
    subst this
    have hb1 := Nat.blt_eq.mp hb1
    have hb2 := Nat.blt_eq.mp hb2
    split at hm <;> try (simp at hm; done)
    rename_i f a f' a' e1 e2
    simp only [Bool.and_eq_true] at hm
    obtain ⟨⟨⟨⟨⟨n1, n2⟩, s1⟩, d1⟩, s2⟩, d2⟩ := hm
    have s1 := Nat.eq_of_beq_eq_true s1
    have d1 := Nat.eq_of_beq_eq_true d1
    have s2 := Nat.eq_of_beq_eq_true s2
    have d2 := Nat.eq_of_beq_eq_true d2
    have H1 := holds_rt (ih' c₁ hb1) n1
    have H2 := holds_rt (ih' c₂ hb2) n2
    rw [s1, d1] at H1
    rw [s2, d2] at H2
    show Relation.ReflTransGen Step4 (c.store.denote σ src) (c.store.denote σ dst)
    rw [Store.denote_app hs e1, Store.denote_app hs e2]
    exact rt_app H1 H2
  | trans c₁ c₂ =>
    simp only [checkClaim, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨hb1, hb2⟩, hr⟩, e1⟩, e2⟩, e3⟩ := hc
    have hb1 := Nat.blt_eq.mp hb1
    have hb2 := Nat.blt_eq.mp hb2
    have H1 := ih' c₁ hb1
    have H2 := ih' c₂ hb2
    generalize c.claim c₁ = K1 at H1 hr e1 e2
    generalize c.claim c₂ = K2 at H2 hr e2 e3
    obtain ⟨r1, a1, b1, u1⟩ := K1
    obtain ⟨r2, a2, b2, u2⟩ := K2
    simp only at hr e1 e2 e3
    have hr := Rel.eq_of_beq hr
    have e1 := Nat.eq_of_beq_eq_true e1
    have e2 := Nat.eq_of_beq_eq_true e2
    have e3 := Nat.eq_of_beq_eq_true e3
    subst hr e1 e2 e3
    exact holds_trans H1 H2
  | sub c₁ p =>
    simp only [checkClaim, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨hr, hb1⟩, hn⟩, e1⟩, hf⟩ := hc
    have hr := Rel.eq_of_beq hr
    subst hr
    have hb1 := Nat.blt_eq.mp hb1
    have H1 := ih' c₁ hb1
    generalize c.claim c₁ = K1 at H1 hn e1 hf
    obtain ⟨r1, a1, b1, u1⟩ := K1
    simp only at hn e1 hf
    have e1 := Nat.eq_of_beq_eq_true e1
    subst e1
    split at hf <;> try (simp at hf; done)
    rename_i j hj
    have e := Nat.eq_of_beq_eq_true hf
    subst e
    have hsub := Store.follow_sub (σ := σ) hs hj
    cases r1 <;> simp [Rel.beq] at hn <;> simp only [Holds] at H1 ⊢
    · exact Reach4.of_tg_sub H1 hsub
    · obtain ⟨t', ht', hs'⟩ := H1
      exact ⟨t', ht', hsub.trans hs'⟩

/-- What a top-level statement uses. -/
theorem sound_asserts {c : Cert} (hs : c.store.wf = true) (h : c.ok = true) {k : ℕ} {rel : Rel} {src dst : ℕ}
    (ha : c.asserts k rel src dst = true) (σ : ℕ → Term) :
    Holds c.store σ ⟨rel, src, dst, .refl⟩ := by
  unfold asserts at ha
  split at ha
  · rename_i cl hk
    have := sound hs h hk σ
    simp only [Bool.and_eq_true] at ha
    obtain ⟨⟨h1, h2⟩, h3⟩ := ha
    have e2 := Nat.beq_eq_true_eq _ _ ▸ h2
    have e3 := Nat.beq_eq_true_eq _ _ ▸ h3
    have e1 : cl.rel = rel := by cases hr : cl.rel <;> cases rel <;> simp_all [Rel.beq]
    subst e2 e3
    cases cl
    simp only at e1
    subst e1
    exact this
  · exact absurd ha (by simp)

end Cert

end SoleCombinator.S4
