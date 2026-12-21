import ConjectureProofs.Combinators.S4.Store

/-!
# S4 certificates: instance equalities

An *instance-equality certificate* shows that node `t` is the instance of pattern node `p` under a
substitution `θ` (a list of pairs `(variable, node)`):

  for every valuation `σ` and every `ρ` with `ρ k = ⟦θ k⟧σ` for each `(k, θ k) ∈ θ`,
  `⟦t⟧σ = ⟦p⟧ρ`.

A variable of `p` outside the domain of `θ` makes the check fail, so a successful check also
proves that the variables of `p` lie in the domain of `θ`. With `p = t` and `θ` the identity on a
set `V`, it proves that `⟦p⟧` depends only on the variables in `V` (closedness, `vars(NP) ⊆ V27`).

Claims are pairs of node ids, justified from claims with smaller indices, as in `Claims.lean`.
-/

namespace SoleCombinator.S4
open Term

inductive IRule : Type
  /-- `p = var k` and `θ k = t`. -/
  | var
  /-- `p = X` and `t = X`. -/
  | x
  /-- `p = f a`, `t = f' a'`, claim `c₁ : (f, f')`, claim `c₂ : (a, a')`. -/
  | app (c₁ c₂ : ℕ)
  deriving Repr

structure IClaim : Type where
  p : ℕ
  t : ℕ
  rule : IRule
  deriving Repr

/-- An instance-equality certificate. -/
structure ICert : Type where
  θ : List (ℕ × ℕ)
  claims : Tr IClaim

namespace ICert

def lookup : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | (k, v) :: θ, j => if Nat.beq k j then some v else lookup θ j

def claim (c : ICert) (k : ℕ) : IClaim := (c.claims.get k).getD ⟨0, 0, .x⟩

def checkClaim (s : Store) (c : ICert) (k : ℕ) (cl : IClaim) : Bool :=
  match cl.rule with
  | .var => match s.node cl.p with
    | .var j => match lookup c.θ j with
      | some v => Nat.beq v cl.t
      | none => false
    | _ => false
  | .x => match s.node cl.p, s.node cl.t with
    | .x, .x => true
    | _, _ => false
  | .app c₁ c₂ =>
    Nat.blt c₁ k && Nat.blt c₂ k &&
    (match s.node cl.p, s.node cl.t with
     | .app f a, .app f' a' =>
       match c.claims.get c₁, c.claims.get c₂ with
       | some k₁, some k₂ =>
         Nat.beq k₁.p f && Nat.beq k₁.t f' && Nat.beq k₂.p a && Nat.beq k₂.t a'
       | _, _ => false
     | _, _ => false)

def ok (s : Store) (c : ICert) : Bool := c.claims.all (c.checkClaim s)

/-- Claim `k` relates pattern `p` and instance `t`. -/
def asserts (c : ICert) (k p t : ℕ) : Bool :=
  match c.claims.get k with
  | some cl => Nat.beq cl.p p && Nat.beq cl.t t
  | none => false

theorem lookup_mem {θ : List (ℕ × ℕ)} {j v : ℕ} (h : lookup θ j = some v) : (j, v) ∈ θ := by
  induction θ with
  | nil => simp [lookup] at h
  | cons e θ ih =>
    obtain ⟨k, w⟩ := e
    simp only [lookup] at h
    split at h
    · rename_i hk
      simp only [Nat.beq_eq] at hk
      cases h; subst hk; simp
    · exact List.mem_cons_of_mem _ (ih h)

/-- `ρ` agrees with `θ` read under `σ`. -/
def Agrees (s : Store) (θ : List (ℕ × ℕ)) (σ ρ : ℕ → Term) : Prop :=
  ∀ k v, (k, v) ∈ θ → ρ k = s.denote σ v

/-- **Soundness.** Strong induction on the claim index; the `var` case uses `lookup_mem`. -/
theorem sound {s : Store} {c : ICert} (hs : s.wf = true) (h : c.ok s = true) {k p t : ℕ}
    (ha : c.asserts k p t = true) {σ ρ : ℕ → Term} (hρ : Agrees s c.θ σ ρ) :
    s.denote σ t = s.denote ρ p := by
  induction k using Nat.strong_induction_on generalizing p t with
  | _ k ih =>
  unfold asserts at ha
  cases hg : c.claims.get k with
  | none => rw [hg] at ha; simp at ha
  | some cl =>
    rw [hg] at ha
    simp only [Bool.and_eq_true, Nat.beq_eq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    have hc := Tr.all_get h hg
    unfold checkClaim at hc
    rcases hr : cl.rule with _ | _ | ⟨c₁, c₂⟩
    · rw [hr] at hc
      simp only at hc
      cases hn : s.node cl.p with
      | x => rw [hn] at hc; simp at hc
      | app _ _ => rw [hn] at hc; simp at hc
      | var j =>
        rw [hn] at hc
        simp only at hc
        cases hl : lookup c.θ j with
        | none => rw [hl] at hc; simp at hc
        | some v =>
          rw [hl] at hc
          simp only [Nat.beq_eq] at hc
          have hm := hρ j v (lookup_mem hl)
          rw [Store.denote_var hn, hm, hc]
    · rw [hr] at hc
      simp only at hc
      cases hn : s.node cl.p <;> cases hm : s.node cl.t <;> rw [hn, hm] at hc <;> simp at hc
      rw [Store.denote_x hn, Store.denote_x hm]
    · rw [hr] at hc
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      obtain ⟨⟨h1, h2⟩, hc⟩ := hc
      cases hn : s.node cl.p <;> cases hm : s.node cl.t <;> rw [hn, hm] at hc <;> simp at hc
      rename_i f a f' a'
      cases g1 : c.claims.get c₁ <;> cases g2 : c.claims.get c₂ <;> rw [g1, g2] at hc <;>
        simp at hc
      rename_i k₁ k₂
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := hc
      have a1 : c.asserts c₁ f f' = true := by
        simp [asserts, g1, e1, e2]
      have a2 : c.asserts c₂ a a' = true := by
        simp [asserts, g2, e3, e4]
      rw [Store.denote_app hs hm, Store.denote_app hs hn, ih c₁ h1 a1, ih c₂ h2 a2]

end ICert

open ICert in
/-- Regression: a certificate that cites a missing claim is rejected. -/
private def S0 : Store := Tr.node (Tr.leaf (Node.var 5)) (Tr.leaf (Node.app 0 0))
private def C0 : ICert := ⟨[], Tr.node Tr.nil (Tr.leaf ⟨1, 1, IRule.app 0 0⟩)⟩
example : S0.wf = true := by decide +kernel
example : C0.ok S0 = false := by decide +kernel

end SoleCombinator.S4
