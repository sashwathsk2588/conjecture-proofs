import Mathlib

/-!
# Klop's lemma (Nederpelt–Klop): WCR + increasing + WN ⇒ SN

Let `R` be locally confluent and *increasing*: some `μ : α → ℕ` strictly increases along every
step. Then every element with a normal form is strongly normalising.

Proof. Fix the normal form `n`. By strong induction on `μ n - μ a` we show, for every `a →* n`:
every reduct of `a` reduces to `n`, and `a` is accessible. If `a = n` both are immediate (`n` has
no reducts). Otherwise `a → a₁ →* n`. For a step `a → b`, local confluence gives `a₁ →* d` and
`b →* d`; the induction hypothesis at `a₁` gives `d →* n`, so `b →* n`, and since
`μ a < μ b ≤ μ n` the induction hypothesis applies to `b`.

Generic in the carrier type; no axioms beyond the standard three.
-/

namespace SoleCombinator.Min
open Relation

variable {α : Type*} {R : α → α → Prop}

/-- Local confluence (weak Church–Rosser). -/
def WCR (R : α → α → Prop) : Prop :=
  ∀ a b c, R a b → R a c → ∃ d, ReflTransGen R b d ∧ ReflTransGen R c d

theorem mono_of_rtg (μ : α → ℕ) (hinc : ∀ a b, R a b → μ a < μ b) {a b : α}
    (h : ReflTransGen R a b) : μ a ≤ μ b := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans (hinc _ _ hbc).le

private theorem klop_aux (μ : α → ℕ) (hinc : ∀ a b, R a b → μ a < μ b) (hwcr : WCR R)
    {n : α} (hn : ∀ u, ¬ R n u) :
    ∀ d a, μ n - μ a = d → ReflTransGen R a n →
      (∀ c, ReflTransGen R a c → ReflTransGen R c n) ∧ Acc (fun x y => R y x) a := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a hd han
    rcases han.cases_head with rfl | ⟨a₁, ha₁, ha₁n⟩
    · refine ⟨fun c hc => ?_, Acc.intro _ fun y hy => (hn y hy).elim⟩
      rcases hc.cases_head with rfl | ⟨c', hc', _⟩
      · exact ReflTransGen.refl
      · exact (hn c' hc').elim
    · have hle₁ := mono_of_rtg μ hinc ha₁n
      have hlt₁ := hinc _ _ ha₁
      have P₁ := ih (μ n - μ a₁) (by omega) a₁ rfl ha₁n
      have hb : ∀ b, R a b →
          (∀ c, ReflTransGen R b c → ReflTransGen R c n) ∧ Acc (fun x y => R y x) b := by
        intro b hab
        obtain ⟨e, h₁e, hbe⟩ := hwcr a a₁ b ha₁ hab
        have hbn : ReflTransGen R b n := hbe.trans (P₁.1 e h₁e)
        have hleb := mono_of_rtg μ hinc hbn
        have hltb := hinc _ _ hab
        exact ih (μ n - μ b) (by omega) b rfl hbn
      refine ⟨fun c hc => ?_, Acc.intro _ fun y hy => (hb y hy).2⟩
      rcases hc.cases_head with rfl | ⟨b, hab, hbc⟩
      · exact han
      · exact (hb b hab).1 c hbc

/-- **Klop's lemma.** Locally confluent + increasing: weakly normalising implies strongly
normalising. -/
theorem klop (μ : α → ℕ) (hinc : ∀ a b, R a b → μ a < μ b) (hwcr : WCR R) {a n : α}
    (han : ReflTransGen R a n) (hn : ∀ u, ¬ R n u) : Acc (fun x y => R y x) a :=
  (klop_aux μ hinc hwcr hn _ a rfl han).2

end SoleCombinator.Min
