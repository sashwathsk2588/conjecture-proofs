import ConjectureProofs.Combinators.Min.Klop
import ConjectureProofs.Combinators.Min.Basic

/-!
# One left-linear rule of arity five: local confluence

`RStep ρ` is the rewrite relation of the single rule `X x y z w v → ρ x y z w v`, closed under
contexts. `Step3` and `Step4` are `RStep ρ3` and `RStep ρ4`.

The rule has no critical pair: a proper non-variable subterm of `X x y z w v` has fewer than five
arguments on its spine, so it is never a redex. Two steps from one term are therefore either
disjoint (they commute in one step each) or one is the root step and the other is inside an
argument. In the second case the join needs `ρ` to be *monotone*: reducing the arguments reduces
`ρ x y z w v`. That holds for any `ρ` built by application from its arguments, and in particular
for `ρ3`, `ρ4` (variables that occur twice are reduced twice).
-/

namespace SoleCombinator.Min
open Term Relation

/-- The rewrite relation of `X x y z w v → ρ x y z w v`, at any position. -/
inductive RStep (ρ : Term → Term → Term → Term → Term → Term) : Term → Term → Prop
  | root (x y z w v : Term) : RStep ρ (X ⬝ x ⬝ y ⬝ z ⬝ w ⬝ v) (ρ x y z w v)
  | appL {f f' : Term} (a : Term) : RStep ρ f f' → RStep ρ (f ⬝ a) (f' ⬝ a)
  | appR (f : Term) {a a' : Term} : RStep ρ a a' → RStep ρ (f ⬝ a) (f ⬝ a')

/-- Right-hand side of `S₃`. -/
def ρ3 (x y z w v : Term) : Term := x ⬝ y ⬝ (z ⬝ v) ⬝ (w ⬝ v)
/-- Right-hand side of `S₄`. -/
def ρ4 (x y z w v : Term) : Term := z ⬝ (x ⬝ w ⬝ v) ⬝ (y ⬝ w ⬝ v)

theorem step3_iff {t u : Term} : Step3 t u ↔ RStep ρ3 t u := by
  constructor
  · intro h; induction h with
    | root x y z w v => exact RStep.root x y z w v
    | appL a _ ih => exact RStep.appL a ih
    | appR f _ ih => exact RStep.appR f ih
  · intro h; induction h with
    | root x y z w v => exact Step3.root x y z w v
    | appL a _ ih => exact Step3.appL a ih
    | appR f _ ih => exact Step3.appR f ih

theorem step4_iff {t u : Term} : Step4 t u ↔ RStep ρ4 t u := by
  constructor
  · intro h; induction h with
    | root x y z w v => exact RStep.root x y z w v
    | appL a _ ih => exact RStep.appL a ih
    | appR f _ ih => exact RStep.appR f ih
  · intro h; induction h with
    | root x y z w v => exact Step4.root x y z w v
    | appL a _ ih => exact Step4.appL a ih
    | appR f _ ih => exact Step4.appR f ih

theorem step3_eq : Step3 = RStep ρ3 := by
  funext t u; exact propext step3_iff

theorem step4_eq : Step4 = RStep ρ4 := by
  funext t u; exact propext step4_iff

section
variable {ρ : Term → Term → Term → Term → Term → Term}

theorem rt_app {f f' a a' : Term} (hf : ReflTransGen (RStep ρ) f f')
    (ha : ReflTransGen (RStep ρ) a a') : ReflTransGen (RStep ρ) (f ⬝ a) (f' ⬝ a') :=
  (ReflTransGen.lift (fun u => u ⬝ a) (fun _ _ h => RStep.appL a h) _ _ hf).trans
    (ReflTransGen.lift (fun u => f' ⬝ u) (fun _ _ h => RStep.appR f' h) _ _ ha)

/-- Reducing the arguments reduces the right-hand side. -/
def Mono (ρ : Term → Term → Term → Term → Term → Term) : Prop :=
  ∀ {x y z w v x' y' z' w' v' : Term},
    ReflTransGen (RStep ρ) x x' → ReflTransGen (RStep ρ) y y' → ReflTransGen (RStep ρ) z z' →
    ReflTransGen (RStep ρ) w w' → ReflTransGen (RStep ρ) v v' →
    ReflTransGen (RStep ρ) (ρ x y z w v) (ρ x' y' z' w' v')

/-- A step from a root redex is joinable with the root step. -/
theorem root_join (hρ : Mono ρ) {x y z w v c : Term}
    (h : RStep ρ (X ⬝ x ⬝ y ⬝ z ⬝ w ⬝ v) c) :
    ∃ d, ReflTransGen (RStep ρ) (ρ x y z w v) d ∧ ReflTransGen (RStep ρ) c d := by
  have r := @ReflTransGen.refl _ (RStep ρ)
  rcases h with _ | ⟨_, h⟩ | ⟨_, h⟩
  · exact ⟨_, r, r⟩
  · rcases h with _ | ⟨_, h⟩ | ⟨_, h⟩
    · rcases h with _ | ⟨_, h⟩ | ⟨_, h⟩
      · rcases h with _ | ⟨_, h⟩ | ⟨_, h⟩
        · rcases h with _ | ⟨_, h⟩ | ⟨_, h⟩
          · cases h
          · exact ⟨_, hρ (.single h) r r r r, .single (RStep.root _ _ _ _ _)⟩
        · exact ⟨_, hρ r (.single h) r r r, .single (RStep.root _ _ _ _ _)⟩
      · exact ⟨_, hρ r r (.single h) r r, .single (RStep.root _ _ _ _ _)⟩
    · exact ⟨_, hρ r r r (.single h) r, .single (RStep.root _ _ _ _ _)⟩
  · exact ⟨_, hρ r r r r (.single h), .single (RStep.root _ _ _ _ _)⟩

/-- **Local confluence** of a monotone one-rule system. -/
theorem wcr (hρ : Mono ρ) : WCR (RStep ρ) := by
  intro a b c h₁ h₂
  induction h₁ generalizing c with
  | root x y z w v => exact root_join hρ h₂
  | @appL f f' a h ih =>
    cases h₂ with
    | root x y z w v =>
      obtain ⟨d, h1, h2⟩ := root_join hρ (RStep.appL a h)
      exact ⟨d, h2, h1⟩
    | appL _ h' =>
      obtain ⟨d, h1, h2⟩ := ih _ h'
      exact ⟨d ⬝ a, rt_app h1 ReflTransGen.refl, rt_app h2 ReflTransGen.refl⟩
    | appR _ h' =>
      exact ⟨_, ReflTransGen.single (RStep.appR _ h'), ReflTransGen.single (RStep.appL _ h)⟩
  | @appR f a a' h ih =>
    cases h₂ with
    | root x y z w v =>
      obtain ⟨d, h1, h2⟩ := root_join hρ (RStep.appR _ h)
      exact ⟨d, h2, h1⟩
    | appL _ h' =>
      exact ⟨_, ReflTransGen.single (RStep.appL _ h'), ReflTransGen.single (RStep.appR _ h)⟩
    | appR _ h' =>
      obtain ⟨d, h1, h2⟩ := ih _ h'
      exact ⟨f ⬝ d, rt_app ReflTransGen.refl h1, rt_app ReflTransGen.refl h2⟩
end

theorem mono3 : Mono ρ3 := fun hx hy hz hw hv =>
  rt_app (rt_app (rt_app hx hy) (rt_app hz hv)) (rt_app hw hv)

theorem mono4 : Mono ρ4 := fun hx hy hz hw hv =>
  rt_app (rt_app hz (rt_app (rt_app hx hw) hv)) (rt_app (rt_app hy hw) hv)

theorem wcr3 : WCR Step3 := step3_eq ▸ wcr mono3
theorem wcr4 : WCR Step4 := step4_eq ▸ wcr mono4

end SoleCombinator.Min
