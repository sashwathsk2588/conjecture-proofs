import ConjectureProofs.Combinators.S3

/-!
# S4: basic facts about `Step4`

`Sub` (subterm, reflexive) is reused from `S3.lean`. `Reach4 s t` is the relation written
`s →⁺ C[t]` in `PROOF.md`: `s` reduces in at least one step to a term containing `t`.
-/

namespace SoleCombinator.S4
open Term

/-- `s →⁺ C[t]`. -/
def Reach4 (s t : Term) : Prop := ∃ t', Relation.TransGen Step4 s t' ∧ Sub t t'

/-- `ReflTransGen` congruence on the function part. -/
theorem rt_appL {f f' : Term} (a : Term) (h : Relation.ReflTransGen Step4 f f') :
    Relation.ReflTransGen Step4 (f ⬝ a) (f' ⬝ a) :=
  Relation.ReflTransGen.lift (fun u => u ⬝ a) (fun _ _ h => Step4.appL a h) _ _ h

/-- `ReflTransGen` congruence on the argument. -/
theorem rt_appR (f : Term) {a a' : Term} (h : Relation.ReflTransGen Step4 a a') :
    Relation.ReflTransGen Step4 (f ⬝ a) (f ⬝ a') :=
  Relation.ReflTransGen.lift (fun u => f ⬝ u) (fun _ _ h => Step4.appR f h) _ _ h

theorem rt_app {f f' a a' : Term} (hf : Relation.ReflTransGen Step4 f f')
    (ha : Relation.ReflTransGen Step4 a a') :
    Relation.ReflTransGen Step4 (f ⬝ a) (f' ⬝ a') :=
  (rt_appL a hf).trans (rt_appR f' ha)

/-- Lemma L (lifting): a reduction inside a subterm lifts to the whole term. -/
theorem lift_sub4 {s t : Term} (h : Sub s t) {s' : Term} (hs : Relation.ReflTransGen Step4 s s') :
    ∃ t', Relation.ReflTransGen Step4 t t' ∧ Sub s' t' := by
  induction h with
  | refl => exact ⟨s', hs, Sub.refl _⟩
  | appL a _ ih =>
    obtain ⟨t', ht', hsub⟩ := ih
    exact ⟨t' ⬝ a, rt_appL a ht', Sub.appL a hsub⟩
  | appR f _ ih =>
    obtain ⟨t', ht', hsub⟩ := ih
    exact ⟨f ⬝ t', rt_appR f ht', Sub.appR f hsub⟩

theorem lift_sub4_tg {s t : Term} (h : Sub s t) {s' : Term} (hs : Relation.TransGen Step4 s s') :
    ∃ t', Relation.TransGen Step4 t t' ∧ Sub s' t' := by
  induction h with
  | refl => exact ⟨s', hs, Sub.refl _⟩
  | appL a _ ih =>
    obtain ⟨t', ht', hsub⟩ := ih
    exact ⟨t' ⬝ a, Relation.TransGen.lift (fun u => u ⬝ a) (fun _ _ h => Step4.appL a h) _ _ ht',
      Sub.appL a hsub⟩
  | appR f _ ih =>
    obtain ⟨t', ht', hsub⟩ := ih
    exact ⟨f ⬝ t', Relation.TransGen.lift (fun u => f ⬝ u) (fun _ _ h => Step4.appR f h) _ _ ht',
      Sub.appR f hsub⟩

namespace Reach4

theorem of_tg_sub {s r t : Term} (h : Relation.TransGen Step4 s r) (hs : Sub t r) : Reach4 s t :=
  ⟨r, h, hs⟩

/-- `s →⁺ C[t]` and `t →* t'` give `s →⁺ C[t']`. -/
theorem rt_right {s t t' : Term} (h : Reach4 s t) (h' : Relation.ReflTransGen Step4 t t') :
    Reach4 s t' := by
  obtain ⟨u, hu, hsub⟩ := h
  obtain ⟨u', hu', hsub'⟩ := lift_sub4 hsub h'
  exact ⟨u', Relation.TransGen.trans_left hu hu', hsub'⟩

/-- Composition (Lemma L). -/
theorem trans {s t r : Term} (h₁ : Reach4 s t) (h₂ : Reach4 t r) : Reach4 s r := by
  obtain ⟨u, hu, hsub⟩ := h₁
  obtain ⟨v, hv, hsubv⟩ := h₂
  obtain ⟨u', hu', hsub'⟩ := lift_sub4_tg hsub hv
  exact ⟨u', hu.trans hu', hsubv.trans hsub'⟩

theorem rt_left {s s' t : Term} (h' : Relation.ReflTransGen Step4 s s') (h : Reach4 s' t) :
    Reach4 s t := by
  obtain ⟨u, hu, hsub⟩ := h
  exact ⟨u, Relation.TransGen.trans_right h' hu, hsub⟩

theorem of_tg {s t : Term} (h : Relation.TransGen Step4 s t) : Reach4 s t := ⟨t, h, Sub.refl _⟩

end Reach4

end SoleCombinator.S4
