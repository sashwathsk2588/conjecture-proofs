import ConjectureProofs.Combinators.Defs

/-!
# The sole combinatory calculus `S₃` is not terminating

**Result.** The term `b ⬝ b`, with `b = X (X X X) X (X X X X) (X X X X)`, is not strongly
normalising for `S₃ x y z w v → x y (z v) (w v)`. Hence `S₃` has an infinite reduction sequence
and is not terminating. Termination of this calculus was left open by K. Nakano and M. Iwami,
*Disproving Termination of Non-Erasing Sole Combinatory Calculus with Tree Automata*
(CIAA 2024; arXiv:2406.14305).

**Proof idea.** Write `Qⁿ t` for `Q (Q (… t))` and `tₙ = b ⬝ Qⁿ b`, so `t₀ = b ⬝ b`.
* `Q y z` reduces in one root step to `X X (X z) (y z)`.
* For every `x`, `b x` reduces in three steps to `X X (X (Q x)) (X X (X (Q x)) (x (Q x)))`:
  the first step is the root step, the second a `Q`-step, the third a `Q`-step inside.
* `(Qⁿ b) z` reduces in `n` steps to a term containing `b z`.
* So `tₙ` reduces in at least one step to a term containing `tₙ₊₁`.
A reduction inside a subterm lifts to the whole term, so every term containing some `tₙ` has a
proper reduct containing some `tₘ`. By well-founded induction no such term is accessible, so
`b ⬝ b` is not accessible, and an infinite sequence is built by choice from this.
-/

namespace SoleCombinator
open Term

/-- `s` is a subterm of `t` (`t` included). -/
inductive Sub : Term → Term → Prop
  | refl (t : Term) : Sub t t
  | appL {s f : Term} (a : Term) : Sub s f → Sub s (f ⬝ a)
  | appR {s a : Term} (f : Term) : Sub s a → Sub s (f ⬝ a)

theorem Sub.trans {r s t : Term} (h₁ : Sub r s) (h₂ : Sub s t) : Sub r t := by
  induction h₂ with
  | refl => exact h₁
  | appL a _ ih => exact Sub.appL a ih
  | appR f _ ih => exact Sub.appR f ih

/-- `Qⁿ t = Q (Q (… t))`. -/
def Qn : ℕ → Term → Term
  | 0, t => t
  | n + 1, t => Q ⬝ Qn n t

/-- `tₙ = b ⬝ Qⁿ b`. -/
def T (n : ℕ) : Term := b ⬝ Qn n b

theorem q_step (y z : Term) : Step3 (Q ⬝ y ⬝ z) (X ⬝ X ⬝ (X ⬝ z) ⬝ (y ⬝ z)) :=
  Step3.root X X X y z

theorem b_steps (x : Term) :
    Relation.TransGen Step3 (b ⬝ x)
      (X ⬝ X ⬝ (X ⬝ (Q ⬝ x)) ⬝ (X ⬝ X ⬝ (X ⬝ (Q ⬝ x)) ⬝ (x ⬝ (Q ⬝ x)))) := by
  have s1 : Step3 (b ⬝ x) (Q ⬝ (Q ⬝ x) ⬝ (Q ⬝ x)) :=
    Step3.root (X ⬝ X ⬝ X) X Q Q x
  have s2 : Step3 (Q ⬝ (Q ⬝ x) ⬝ (Q ⬝ x)) (X ⬝ X ⬝ (X ⬝ (Q ⬝ x)) ⬝ ((Q ⬝ x) ⬝ (Q ⬝ x))) :=
    q_step (Q ⬝ x) (Q ⬝ x)
  have s3 : Step3 (X ⬝ X ⬝ (X ⬝ (Q ⬝ x)) ⬝ ((Q ⬝ x) ⬝ (Q ⬝ x)))
      (X ⬝ X ⬝ (X ⬝ (Q ⬝ x)) ⬝ (X ⬝ X ⬝ (X ⬝ (Q ⬝ x)) ⬝ (x ⬝ (Q ⬝ x)))) :=
    Step3.appR _ (q_step x (Q ⬝ x))
  exact Relation.TransGen.head s1 (Relation.TransGen.head s2 (Relation.TransGen.single s3))

theorem hand_back (n : ℕ) (z : Term) :
    ∃ r, Relation.ReflTransGen Step3 (Qn n b ⬝ z) r ∧ Sub (b ⬝ z) r := by
  induction n with
  | zero => exact ⟨b ⬝ z, Relation.ReflTransGen.refl, Sub.refl _⟩
  | succ n ih =>
    obtain ⟨r, hr, hs⟩ := ih
    refine ⟨X ⬝ X ⬝ (X ⬝ z) ⬝ r, ?_, Sub.appR _ hs⟩
    have h1 : Step3 (Qn (n + 1) b ⬝ z) (X ⬝ X ⬝ (X ⬝ z) ⬝ (Qn n b ⬝ z)) :=
      q_step (Qn n b) z
    have h2 : Relation.ReflTransGen Step3 (X ⬝ X ⬝ (X ⬝ z) ⬝ (Qn n b ⬝ z))
        (X ⬝ X ⬝ (X ⬝ z) ⬝ r) :=
      Relation.ReflTransGen.lift (fun a => X ⬝ X ⬝ (X ⬝ z) ⬝ a)
        (fun _ _ h => Step3.appR _ h) _ _ hr
    exact Relation.ReflTransGen.head h1 h2

theorem chain (n : ℕ) :
    ∃ r, Relation.TransGen Step3 (T n) r ∧ Sub (T (n + 1)) r := by
  obtain ⟨r', hr', hs'⟩ := hand_back n (Qn (n + 1) b)
  have h1 := b_steps (Qn n b)
  set c := Q ⬝ Qn n b with hc
  have hc' : c = Qn (n + 1) b := rfl
  have h2 : Relation.ReflTransGen Step3
      (X ⬝ X ⬝ (X ⬝ c) ⬝ (X ⬝ X ⬝ (X ⬝ c) ⬝ (Qn n b ⬝ c)))
      (X ⬝ X ⬝ (X ⬝ c) ⬝ (X ⬝ X ⬝ (X ⬝ c) ⬝ r')) := by
    rw [hc']
    exact Relation.ReflTransGen.lift (fun a => X ⬝ X ⬝ (X ⬝ Qn (n + 1) b) ⬝
      (X ⬝ X ⬝ (X ⬝ Qn (n + 1) b) ⬝ a))
      (fun _ _ h => Step3.appR _ (Step3.appR _ h)) _ _ hr'
  refine ⟨_, Relation.TransGen.trans_left h1 h2, ?_⟩
  exact Sub.appR _ (Sub.appR _ hs')

/-- Reductions inside a subterm lift. -/
theorem lift_sub {s t s' : Term} (h : Sub s t) (hs : Relation.TransGen Step3 s s') :
    ∃ t', Relation.TransGen Step3 t t' ∧ Sub s' t' := by
  induction h with
  | refl => exact ⟨s', hs, Sub.refl _⟩
  | appL a _ ih =>
    obtain ⟨t', ht', hsub⟩ := ih
    exact ⟨t' ⬝ a, Relation.TransGen.lift (fun u => u ⬝ a) (fun _ _ h => Step3.appL a h) _ _ ht',
      Sub.appL a hsub⟩
  | appR f _ ih =>
    obtain ⟨t', ht', hsub⟩ := ih
    exact ⟨f ⬝ t', Relation.TransGen.lift (fun u => f ⬝ u) (fun _ _ h => Step3.appR f h) _ _ ht',
      Sub.appR f hsub⟩

/-- Every term containing some `tₙ` reduces in one or more steps to a term containing some `tₘ`. -/
theorem succ_prop {t : Term} (h : ∃ n, Sub (T n) t) :
    ∃ t', Relation.TransGen Step3 t t' ∧ ∃ m, Sub (T m) t' := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨r, hr, hs⟩ := chain n
  obtain ⟨t', ht', hsub⟩ := lift_sub hn hr
  exact ⟨t', ht', n + 1, hs.trans hsub⟩

theorem no_acc_aux {t : Term} (hacc : Acc (fun t' t => Step3 t t') t) :
    ∀ t', Relation.ReflTransGen Step3 t t' → (∃ n, Sub (T n) t') → False := by
  induction hacc with
  | intro t _ ih =>
    intro t' hrt hg
    obtain ⟨t'', htg, hg''⟩ := succ_prop hg
    obtain ⟨u, hu, hut⟩ := Relation.TransGen.head'_iff.mp (Relation.TransGen.trans_right hrt htg)
    exact ih u hu t'' hut hg''

/-- The term `b b` is not strongly normalising: it is not accessible for the converse of `Step3`. -/
theorem S3_bb_not_acc : ¬ Acc (fun t' t => Step3 t t') (b ⬝ b) := fun h =>
  no_acc_aux h (b ⬝ b) Relation.ReflTransGen.refl ⟨0, Sub.refl _⟩

/-- There is an infinite `S₃` reduction sequence starting at `b b`. -/
theorem S3_infinite_reduction : ∃ f : ℕ → Term, f 0 = b ⬝ b ∧ ∀ n, Step3 (f n) (f (n + 1)) := by
  have key : ∀ t : {t : Term // ¬ Acc (fun t' t => Step3 t t') t},
      ∃ t' : {t : Term // ¬ Acc (fun t' t => Step3 t t') t}, Step3 t.1 t'.1 := by
    rintro ⟨t, ht⟩
    by_contra hcon
    push Not at hcon
    apply ht
    refine Acc.intro t fun u hu => ?_
    by_contra hu'
    exact hcon ⟨u, hu'⟩ hu
  choose g hg using key
  refine ⟨fun n => (g^[n] ⟨b ⬝ b, S3_bb_not_acc⟩).1, rfl, fun n => ?_⟩
  show Step3 (g^[n] ⟨b ⬝ b, S3_bb_not_acc⟩).1 (g^[n + 1] ⟨b ⬝ b, S3_bb_not_acc⟩).1
  rw [Function.iterate_succ_apply']
  exact hg _

/-- `S₃` is not terminating. -/
theorem S3_not_terminating : ¬ Terminating Step3 := by
  intro h
  exact h (by obtain ⟨f, -, hf⟩ := S3_infinite_reduction; exact ⟨f, hf⟩)

end SoleCombinator
