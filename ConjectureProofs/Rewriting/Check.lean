import ConjectureProofs.Rewriting.Termination

/-!
# One-rule string rewriting: acceptance check

This file proves nothing new. It restates the definitions and results independently of the file
that proves them, so that a change to a statement or a definition breaks the build here, and it
fails the build if a theorem picks up an axiom beyond those listed.
-/

open ConjectureProofs.Rewriting.OneRule Letter

/-- The rule is `ababbbabbab → abbabbbababbba`, applied at any position. -/
example (u v : List Letter) :
    Step (u ++ [a, b, a, b, b, b, a, b, b, a, b] ++ v)
      (u ++ [a, b, b, a, b, b, b, a, b, a, b, b, b, a] ++ v) :=
  Step.mk u v

/-- The rule on block lengths. -/
example (u v : List ℕ) (k : ℕ) :
    TStep (u ++ [1, 3, 2, k + 1] ++ v) (u ++ [2, 3, 1, 3, k] ++ v) :=
  TStep.mk u v k

/-- Termination means that there is no infinite chain. -/
example {α : Type} (r : α → α → Prop) : Terminating r = WellFounded (fun y x => r x y) := rfl

/-- The word system simulates into the list system. -/
example (s s' : List Letter) (h : Step s s') :
    (blocks s).1 = (blocks s').1 ∧ TStep (blocks s).2 (blocks s').2 :=
  step_blocks h

/-- Termination of the list system gives termination of the word system. -/
example : Terminating TStep → Terminating Step := terminating_step_of_tstep

/-- info: 'ConjectureProofs.Rewriting.OneRule.step_blocks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms step_blocks

/-- info: 'ConjectureProofs.Rewriting.OneRule.terminating_step_of_tstep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms terminating_step_of_tstep

/-- info: 'ConjectureProofs.Rewriting.OneRule.terminating_tstep_of_foldr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminating_tstep_of_foldr

/-- info: 'ConjectureProofs.Rewriting.OneRule.terminating_tstep_of_foldr_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminating_tstep_of_foldr_inv

/-- info: 'ConjectureProofs.Rewriting.OneRule.terminating_tstep_of_foldl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminating_tstep_of_foldl

/-- info: 'ConjectureProofs.Rewriting.OneRule.terminating_tstep_of_foldl_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminating_tstep_of_foldl_inv

/-! ## The termination theorem -/

/-- Termination of `ababbbabbab → abbabbbababbba`, with the definitions written out: the rule
is applied at any position, and there is no infinite chain of steps. -/
example :
    WellFounded (fun y x : List Letter =>
      ∃ u v, x = u ++ [a, b, a, b, b, b, a, b, b, a, b] ++ v ∧
        y = u ++ [a, b, b, a, b, b, b, a, b, a, b, b, b, a] ++ v) := by
  refine Subrelation.wf ?_ terminating_step
  rintro y x ⟨u, v, rfl, rfl⟩
  exact Step.mk u v

/-- The same, as the absence of an infinite reduction sequence. -/
example (s : ℕ → List Letter) : ¬ ∀ n, Step (s n) (s (n + 1)) :=
  no_infinite_reduction s

/-- info: 'ConjectureProofs.Rewriting.OneRule.terminating_tstep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminating_tstep

/-- info: 'ConjectureProofs.Rewriting.OneRule.terminating_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminating_step

/-- info: 'ConjectureProofs.Rewriting.OneRule.no_infinite_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_infinite_reduction
