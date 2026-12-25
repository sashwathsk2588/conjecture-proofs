import ConjectureProofs.Rewriting.OneRule
import ConjectureProofs.Rewriting.Counters
import ConjectureProofs.Rewriting.Arctic
import ConjectureProofs.Rewriting.DPMeasure

/-!
# The one-rule system `ababbbabbab → abbabbbababbba` terminates

This file puts three ingredients together.

* `Counters.lean`: three counters on lists of block lengths, and how each step changes them.
* `Arctic.lean`: two max-plus interpretations, found by a SAT solver, with the inequalities
  that the dependency pair method needs.
* `DPMeasure.lean`: from such counters and interpretations, the measure
  `(M1, M2, M3, multiset of pairs)` decreases at every step of the list system.

`OneRule.lean` carries termination from the list system to words.
-/

namespace ConjectureProofs.Rewriting.OneRule

/-- The system `1 3 2 (k+1) → 2 3 1 3 k` on lists of natural numbers terminates. -/
theorem terminating_tstep : Terminating TStep :=
  terminating_tstep_of_dp Vle f0 f1 m0 m1 (1, 0, 0) (1, 0, 0) M1 M2 M3
    M1_step_lt M1_step_eq M2_step_le M2_step_lt
    M3_step_eq_three M3_step_eq_two M3_step_eq_one M3_step_lt
    f0_mono f1_mono m0_mono m1_mono
    f0_rule_a f0_rule_b f0_rule_c f1_rule_a f1_rule_b f1_rule_c
    pair_a0 pair_a1 pair_b1 pair_b2

/-- The one-rule string rewriting system `ababbbabbab → abbabbbababbba` terminates. -/
theorem terminating_step : Terminating Step :=
  terminating_step_of_tstep terminating_tstep

/-- There is no infinite sequence of words in which each word rewrites to the next. -/
theorem no_infinite_reduction (s : ℕ → List Letter) : ¬ ∀ n, Step (s n) (s (n + 1)) := by
  intro h
  exact (wellFounded_iff_isEmpty_descending_chain.1 terminating_step).elim ⟨s, h⟩

end ConjectureProofs.Rewriting.OneRule
