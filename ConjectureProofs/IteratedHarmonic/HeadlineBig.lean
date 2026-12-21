import ConjectureProofs.IteratedHarmonic.Headline
import ConjectureProofs.IteratedHarmonic.Cert5
import ConjectureProofs.IteratedHarmonic.Cover5and13

/-!
# Iterated harmonic numbers, `j = 2`: not an integer for `2 ≤ n < 4 · 5^2154`

`h₂(n) = ∑_{k ≤ n} 1/(k H_k)` is not an integer for any `n` with `2 ≤ n < 4 · 5^2154`. The bound
has 1507 decimal digits (about `1.5 · 10^1506`).

*Proof.* For `4 ≤ n`, `Cover5and13.lean` shows that below the bound either `5²` does not divide
`st 5 3 13 15 n` or `13²` does not divide `st 13 141 167 143 n`. By the `p`-adic law at `5` or at
`13` (`padic_law` with the certificates and residues of `Cert5.lean`, `Cert13.lean`), `h₂(n)` then
has a `5` or a `13` in its denominator. For `n = 2, 3` the `3`-adic law of `ThreeAdic.lean`
applies (`c3spec n = 1`).

This is a bounded range, not the conjecture. The two laws are both silent at `n = 4 · 5^2154`; that
is a computation and is not stated in Lean.
-/

namespace IteratedHarmonic

/-- `h₂(n)` is not an integer for `2 ≤ n < 4 · 5^2154`. -/
theorem h2_not_int_below_big (n : ℕ) (h2 : 2 ≤ n) (hn : n < 4 * 5 ^ 2154) :
    ¬ ∃ z : ℤ, h 2 n = z := by
  by_cases h4 : 4 ≤ n
  · rcases st_cover_5_13 n h4 hn with h5 | h13
    · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      exact h2_not_int_of_st 5 harmonicCert_five 3 13 15 res5_A res5_alpha res5_B n h5
    · have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
      exact h2_not_int_of_st 13 harmonicCert_thirteen 141 167 143 res13_A res13_alpha res13_B n h13
  · have hlt : n < 4 := by omega
    refine h2_not_int_of_c3 n h2 ?_
    interval_cases n <;> decide

end IteratedHarmonic
