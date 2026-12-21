import ConjectureProofs.IteratedHarmonic.PadicLaw
import ConjectureProofs.IteratedHarmonic.Cert13
import ConjectureProofs.IteratedHarmonic.Cover13
import ConjectureProofs.IteratedHarmonic.ThreeAdic

/-!
# Iterated harmonic numbers, `j = 2`: not an integer for `2 ≤ n < 12 · 13^12`

`h₂(n) = ∑_{k ≤ n} 1/(k H_k)` is not an integer for any `n` with `2 ≤ n < 12 · 13^12`
(`= 279 577 021 469 772`).

*Proof.* For `12 ≤ n`, the `13`-adic law (`padic_law`, with the certificate and residues of
`Cert13.lean`) says `h₂(n) ≡ st 13 141 167 143 n / 13²` modulo `13`-adic integers, and
`Cover13.lean` shows `13²` does not divide that numerator below `12 · 13^12`. So `h₂(n)` has a `13`
in its denominator. For `2 ≤ n ≤ 11` the `3`-adic law of `ThreeAdic.lean` applies: `c3spec n` is
`1` or `2` there, so `3 ∤ c3spec n` and `h₂(n)` has a `3` in its denominator.

The bound is where the `13`-adic law first goes silent for `n ≥ 12`: at `n = 12 · 13^12` the
numerator is `3718 = 22 · 13²`. That is a computation and is not stated in Lean. This is a bounded
range, not the conjecture.
-/

namespace IteratedHarmonic

/-- `h₂(n)` is not an integer for `2 ≤ n < 12 · 13^12`. -/
theorem h2_not_int_below (n : ℕ) (h2 : 2 ≤ n) (hn : n < 12 * 13 ^ 12) : ¬ ∃ z : ℤ, h 2 n = z := by
  by_cases h12 : 12 ≤ n
  · have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    exact h2_not_int_of_st 13 harmonicCert_thirteen 141 167 143 res13_A res13_alpha res13_B n
      (st13_not_dvd n h12 hn)
  · have hlt : n < 12 := by omega
    refine h2_not_int_of_c3 n h2 ?_
    interval_cases n <;> decide

end IteratedHarmonic
