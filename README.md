# conjecture-proofs

Lean 4 + Mathlib proofs about open conjectures.

**Rules this repo follows**

* A result counts only if Lean checks it with no `sorry`, and its main theorems depend only on the standard axioms
  `propext`, `Classical.choice` and `Quot.sound`. `Check.lean` fails the build if one picks up another.
* Finite computations go through the kernel (`decide`, `decide +kernel`). There is no `native_decide`.
* A bounded range, or a search that finds nothing, is reported as evidence, never as a proof of a conjecture.
* Each result says whether it is, to our knowledge, new.

## Iterated harmonic numbers (arXiv:2303.02832), `j = 2`

Ash, Ash, Ash and Plaza define `h₁(n) = H_n` (the harmonic numbers) and
`h₂(n) = ∑_{k ≤ n} 1/(k·H_k)`, and conjecture that `h₂(n)` is never an integer for `n ≥ 2`.
**The conjecture is still open.** What is proved here is a set of partial results and a bounded range.

| File (`ConjectureProofs/IteratedHarmonic/`) | Result |
|---|---|
| `ThreeAdic.lean` | For every `n`, `h₂(n) − c₃(n)/3` is 3-integral, where `c₃(n)` counts the `i ≥ 0` with `⌊n/3^i⌋ ∈ {2,…,6}` or `⌊n/3^i⌋ ≥ 22`. So the power of 3 in the denominator of `h₂(n)` is known exactly, and `h₂(n) ∉ ℤ` whenever `3 ∤ c₃(n)`, in particular for `9·27^s ≤ n < 27^(s+1)`, every `s ≥ 0`. |
| `Wolstenholme.lean` | For a prime `p ≥ 5` and any `q`, `v_p(∑_{i=1}^{p-1} 1/(pq+i)) ≥ 2`. At `q = 0` this is Wolstenholme's theorem. Classical; not in Mathlib `v4.36.0`. |
| `PadicLawDefs.lean`, `PadicLaw.lean` | For a prime `p ≥ 5` carrying a finite certificate (`HarmonicCert`), and every `n`, `h₂(n) − lawMain p n` is `p`-integral. The terms of negative valuation are exactly `k ∈ {p−1, p²−1}·p^a`; modulo `p`-adic integers the term at `(p−1)p^a` is the same for every `a ≥ 1`, and the term at `(p²−1)p^a` is the same for every `a ≥ 0`. |
| `Cert5.lean`, `Cert13.lean` | The certificates at `5` and `13`, and the residues of the three terms the law depends on: `3, 13, 15` over `25` and `141, 167, 143` over `169`. |
| `Cover13.lean`, `Headline.lean` | `h₂(n) ∉ ℤ` for every `2 ≤ n < 12·13¹² = 279,577,021,469,772`, from the 13-adic law. |
| `Cover5and13.lean`, `HeadlineBig.lean` | `h₂(n) ∉ ℤ` for every `2 ≤ n < 4·5²¹⁵⁴`, from the laws at 5 and 13 together. The bound has 1507 decimal digits (about `1.5·10¹⁵⁰⁶`). |
| `Check.lean` | Restates the results independently of their proofs and guards their axioms. |

`Basic.lean` holds the definitions and a few valuation lemmas.

### How much this shows

`h₂` is strictly increasing and each step after `n = 1` is smaller than 1, so `h₂` can equal an integer `m` only at the first
`n` with `h₂(n) ≥ m`. Those crossings are at `n = 12` and `n = 2197`, then near `3·10⁹` (a rough estimate). The conjecture
is exactly the claim that no crossing is exact; away from a crossing, non-integrality is not the hard part.

The bounded range covers every crossing below `4·5²¹⁵⁴`, wherever exactly it lies. Since `h₂` grows like `log log n`,
that is the crossings for integer values up to roughly 9, by a rough estimate. It is still a bounded range: evidence,
not a proof. Going further needs a third prime with a certificate; no finite set of primes is expected to settle every `n`.

This subsection is commentary. The monotonicity argument, the crossing indices, and the fact that both laws are silent
exactly at `n = 4·5²¹⁵⁴` are computations or estimates, not Lean statements.

### Is it new?

To our knowledge the 3-adic law, the `p`-adic law and the bounded range are new; Wolstenholme's theorem is classical.
Checked on 2026-12-20:

* The abstracts of the paper and of its published version (College Math. J. 57 (2026) 193–205) describe numerical evidence
  and a conjecture only. The journal's full text was not opened.
* GitHub: the only other Lean file naming the problem was a statement with no proof.
* Zenodo: no record for "iterated harmonic numbers". arXiv: the source paper only. Left to Solve: no verified solution.

Several older papers on `p`-adic valuations of harmonic numbers could not be opened, so this is absence of evidence in a
limited search. `computations/iterated-harmonic/LITERATURE.md` lists what was and was not read.

### Computations

`computations/iterated-harmonic/` has the scripts and logs behind the numbers above: the bad terms and residues for
`p ∈ {5, 13, 17, 23, 41}`, two independent implementations that agree, and the predicted ranges.

## Building

Lean `v4.36.0`, Mathlib `v4.36.0`.

```
lake exe cache get
lake build
```

## Acknowledgement

This work began while reading [IKKNIGHT/S1-Proofs](https://github.com/IKKNIGHT/S1-Proofs), which studies the same conjecture
through a different `p`-adic reduction. The definitions of `W` and `h` in `Basic.lean` transcribe the paper and coincide
with that repository's. No other code and no commit history is shared with it.
