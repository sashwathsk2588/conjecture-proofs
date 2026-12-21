# Literature note: is a p-adic law for sum 1/(k H_k) already published?

Date of search: 2026-12-20. Only pages marked "opened" were actually fetched and read in this task.
Everything else is marked "not opened" and rests on a search snippet or a secondary citation.

**One-sentence answer.** In everything I could open or see in search results, no p-adic valuation law for
`sum 1/(k H_k)` and no unconditional non-integrality result for iterated harmonic numbers `h_j(n)`, `j >= 2`, is
published; the conjecture is stated with numerical evidence only. This is absence of evidence in a limited search,
not proof of absence.

| Source | Status | What it contains | What it does not contain |
|---|---|---|---|
| https://arxiv.org/abs/2303.02832 "Iterated harmonic numbers", J. Marshall Ash, Michael Ash, Rafael Ash, Angel Plaza (v1 6 Mar 2023, v2 11 Apr 2023) | abstract page opened (not the full PDF) | Defines `h_j`; reproduces the proof that only `H_1` is an integer; "numeric evidence" for `j = 2, 3`; conjectures non-integrality for all iterated harmonic numbers. | Nothing in the abstract about p-adic valuations; no proof for `j >= 2`. |
| https://lefttosolve.com/p/arxiv-2303.02832 | opened | Lists the problem as open (a Lean target "for every `j >= 2`, `n >= 2`, `h j n` is not an integer"), two proposed reductions R1, R2 each with two still-open hypotheses, several agents handed it back. | No p-adic law, no solution. |
| https://arxiv.org/abs/2503.15714 Carofiglio, Cherubini, Gambini, "On Eswarathasan-Levine and Boyd's conjectures for harmonic numbers" (19 Mar 2025) | abstract page opened | Numerical evidence for three conjectures on `J_p = {n : p | H_n}` (finiteness with growth bound, harmonic primes of density `1/e`, no `H_n` divisible by `p^4`); checks for `p <= 16843`; enumerates harmonic primes. | Nothing on iterated harmonic numbers or sums of `1/(k H_k)`. |
| Sanna, "On the p-adic valuation of harmonic numbers", J. Number Theory 166 (2016) 41-46 | not opened (two PDF links returned unreadable binary); metadata and summary from a search snippet only | Per the snippet: an upper bound on `#(J_p ∩ [1,x])`, and `v_p(H_n) = -floor(log_p n)` on a set of logarithmic density > 0.273. | Cannot say anything about its full text; the snippet does not mention `1/(k H_k)`. |
| Eswarathasan-Levine, Discrete Math 1991 | not opened (original paper not found); only secondary descriptions in search results | Secondary sources say they conjectured `J_p` finite, gave a method to compute it, and showed `p-1, p^2-p, p^2-1 ∈ J_p` for `p > 3`. | Unverified here. |
| Boyd, "A p-adic study of the partial sums of the harmonic series", Experimental Math. 3 (1994) | not opened (Project Euclid PDF returned empty); secondary descriptions only | Per secondary sources: improved algorithm for `J_p`, probabilistic (branching process) model. | Unverified here. |

Related, seen only as search hits and not read: arXiv 1606.05722 (multiple harmonic sums are (nearly) never integers,
p-adic arguments, but about multiple harmonic sums, not `h_j`); arXiv 2303.15010 (p-adic valuation of harmonic sums);
a search snippet says a later published version of 2303.02832 (College Mathematics Journal, adding Nathan McNew as
author) exists; its content was not opened. A search for papers citing 2303.02832 found none that treat p-adic
non-integrality, but citation search with this tool is weak.

What the harmonic-number literature does give is the input facts this directory computes with: `p-1, p^2-p, p^2-1` are
the first elements of `J_p` (secondary description of Eswarathasan-Levine). The multiplicative-in-`p` pattern
`{p-1, p^2-1} * p^a` for the bad terms of `sum 1/(k H_k)` was not found in any source seen.
