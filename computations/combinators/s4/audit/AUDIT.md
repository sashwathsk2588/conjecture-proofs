# Referee audit of `fresh/PROOF.md` (S4 non-termination), 2026-12-21

**Verdict: PROOF HOLDS.** I found no gap or error in the logic. Every finite claim was
re-checked with an engine I wrote from the rule alone, which uses **no normal-form cache**.
The claimed infinite family was also run for 45 consecutive cycles, E_6 → E_51, and every
cycle matched `Σθ_k` exactly.

Files in this directory:
* `engine.py`: the independent engine.
* `audit.py`: the lemma checks. Logs: `audit_run0.log`, and `audit_run40.log` for the run
  with 40 extra cycles.
* `plain.py` / `plain.log`: plain-tree checks and engine cross-checks.
* `xcheck.py` / `xcheck.log`: further engine cross-checks.
* `mutate.py` / `mutate.log`: mutation tests.

The author's data was read as data only: `../proof/unit_data.json` (F, W, the unit) and
`../fresh/sigma_data.json` (Σ and the digit strings). No author code was imported or run.

## 1. The engine and why it is sound

Terms are hash-consed binary applications. To normalise a subterm `s`, `s` is copied into a
private mutable graph; parts of `s` that already contain no redex are referenced, not
copied. The copy is then reduced innermost **in place**. Each contraction names one graph
node whose spine is `X` with exactly 5 arguments and overwrites it with
`z (x w v) (y w v)`. The result is read back into hash-consed form.

Soundness in three sentences:
1. A node reached from the root occurs k ≥ 1 times in the unfolded tree, and those
   occurrences are at disjoint positions. Overwriting the node is therefore exactly k ≥ 1
   genuine tree rewrite steps of `s`.
2. Only this node and its copy are touched. Other occurrences of the same subterm elsewhere
   in the frame are left alone, so each digit means exactly what PROOF.md §1 says.
3. The only memo tables are a copy map, a freeze map, and the purely syntactic predicate "no
   redex below". No rewrite result is ever reused for a different occurrence, and every
   claim is decided by syntactic equality of hash-consed ids after substitution.

Each digit contributes the frame's root step, so every digit string of length ≥ 1 is a `→⁺`.
The engine asserts that every intermediate term is a frame.

Cross-checks of the engine:
* It agrees with a separate plain-tree engine on 26 000 random terms: 20 000 general terms
  (5 011 need at least one step) and 6 000 `X`-spine terms (up to 57 tree steps each).
  Graph steps never exceed tree steps.
* It agrees digit by digit with a plain-tree replay of the first 12 digits of `base`. After
  that the tree exceeds 3·10^5 leaves.
* Lemma U computed both ways gives the same result.

Mutation tests (`mutate.log`) were all caught: a changed digit in `trans` (in the middle and
at the end), in `lc_tail` and in `base`; a leaf `c → b` in Σ; and a wrong rule (x and y
swapped in the contractum).

## 2. Results (`audit_run0.log`, `audit_run40.log`: ALL PASS)

| claim | result |
|---|---|
| F is `X` with 4 arguments and variables v1..v27; W has variables HOLE, E_v2..E_v16 | PASS |
| Lemma U by plain trees (own tuple code) and by the DAG engine; b' has 87 679 leaves and contains w28 | PASS |
| G1, G2, G3 (one root step each, schematic); `U X X X` has 26 leaves | PASS |
| Σ: 3 713 binary nodes, 1.174·10^64 leaves; `Σ = F(c1..c26, v27) v28` with c1..c26 closed; V27 = z1..z23; r = z24 | PASS |
| T: 112 digits, 279 graph steps; Fr is a skeleton frame; Fr.v4..v9 = c4..c9; Fr.v1 = W(NP; …) with e4..e9 = c4..c9; Fr.v27 = Σ.v27 θ'; vars(NP) ⊆ V27; NP θ' = Fr.v1 | PASS |
| B: `U a b →* nf` in 2 steps, then 1 308 digits (3 177 graph steps); E6 = Σθ6 with θ6 total on z1..z24; NPθ6 has exactly 6 W-levels, all with e4..e9 = c4..c9 | PASS |
| C: R* is rebuilt from the top three levels of nest6; `F(R*, Σ.v27) q →⁺ C[Σ[r:=q]]` (66 digits = exactly 3 units, 150 graph steps) | PASS |
| author `segments[k]` = trans + unit^(k−2) + lc_tail, for k = 6..10 | PASS |
| family, k = 6..50 (author segments for k ≤ 10, own-built after that); each stage checked separately (list below) | PASS (45 cycles) |

For each cycle of the family:
1. T applied to E_k gives exactly Fr θ_k.
2. Then (depth − 3) units give exactly `F(R*, Frθ_k.v27) Z'`. This is the U\* bank-shift
   claim, checked concretely.
3. Then C gives E_{k+1} = Σθ_{k+1}, where θ_{k+1} = θ'θ_k on V27 and θ_{k+1}(r) = Z'.
4. The nest depth of NPθ_{k+1} is k+1, and its bottom is the very node nest6.

## 3. Line-by-line audit of the logic

* **Frame descent (§1 table).** I checked all six rows against the reduct
  `c3 (c1 c4 b) (c2 c4 b)`. Every row is a subterm of that reduct, possibly after
  normalising subterms in place, so every digit has ≥ 1 genuine step. Normalising a
  subterm is a sequence of steps of the whole term by Lemma L.
* **Schematic lifting.** Variables never head a redex. The rule's left side is linear with
  `X` constant, so `Step` is closed under substitution. A schematic `s →* nf(s)` therefore
  lifts to `sθ →* nf(s)θ`. That is all that is needed, since `nf(s)θ` need not be normal.
  Frame shape (head `X`, 5 arguments) is preserved by substitution. No step depends on what
  a variable is.
* **Lemma U.** The statement matches the check exactly, including the requirement that the
  wrapper's e4..e9 equal the frame's v4..v9.
* **Corollary U\*.** This is induction on the derivation of `NestOK`, which is well-founded.
  * Step case: Lemma U keeps v4..v9 and v27 and puts x' in v1. The induction hypothesis is
    quantified over all other registers, so it applies.
  * Base case: nest6 has depth 6 ≥ 3, and its top three levels satisfy e4..e9 = c4..c9
    (B'). The bank shift makes the registers after 3 units depend only on p4, p5, p6. I
    recomputed this by hand: v26 ← v24 ← p6.y15. It was also confirmed concretely in 45
    cycles.
  * There is no off-by-one. Each cycle has 112 + 22·(k+1−3) + 66 digits, which matches 266,
    288, … for k = 6, 7, …
* **Theorem, step.**
  * Frθ.v1 = W(NPθ; …) with closed e4..e9, so NestOK holds.
  * σ = (θ'θ on V27) ∪ {q ↦ Z'} applied to Lemma C's left side gives exactly
    `F(R*, Frθ.v27) Z'`, because Frθ.v27 = Σ.v27 θ'θ.
  * θ₁ = θ'θ ∪ {r ↦ Z'} is total on z1..z24.
  * NPθ₁ = (NPθ')θ = Frθ.v1, because vars(NP) ⊆ V27.
  * Note: θ'(z) mentions r = z24 for some z ∈ V27. This is harmless, since θ'θ uses the old
    θ(r), and the concrete runs confirm it.
* **Conclusion.** The Acc/TransGen argument is standard. U X X X is an instance of
  U a b c, so it inherits the infinite reduction by closure under substitution.

Minor textual issues (not gaps):
* The docstring of `check_s4.py` says Σ is "about 10^80 leaves". The true figure is about
  1.17·10^64, as PROOF.md says.
* PROOF.md's "2305 DAG nodes" counts nodes in spine form (head with argument list). The
  binary form has 3 713.

## 4. What was not checked

* No proof assistant was used. My engine is about 200 lines of Python and is trusted. It is
  independent of the author's code and was cross-checked as described in §1.
* I did not count genuine tree steps, which are astronomically many. I only established
  that each digit has ≥ 1 step.
* I did not re-run the Approach A searches (§6), which are irrelevant to the result.

**Confidence that S4 is non-terminating and that this proof establishes it: high (about
97%).** The remaining risk is a shared misconception in how both engines encode the rule.
That risk is reduced by the plain-tree cross-checks and by the rule mutation test failing.
