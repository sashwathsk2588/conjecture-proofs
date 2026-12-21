# S4 termination: status PARTIAL (no proof either way)

Rule: `X x y z w v → z (x w v) (y w v)`. Application associates to the left.

**Result.** I did not prove non-termination, and I did not prove termination. This file
records what is now established and checked mechanically (§2), what is evidence only (§3–4),
and what failed (§5). Nothing in §3–4 is a lemma.

The main new finding is a structurally simpler non-normalising candidate than `T`. It is
schematic in its arguments, and its call chain has an exactly arithmetic shape. That is the
same shape the S3 counterexample had.

---

## 1. Named terms

`a, b, c, r` are variables. They are inert: a variable never heads a redex.

| name | term | note |
|---|---|---|
| `P` | `X X X` | |
| `N` | `X P X` | |
| `V` | `X X X N N` | X with 4 arguments `X, X, N, N` |
| `U` | `X X P N V` | 23 leaves; normal form; DAG of 5 nodes |
| `t1` | `P V a` | |
| `t2` | `X t1 b` | |
| `t4` | `V t2 c` | |
| `t5` | `X b t4` | |
| `t6` | `X a t5` | |
| `t9` | `X a t5 (X (X N t6) t6) t5` | |
| `S0` | `X a t5 (X t6 (X P X (X (X N t6) t6) t5)) t9` | |
| `R0` | `a t2 c` | |
| `Θ(S,R)` | `V t2 c (X S (X N t6 (X t5 S) R)) (X a t5 (X t5 S) R)` | |

**Candidate witness:** `U X X X`, which written out is

    X X (X X X) (X (X X X) X) (X X X (X (X X X) X) (X (X X X) X)) X X X      (26 leaves)

More generally the candidate is `U a b c` for arbitrary `a, b, c`.

## 2. Mechanically checked lemmas (`check.py`, log `check.log`: ALL PASS)

`check.py` does plain tree rewriting from the rule alone: no memoisation, no sharing, and no
evaluator. A certificate is a list of pairs `(k, i)`: do `k` root steps on the current subterm,
then descend into spine argument `i`. Replaying a certificate is a reduction `t →* C[s']`, and
the checker compares `s'` with the claimed term syntactically.

* **G1** `t5 x y z → x (b y z) (t4 y z)`: one root step, schematic in `x y z`. This is a hand-back: `t5` plays the role that `Q` played in S3.
* **G2** `N u y z → u (P y z) (X y z)`: one step, schematic.
* **G3** `P u y z → u (X y z) (X y z)`: one step, schematic.
* **L0** `U a b c →⁺ C[Θ(S0, R0)]`: 20 steps, schematic in `a b c`.
* **L1** `Θ(S0, r) →⁺ C[Θ(S1, R1)]` with `S1 = t5 t9 D1`: 33 steps.
* **L2** `Θ(S1, R1) →⁺ C[Θ(S2, R2)]` with `S2 = t5 t9 D2`: 40 steps.
* **L3** `Θ(S2, R2) →⁺ C[Θ(S3, R3)]` with `S3 = t5 t9 D3`: 68 steps.

L1–L3 hold with `R0` replaced by the variable `r` (they are schematic in `r`, `a`, `b` and
`c`). They also hold with `r := R0`, which is the concrete chain from `U a b c`. The terms
`Sk`, `Rk` and `Dk` are whatever the certificates produce. The checker prints their sizes;
`S3` has 270773 leaves.

What these lemmas do **not** give: L1–L3 are three finite steps. They are **not** schematic in
`S`. With `S` a variable, no Θ-form is reachable (breadth-first search to depth 12). So they
do not iterate on their own. The certificate grows from L1 to L3 (4, 6, then 19 descents), and
that growth is the counter that a proof would have to capture.

## 2b. The unit lemma: one layer of the counter is peeled (round 2, checked schematically)

This section uses frames: a pair `(u, b)` of normal terms with `u = X c1 c2 c3 c4`, standing
for the redex `u b`. A one-digit move turns a frame into a redex inside a reduct of `u b`
(see the docstring of `check_unit.py`). So a digit string `δ` from `(u, b)` to `(u', b')`
proves `u b →⁺ C[u' b']`.

**Data.** `unit_data.json` holds three things, all of which contain only `X`, `a`, `b`, `c`
and pattern variables:
* the skeleton `F(v1, …, v27)`, a 4-argument normal form with a DAG of 73 nodes;
* the wrapper `W(x; e2, e3, e4, …, e16)`, with a DAG of 48 nodes;
* the 22-digit unit `u = 2562562356125655615561`.

Both `F` and `W` were obtained by greedy generalisation (`search/gen4.py`, `search/ctx2.py`):
* At every unit start of segments 4 and 6, the frames generalise to the *same* skeleton
  `F · v28` (`search/gen4.log`: "all equal: True").
* In every case observed, the `v1` value at one unit start is `W` applied to the next unit's
  values (`search/ctx2.py`).

**Lemma U (unit).** Let all of the following be arbitrary terms: `y1, y2, y3, y10, …, y16`
and `w2, …, w28`. Put `v1 := W(y1; y2, y3, w4, …, w9, y10, …, y16)` and `vi := wi` for
`i ≥ 2`. Then

    F(v1, w2, …, w27) w28  →⁺  C[ F(v1', …, v27') b' ]

where:
* `v1' = y1`;
* `v2' = y2` and `v3' = y3`;
* `v4', …, v9'` are `w4, …, w9`, unchanged;
* `v10', …, v16'` are `y10, …, y16`;
* `v17', …, v25'` are `w2, w3, w10, w11, w12, w13, w14, w15, w16`, in that order;
* `v26' = w24` and `v27' = w27`;
* `b'` is some term that contains `w28`.

`check_unit.py` confirms this, log `check_unit.log` (PASS). It recomputes every normal form by
plain rewriting with all parameters distinct variables, replays the 22 digits, and compares
the resulting function part with `F` under the substitution above syntactically. Because
rewriting is closed under substitution, the lemma holds for every instance.

**Corollary U^n (by induction on n, as in S3's Lemma 3).** Call `v1` a *W-nest of depth n*
over a base `β` if it is `W(W(⋯W(β; p_n)⋯; p_2); p_1)`, where each level has its own
parameters and every level's `e4, …, e9` equals the frame's `v4, …, v9`. In that case

    F(v) v28 →⁺ C[F(v^(n)) b^(n)],   with v1^(n) = β.

*Proof.* Induction on `n`.
* The case `n = 0` is trivial.
* For `n + 1`, apply Lemma U with `y1 :=` the depth-`n` nest. Lemma U leaves `v4, …, v9`
  unchanged, so the hypothesis holds for the remaining nest. Apply the induction hypothesis
  and lift it through the context `C`.

**Status of the link to the witness: evidence, not checked by `check.py`.**
* At the first unit of segments 3, 4 and 5 of the call chain of `U a b c`, the frame is an
  instance of the skeleton.
* Its `v1` is a W-nest of depth exactly 3, 4 and 5 respectively (`search/segrel.log`).
* The base `β` of the nest is the same 33-node term in every case.
* `v4, …, v9` are the same constants in every segment.
* The `k` units of segment `k` are exactly Corollary U^k. That accounts for the factor `u^k`
  in `A · u^k · B`.

## 2c. What is still missing (why this is not yet a proof)

What is missing is the **segment-transition lemma**. It would say: the end-of-loop frame
(`v1 = β`) reduces, along the fixed digit string `B · marker · A`, to a frame whose `v1` is a
W-nest of depth `k + 1`. It would have to say this for all `k`.

The data show that the new nest is **not** made from the end-of-loop registers or from the
argument `v28` (`search/segrel.log`: no level of the new nest equals or contains them).
Instead, the first frame of segment `k + 1` contains the function parts `F` of units
`1..k` of segment `k`. So the new nest is rebuilt from the history the frame has accumulated.
Its parameters grow with `k`: the register DAG sizes at segment starts grow by about 300 per
segment.

What a proof still needs:
1. a closed form for that accumulated history, which is a second, interleaved family;
2. a schematic lemma for the fixed `A`/`B` part that converts the history into the new nest.

I did not find (1). So the family is not closed and S4 non-termination is **not proved**.

## 2d. Round 3: generalising the transition (still not a proof)

This round tested approach 2 of the brief: replace the history registers by variables wherever
the transition does not inspect them. Script `search/trans.py`, log `search/trans.log`.

**Setup.** For segments 3, 4 and 5, take the end-of-loop frame (`v1 = β`). Generalise it
greedily: replace a subterm by a fresh variable whenever the call-chain path over a fixed
horizon is kept. The horizon is 90 digits and covers the transition `B · marker · A` plus one
unit of the next segment.

**Result 1: the transition path is schematic.** All three segments give the *same* skeleton
`T`, with 63 DAG nodes ("same skeleton across segments: True"). Replaying `T` with all its
variables fresh reproduces the 72-digit transition path exactly. So the order of reduction
along `B · marker · A` does not depend on the history.

**Result 2: the transition result is not schematic.** After those 72 digits, the frame reached
from `T` with variables is **not** an instance of the unit skeleton `F`, and its `v1` is not of
the form `W(…)`. In the concrete runs, the frame reached is an instance of `F` with `v1` a
W-nest of depth `k + 1` (§2b).

So the invariant shape after the transition, which the next application of Corollary U^n
needs, depends on the *contents* of the history variables of `T`. It does not depend only on
`T`'s fixed part.

**The precise gap.** The step that is not schematic is the claim "the post-transition frame is
`F(v)` with `v1 = W(⋯)`". A proof needs a predicate `H(k)` on `T`'s history variables such that:
1. `H(k)` makes the post-transition frame an instance of `F` with a W-nest of depth `k + 1`;
2. `H(k)` is re-established at the next end-of-loop frame.

I did not find `H`. Approaches 1 (a recursive constructor) and 3 (a simpler witness) were not
carried out in this round.

## 3. Evidence that `U a b c` has no normal form (evaluator, `evidence.py` / `evidence.log`)

* **Independent of the arguments.** For all 8 choices of `X` or a fresh variable in each of
  the 3 argument slots, the memoised evaluator reaches the same maximum recursion depth (42739
  at a budget of 1e5). So the divergence does not depend on what `a, b, c` are.
* **Needs all three arguments.** `U v`, `U v w` and `U a` with 1 or 2 variables normalise.
* **One linear descending chain.** The recursion depth is 0.43 × calls in the Python evaluator.
  The README's C++ `s4 eval` on `U X X X` agrees: depth 860900 after 2·10⁶ calls. The DAG size
  of the stacked terms grows linearly.
* **Exactly arithmetic shape.** Each in-progress call records which of its 6 sub-calls is
  running. The resulting path splits at the marker `1235623561535335356` into segments. For
  every one of the 71 complete segments (depth 64213), segment `k` is exactly
  `A · u^k · B`, where `u = 2562562356125655615561` has 22 digits and `A`, `B` are fixed.
  Segment lengths are `93 + 22k`. This is the signature of a non-looping, counter-driven
  divergence, as in S3, where the hand-back `Q` was unwound once per level.
* So `U a b c` behaves like S3's `b (Qⁿ b)`. A plausible reading, **not proved**: `t5` (G1)
  is the hand-back, and the k-fold repetition of `u` is the unwinding of k nested `t5`
  wrappers. The L1–L3 data fit this reading: every `Sk` has the shape `t5 t9 Dk`, and `D3`
  itself starts `t5 R0 …`.

## 4. Facts about the known undecided term `T = X X X (X X X) X X X X X X X X`

* **`T`'s divergence is schematic in its last two leaves.** Replace any single leaf of `T` by a
  variable: every replacement normalises except the last two leaves. With 2 or 3 leaves
  replaced, the only over-budget case is the last two together. Write `W` for the normal form
  of the 12-leaf prefix `X X X (X X X) X X X X X X`, that is `X X n4 n7 n8` (tree of 79
  leaves, DAG of 11 nodes). Then `W a b` with variables `a, b` does not finish within budget.
  `T = W X X` is an instance of it.
* `W a b` is "wide" (depth grows logarithmically), and its call chain never repeats a function
  term. `U a b c` is "deep" and regular, which is why I switched to `U`.
* Among normal forms of all terms with ≤ 13 leaves, applied to 1, 2 or 3 variables (budget
  5000, `termsvar13.log` in scratch), the only over-budget ones are `W` (k = 2), the 13-leaf
  prefix's normal form (k = 1), and three with k = 3:
  * `U`;
  * `X X X (X m m) (X X m m)` with `m = X (X X) X`, where depth grows logarithmically;
  * one with 62 leaves.

## 5. What was tried and ruled out

* **Self-applications.** `u u` for every normal `u` with ≤ 11 leaves normalises (budget 2·10⁴).
* **Applying to a variable.** `u x` with variable `x` never puts `x` at the head, for every
  normal `u` with ≤ 10 leaves. The S3 shape `b x →* C[x (Q x)]` needs `x` at the head.
* **S3-style hand-back `Q y z →* C[y z]`.** Impossible for every `Q`, not just small ones. The
  first argument a head variable receives is always a fresh compound term, and terms never
  reduce to a bare variable, because every step adds `|w| + |v| − 1 ≥ 1` leaves. The weaker
  `Q y z →* C[y (R z)]` with `R` closed also has no instance with `Q` ≤ 9 leaves. The usable
  hand-back is G1's form `t5 x y z → x (b y z)(t4 y z)`, which passes on two transformed
  arguments.
* **S3-shaped families.** I searched families whose function part is `B (Qⁿ B)`, with `B` a
  3-argument normal form of ≤ 10 leaves, `Q` of ≤ 6 leaves, and 1 or 2 variable arguments.
  None reappear on the call stack.
* **Loops.**
  * For `W a b`, replacing any one subterm of the recurring argument by a variable never gives
    `apply(H, β[y]) ⇝ apply(H, β[s(y)])`.
  * Θ is a loop in `R` but not in `S`.

## 6. What is unproved, and the concrete next step

The missing piece is an explicit description of `Dk` (equivalently, of the segment-start
frames) as `Context[t5-wrapper^k(·)]`. That needs two lemmas, as in S3:

1. a hand-back lemma by induction on `k`, built from G1;
2. a schematic "one segment" lemma `Θₖ →⁺ C[Θₖ₊₁]`.

The data say this description exists. The segment shape is exact for k ≤ 70. But I did not
extract it, so **termination of S4 remains open as far as this work goes.** A good start is
the segment-start frames of `U a b c` in `evidence.py`'s path. Generalising them greedily
(replace a subterm by a fresh variable whenever one segment of the path is preserved) leaves a
skeleton of about 110–130 DAG nodes. Its only growing part is a nest of `X (X a …)` layers
whose depth equals the segment number.

## Files

* `check.py`, `check.log`: the independent checker (G1–G3, L0–L3).
* `check_unit.py`, `check_unit.log`, `unit_data.json`: the independent check of Lemma U (§2b).
* `evidence.py`, `evlib.py`, `evidence.log`: the evaluator evidence in §3–4. This is not a proof.
* `search/`: every search script and log from both rounds, run with `search/nf.py` as their
  library:
  * §5's searches: `selfapp`, `varapp`, `varrep`, `varrep2`, `termsvar` (and `termsvar13.log`),
    `xhead`, `handback`, `hb2`, `s3shape` (and `s3shape_10_6.log`);
  * Θ-chain tools: `hred`, `thlib`, `schem*`;
  * unit analysis: `gen4`, `loopt`, `envs`, `ctx`, `ctx2`, `unitlem`, `segrel`, each with a log.
  
  Scripts without a log here were run only in the session; their outputs are quoted in §5.
