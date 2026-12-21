# S4 is not terminating (fresh round, 2026-12-21)

Rule, applicable at any position, with application associating to the left:

    S4:   X x y z w v  →  z (x w v) (y w v)

**Status: NON-TERMINATING, with one stated caveat about how three of the lemmas are checked.**

The witness is the term the previous round already suspected:

    U X X X  =  X X (X X X) (X (X X X) X) (X X X (X (X X X) X) (X (X X X) X)) X X X     (26 leaves)

More generally, `U a b c` has an infinite reduction for all terms `a, b, c`.

What is new in this round is the piece the previous round lacked: the segment transition. It is
now proved with an invariant `Inv` that is defined inductively, as Approach B of the brief asked.
The history no longer needs a closed form. Instead:

* one fixed pattern `Σ` describes every end-of-loop frame;
* one fixed substitution `θ'` advances the history;
* an inductive predicate `NestOK` describes the counter.

Approach A, a simpler witness, found no candidate after a serious search (§6).

**The caveat.** The lemmas T, C and B (§3) are finite computations on terms whose trees have
about 10^64 leaves. My checker does them by rewriting on hash-consed DAGs, keeping a cache of
normal forms for each node (§5). It does not do them by plain tree rewriting, which is
physically impossible at that size. Lemma U is checked by plain tree rewriting. Everything else
is proved on paper below.

---

## 1. Definitions (Lean-ready)

* `inductive Term | X | var (n : String) | app (t s : Term)`, written `t s`, associating to
  the left. Variables are inert: a variable never heads a redex.
* `Step` is the least relation with
  * `root : Step (X x y z w v) (z (x w v) (y w v))`,
  * `left : Step t t' → Step (t s) (t' s)`,
  * `right : Step s s' → Step (t s) (t s')`.
* `→⁺` is `Relation.TransGen Step` and `→*` is `Relation.ReflTransGen Step`.
* `Sub s t` means that `s` is a subterm of `t`. "`t →⁺ C[s]`" means `∃ t', t →⁺ t' ∧ Sub s t'`.
* Substitution `tσ` replaces variables. Rewriting is closed under substitution: if
  `Step s t` then `Step (sσ) (tσ)`. The proof is induction on `Step`, using the fact that the
  rule's left side is a pattern.

**Lemma L (lifting).** If `Sub s t` and `s →⁺ s'`, then `t →⁺ t'` for some `t'` with
`Sub s' t'`. The proof is induction on `Sub`, using `left` and `right`. This is S3's Lemma 5.
It is what makes `→⁺ C[·]` composable: `t →⁺ C[t₁]` and `t₁ →⁺ C[t₂]` give `t →⁺ C[t₂]`.

**Frames and digits.** A *frame* is a term `t = X c1 c2 c3 c4 b`, that is, `X` with exactly 5
arguments. Its root step gives `c3 (c1 c4 b) (c2 c4 b)`. Write `nf(s)` for a normal form with
`s →* nf(s)`. The checker computes it, and it is a sequence of `Step`s. A digit `d` picks the
next term `next_d(t)`:

| d | next_d(t) |
|---|---|
| 1 | `c1 c4` |
| 2 | `nf(c1 c4) b` |
| 3 | `c3 nf(c1 c4 b)` |
| 4 | `c2 c4` |
| 5 | `nf(c2 c4) b` |
| 6 | `nf(c3 nf(c1 c4 b)) nf(c2 c4 b)` |

**Lemma FD (frame descent).** `t →⁺ C[next_d(t)]` for every frame `t` and digit `d`.

*Proof.* Do the root step first. Each row is then a subterm of the reduct, or a subterm of the
reduct after some of its subterms are rewritten to normal form. Apply Lemma L. ∎

By induction on its length, a digit string `δ` gives `t →⁺ C[next_δ(t)]`, provided every
intermediate term is a frame. The checker asserts that every intermediate term is a frame.

## 2. Named terms and data

| name | definition | where |
|---|---|---|
| `P`, `N`, `V`, `U` | `X X X`, `X P X`, `X X X N N`, `X X P N V` | |
| `F(v1,…,v27)` | the 4-argument *skeleton*, so a frame is `F(v1..v27) v28`. Each `vi` is a *register* | `../proof/unit_data.json` (73 DAG nodes) |
| `W(y1; y2,y3,e4,…,e9,y10,…,y16)` | the *wrapper* (48 DAG nodes) | `../proof/unit_data.json` |
| `Σ` | a frame pattern: a skeleton instance whose registers `v1..v26` are closed terms `c1..c26`, and whose registers `v27`, `v28` contain the pattern variables `z1..z24` | `sigma_data.json` (2305 DAG nodes, about 10^64 leaves as a tree) |
| `V27` | the 23 variables of `Σ.v27`, namely `z1..z23` | computed |
| `r` | `z24`, the one variable that occurs only in `Σ.v28` | computed |
| `Fr`, `NP`, `θ'` | the output of Lemma T: `Fr` is the frame reached, `NP` is the hole of `Fr.v1`, and `θ'` is a substitution on `V27` | computed by the checker |
| `nest6` | `NP θ6`. It equals `W(W(W(nest3; p4); p5); p6)` for some `nest3` and parameters `p4`, `p5`, `p6` | computed |
| `R*` | the registers in the table below | computed |

`R*` is the register list `v1..v26` given by:

| registers | value |
|---|---|
| `v1` | `nest3` |
| `v4..v9` | `c4..c9` |
| `v2, v3, v10..v16` | the `y2, y3, y10..y16` of `p4` |
| `v17..v25` | the `y2, y3, y10..y16` of `p5` |
| `v26` | the `y15` of `p6` |

`Σ` is the least general generalisation (anti-unification) of the actual end-of-loop frames
`E_3, …, E_11` of `U a b c`. `E_k` is the frame reached right after the last unit of segment
`k`. Section 7 says how it was found. The digit strings are also in `sigma_data.json`:
* `trans`, 112 digits;
* `lc_tail`, 66 digits, which is 3 units;
* `base`, 1308 digits;
* `segments[k]` for `k = 6..10`.

**Definition (NestOK, inductive).** `NestOK x` holds iff either `x = nest6`, or
`x = W(x'; y2, y3, c4, …, c9, y10, …, y16)` for some `y`'s with `NestOK x'`. In Lean this is an
`inductive` predicate with two constructors.

## 3. Lemmas

**Lemma U (unit; from round 2, re-checked here by plain trees).** Take any terms
`y1, y2, y3, y10..y16, w2..w28`. Put `v1 := W(y1; y2, y3, w4..w9, y10..y16)` and `vi := wi` for
`i ≥ 2`. The 22-digit unit then gives

    F(v1, w2, …, w27) w28  →⁺  C[ F(y1, y2, y3, w4..w9, y10..y16, w2, w3, w10..w16, w24, w27) b' ]

for some term `b'`. Note that the wrapper's `e4..e9` must equal the frame's own `v4..v9`.

*Checked:* this is schematic, with all parameters distinct variables, by plain tree rewriting
(`b'` has 87679 leaves). By closure under substitution it holds for all instances.

**Corollary U\* (by induction on `NestOK`).** Suppose `NestOK v1` and `v4..v9 = c4..c9`. Then,
for arbitrary `v2, v3, v10..v26, v27, v28`,

    F(v1, …, v27) v28  →⁺  C[ F(R*, v27) Z' ]      for some Z'.

*Proof.*
* *Case `v1 = W(x'; …)` with `NestOK x'`.* Apply Lemma U. It keeps `v4..v9 = c4..c9` and `v27`,
  and it puts `x'` in `v1`. Apply the induction hypothesis and lift it with Lemma L.
* *Case `v1 = nest6`.* Apply Lemma U three times, with the parameters `p6`, `p5`, `p4` of the
  top three levels of `nest6`. Each level's `e4..e9` is `c4..c9` (check B'). Lemma U's
  register map is a bank shift: bank 1 is `v2, v3, v10..v16`, bank 2 is `v17..v25`, and
  `v26 ← v24`. After three units the registers are therefore exactly `R*`, whatever they were
  before: `v1 = nest3`, bank 1 holds `p4`, bank 2 holds `p5`, and `v26 = p6.y15`. Register
  `v27` is unchanged. ∎

**Lemma T (transition; schematic in `z1..z24`; 112 digits).** `Σ →⁺ C[Fr]`, where:
1. `Fr` is a skeleton frame with `Fr.v4..v9 = c4..c9`;
2. `Fr.v1 = W(NP; …)`, with the wrapper's `e4..e9 = c4..c9`;
3. `Fr.v27 = Σ.v27 θ'`;
4. `NP θ' = Fr.v1`, and `vars(NP) ⊆ V27`.

Since it is schematic, `Σθ →⁺ C[Fr θ]` holds for every `θ`.

**Lemma C (closure; schematic in `q` and `V27`; 66 digits, which is 3 units).**

    F(R*, Σ.v27) q  →⁺  C[ Σ[r := q] ]

**Lemma B (base; 1308 digits).** `U a b c →* nf(U a b) c`, and from that frame
`→⁺ C[E6]` with `E6 = Σθ6` for some `θ6`. Moreover `NP θ6 = nest6`, which has 6 W-levels, each
with `e4..e9 = c4..c9`.

## 4. Theorem

Let `Inv t :⇔ ∃θ, t = Σθ ∧ NestOK (NP θ)`.

* **Base.** `Inv E6` holds by Lemma B, since `NP θ6 = nest6` and that is the base case of
  `NestOK`. Also `U a b c →⁺ C[E6]`.
* **Step.** Let `t = Σθ` with `NestOK (NPθ)`.
  1. Lemma T gives `t →⁺ C[Frθ]`.
  2. Here `Frθ.v1 = W(NPθ; …)` with `e4..e9 = c4..c9`, which are constants that `θ` leaves
     unchanged. So `NestOK (Frθ.v1)`. Also `Frθ.v4..v9 = c4..c9`.
  3. Corollary U\* gives `Frθ →⁺ C[F(R*, Frθ.v27) Z']`.
  4. `Frθ.v27 = Σ.v27 θ'θ`. Lemma C, instantiated by `σ := (θ'θ on V27) ∪ {q ↦ Z'}`, gives
     `→⁺ C[Σθ₁]` with `θ₁ := θ'θ ∪ {r ↦ Z'}`.
  5. `vars(NP) ⊆ V27`, so `NP θ₁ = (NP θ')θ = Frθ.v1`, and therefore `NestOK (NP θ₁)`.
  6. Lemma L composes the three reductions. So `Inv t → ∃t', t →⁺ C[t'] ∧ Inv t'`.
* **Conclusion.** `U a b c` has an infinite reduction, and so does every instance of it,
  including `U X X X`, by closure under substitution. Hence S4 is not terminating.

**Lean.** Use the same argument as S3's §3. Let `G t :⇔ ∃ s, Sub s t ∧ Inv s`. By the step and
Lemma L, `G t → ∃ t', TransGen Step t t' ∧ G t'`. Now prove
`∀ t, Acc (flip (TransGen Step)) t → ¬ G t` by `Acc.rec`, and use `Acc.TransGen`. `Inv` and
`NestOK` are ordinary inductive and existential definitions. The family is `E_{6+n}`, the end
frame of segment `6+n`, and `E_{6+n} = Σθ_{6+n}` with `θ_{k+1} = θ'θ_k` on `V27`.

## 5. What the independent checker confirms (`check_s4.py`, log `check_s4.log`: ALL PASS)

The checker is written from the rule alone and imports nothing from `../proof` or `../s4`. Its
only inputs are `F` and `W` (`../proof/unit_data.json`) and `Σ` with the digit strings
(`sigma_data.json`). It recomputes `NP`, `θ'`, `θ6`, `nest6`, `nest3`, `p4`, `p5`, `p6` and `R*`
itself. Every match is verified by substituting back and comparing syntactically.

| check | statement | method |
|---|---|---|
| U | Lemma U, schematic | **plain trees**, no sharing, no memo |
| S0, S1 | `Σ` is a skeleton instance; `v1..v26` are closed; exactly one variable `r` lies outside `v27` | DAG |
| T, T', T" | Lemma T, all four parts | DAG rewriting |
| B, B' | Lemma B; `NP θ6` is a 6-level nest whose levels all have `e4..e9 = c4..c9` | DAG rewriting |
| R* | `R*` computed from the top three levels of `nest6` | DAG |
| C | Lemma C, schematic | DAG rewriting |
| K0–K4 | **family n = 0..5**: `E_{6+n} →⁺ C[E_{7+n}]` by plain replay of the concrete segment; each `E_k = Σθ_k` (k = 6..11); `θ_{k+1} = θ'θ_k` on `V27`; `NP θ_k` is a W-nest of depth `k` over `nest6` | DAG rewriting |

**About "plain".** In the DAG checks, a term is a hash-consed node. `nf` is innermost rewriting,
and each iteration applies the rule once at a root. It keeps a per-node cache of "this node
rewrites to that normal form". Each cache entry was produced by rule applications, so the cache
is sound. It is still a memo, though, which the brief excludes. Without sharing and a memo these
lemmas cannot be checked at all: `Σ` alone is about 10^64 leaves as a tree. So, strictly against
the brief:
* **plain-tree checked:** Lemma U;
* **DAG-checked:** T, C, B and the family.

**Mutation tests** (inputs in the scratch directory) all FAIL as they should:
* one digit of `trans` changed: the result is not a frame;
* one digit of `lc_tail` changed: normalisation diverges, and the checker reports FAIL;
* one leaf `c` of `Σ` changed to `b`: S0 fails.

The concrete runs K0–K4 test T, U\* and C together on real instances, because each concrete
segment passes through exactly those stages.

## 6. Approach A (a simpler witness): searched, nothing found

All scripts are in this directory and logs are in `logs/`. "Budget" means steps of the stated
strategy.

* **Head (spine) reduction.** This is new here. Among closed spines `X a1..ak` (with each `ai` a
  normal form) of 14 and 15 leaves, exactly 1 and 5 have no head normal form within 3000 head
  steps. They are the known `X X X (X X X) X X X X X X X X` family (`hsearch.py`,
  `logs/hs14.log`, `logs/hs15.log`). So `T` diverges already at the head: its spine grows about
  linearly.
  * Its floor configurations, the 5-element stacks that alone carry the rest of the run, have
    terms of size 10^13 within 200 steps. They show no one-parameter pattern (`floors.py`).
  * No head loop, meaning a spine that is a prefix of a later spine, appears within 3000 steps
    (`loopchk.py`).
* **Head loops `s v⃗ →⁺ (s v⃗)σ Δ`.** Closed part up to 13 leaves, at most 5 variables, 400
  steps: none (`loopsearch.py`, `logs/ls13.log`).
* **General loops `u v1..vk →⁺ C[u s1..sk]`.** Any context and any `si`; `u` a normal form up to
  14 leaves; `k ≤ 5`; 400 normal-order steps. Result: none among 2.5M cases
  (`loop2.py`, `logs/loop2_14_400_5.log`). 78 cases ran over the budget. I reran 5 of them to
  completion, and all 5 normalise, with normal forms of up to 3.2M leaves (`evdepth.py`). The
  other 73 were not rerun.
* **One-parameter families with head prefix**, `Tmpl[Qⁿβ] →⁺ Tmpl[Qⁿ⁺¹β]Δ`, over
  * templates up to 8 leaves with one hole and up to 3 trailing variables,
  * `Q` any one-hole context of up to 4 leaves,
  * `β` up to 5 leaves.

  Result: 24.7M configurations, no hit (`famsearch.py`).
* **Families with the target anywhere**, `u (Qⁿβ) v⃗ →⁺ C[u (Qⁿ⁺¹β) …]` with `Q m = X p q m`
  (the natural one-step hand-back). Ranges: `u` up to 10 leaves, `p, q` up to 4, `β` up to 4,
  `k ≤ 3`. Result: 9.0M configurations, no hit (`fam2.py`, `logs/fam2_10_4_4.log`).
* **Rebuild step for an S3-style counter**, `b x y ⟨r⟩ →⁺ C[[p,q,r,α,β,…, X p q r, …]]`, with
  `b` up to 12 leaves: none (`hbsearch2.py`, `hb3.py`, logs in `logs/`).
* **Building blocks that were found** but could not be assembled into a family:
  * `G = X X X (X X X) X` (7 leaves) gives
    `G x y z →³ X (X X x) y (X (X (X X x) y) z) (x (X (X X x) y) z)`. This puts `x` at the head
    with a copy of `x` inside its argument (`symapp.py` catalogues all such shapes up to 11
    leaves).
  * Every `X p q` is a one-step hand-back: `X p q m A B → m (p A B) (q A B)`.

  Why they do not combine is a heuristic explanation, not a proof: the hand-back transforms
  both arguments. So the copy of the counter gets buried one level deeper per unwinding, and
  recovering it costs a traversal of length `n`. That is exactly the "history" in `U`'s
  segments. I therefore stopped Approach A and did B.

## 7. Approach B: how the invariant was found (observations, then checked as in §5)

Script `bchain.py` and those that build on it (`b1.py` through `b10.py`, `bplan.py`).
* `nest_{k+1} = W(nest_k; …)`, where `nest_k` is the very same DAG node as the start-frame `v1`
  of segment `k` (`b1.py`). The new counter is one wrapper put around the old counter, which
  the history register `v27` keeps at a fixed path.
* At end-of-loop frames, registers `v1..v26` are identical for all `k`. Only `v27` and `v28`
  vary (`b6.py`).
* The 112-digit transition is the same for all `k`. The anti-unifier `Σ` of `E_3..E_11` makes
  Lemma T schematic. `Fr.v27` is an instance of `Σ.v27` by one fixed substitution `θ'`.
* The previous round's obstruction (`trans.log`, "the result is not an F with W-shaped v1") came
  from generalising too far. The new top wrapper is copied out of `v27` without being inspected,
  so it must be kept in the pattern, and `Σ` keeps it.
* The one remaining variable `r` (the deep part of `v28`, the accumulated unit arguments) is
  never inspected by the transition. Lemma C reproduces it as an arbitrary `q`.
* A first attempt using `lgg(E_6..E_11)` failed Lemma C. That lgg assumes 6 constant unit
  layers in `v28`, while Lemma C covers only 3. Taking `E_3..E_11` makes the two agree
  (`bplan.py`, `logs/bplan.log`).

## 8. Confidence and the weakest step

Confidence that S4 is non-terminating: high. The argument is a finite set of computations plus a
short induction. The concrete chain (K0–K4) and the previous round's evaluator evidence (71
segments of shape `A·u^k·B`) agree with it.

Weakest steps:
1. **T, C and B are checked by DAG rewriting with a normal-form cache, not by plain trees**
   (§5). A bug common to hash-consing and `nf` would affect all three. The mutation tests and
   the agreement with the earlier, independently written evaluator reduce this risk; they do not
   remove it.
2. **Formalisation.** In Lean, Lemmas T, C and B need proof by reflection with a verified
   shared-term rewriter. Kernel reduction on trees of 10^64 leaves is out of the question. Lemma
   FD, Corollary U\* and the theorem are routine.
3. Lemma U, and the data `F` and `W`, come from round 2. Lemma U is re-checked here
   independently.

## Files (all in `fresh/`)

| file | content |
|---|---|
| `PROOF.md` | this file |
| `check_s4.py`, `check_s4.log` | independent checker (ALL PASS) |
| `sigma_data.json` | `Σ` as a DAG, and the digit strings |
| `export.py` | regenerates `sigma_data.json` (`python3 export.py 90000`; uses `bplan.py`, `bchain.py` and `../proof/search/nf.py`) |
| `bchain.py`, `bunit.py`, `b1.py`–`b10.py`, `bplan.py`, `bplan2.py`, `bdiag*.py` | Approach B exploration |
| `hc.py`, `hr.py`, `hsearch.py`, `floors.py`, `loopchk.py`, `loopsearch.py`, `loop2.py`, `famsearch.py`, `fam2.py`, `hbsearch*.py`, `hb3.py`, `symapp.py`, `evdepth.py`, `probe*.py` | Approach A searches |
| `logs/` | search logs and `bplan.log` |
