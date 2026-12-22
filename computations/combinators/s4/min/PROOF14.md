# Is the 14-leaf term T14 non-terminating? (2026-12-21)

    T14  =  X X X (X X X) X X X X X X X X        rule  S4: X x y z w v → z (x w v) (y w v)

**Status: UNDECIDED.** I did not find a proof of non-termination, and I found no normal form. Nothing
below claims either. What is established is a long certified reduction, plus negative results that say
the obvious route (reach the known witness `U a b c`) does not work along the paths I examined. The
term has its own, more complicated recurrence.

## 1. What is proved (machine-checked by replay)

Let `nf13` be the normal form of the 13-leaf prefix `X X X (X X X) X X X X X X X` and `f0 = nf13 X`.

1. **(P1, P2)** `T14 →* f0` in 45 plain leftmost-outermost tree steps. The steps are on the prefix and
   are lifted through `[·] X`. `nf13` has 2264 leaves; `f0` is a *frame* (`X` with exactly 5 arguments).
   This step is checked by plain tree rewriting, with no sharing and no memo, and agrees with the shared
   engine.
2. **(P3)** There is a digit string `δ` of length 30 000 (`data14.json`, digits in the sense of
   `fresh/PROOF.md` §1) such that every intermediate term `f_i = next_{δ[..i]}(f0)` is a frame. So, by
   Lemma FD and Lemma L of `fresh/PROOF.md`,

       T14 →⁺ C[f_30000]   in at least 30 045 genuine tree steps.

   124 253 graph contractions are performed. Each contraction is ≥ 1 genuine step.
3. **(P4) A hub.** Let `H := X X c2 c3 c4` be the closed term formed from the registers of `f_15`. It has
   DAG sizes 20, 58 and 52 for `c2`, `c3`, `c4` (written out in §3). Then exactly 307 of the frames
   `f_0..f_30000` have the form `H b`, starting with `f_15` and ending with `f_29992`. All 307 `b`s are
   pairwise distinct.
4. **(P5)** The generalised base lemma of the known witness re-checked: with `a, b, c` *variables*,
   `U a b c →* nf(U a b) c` (2 graph steps), and the 1308 `base` digits lead to a frame equal to `Σθ6`.
   This reduction is schematic in `a, b, c`, as `fresh/PROOF.md` claims.

None of this implies non-termination. A 30 000-digit descent is only evidence. It is consistent with the
earlier C++ run, which reached 1.7·10^8 `apply` calls without unwinding.

## 2. The suggested route does not apply along the examined paths (search results, not proofs)

* **Innermost descent, 30 001 frames** (`check14.py` P6, `match14.py`, `subscan14.py`). No frame
  `f_i` is an instance of any of the following, with `a, b, c` and `z1..z24` as pattern variables:
  * `U a` (the first redex of `U a b c`);
  * `nf(U a) b`;
  * any of the 1309 frames on the base path of `U a b c`;
  * any frame of segment 6 (checked on every 10th frame, `subscan14.py`);
  * `Σ`.

  Along an innermost descent every proper subterm of a frame is a normal form. A redex such as
  `U a b c`, or a `Σ`-instance, can therefore appear only as the whole frame. So frame-level matching is
  complete *for this path*. Re-running `subscan14.py` over all 272 609 distinct DAG nodes confirms that
  no proper subterm even has frame shape.
* **Head (leftmost-outermost) reduction, 2 000 steps** (`headscan14.py`). This strategy keeps
  unevaluated redexes, so `U` could in principle appear literally. It does not: there is no subterm with
  spine `X X P N V …`, and no instance of a base-path frame.
* **Different digit alphabet.** The `U` family runs on the 22-digit unit `2562562356125655615561`. Blocks
  of the form `…3336633336…` dominate T14's descent, and the U unit never occurs in it.
* The innermost path is robust: step budgets 200 and 5000 for the greedy choice of digit give the same
  4 000-digit prefix. The greedy rule also reproduces `fresh/`'s `base` string exactly on `U a b c`.

So "T14 reduces to a term containing `U a b c`" is **not** established. On the innermost path it is
false for the first 30 000 frames.

## 3. What T14's recurrence looks like (observations for a future round)

* **Hub registers** (from `f_15`, with `m0 = P = X X X` and `m1 = N`):

      m2 = X m1 X      m3 = X m2 X      m4 = X m3 X      m5 = X m0 X m3 X     m6 = X X m5
      m7 = X m6 m4     m8 = X m7 X      m9 = X m4 m8     m10 = X X m9         m11 = X X m7
      m12 = X m1 X m11 X    m13 = X m7 m12   m14 = X m11 X    m15 = X m13 m13 m14
      m16 = X m1 X m10 m15  m17 = X m9 m15   m18 = X m8 m17   m19 = X m9 m16  m20 = X m10 m15
      m21 = X m19 m19 m20   m22 = X m18 m21  m23 = X m7 X m22 X   m24 = X m21 m23
      m25 = X m9 m15 m22 X  m26 = X m7 X m24 m25   m27 = X m0 X m23 m26   m28 = X m23 m26
      H = X X m9 m29 m30,   m29 = X m9 m16 m27 m28,   m30 = X m9 m15 m24 m25

  At the hub the digit is always 3, and the next term is `m29 (X m30 b)`. The argument `b` is the only
  thing that changes. It always has the form `X α β γ δ`, where `(α, β)` takes three recurring shapes
  (DAG sizes `(7,1)`, `(12,11)`, `(9,1)`) and `γ`, `δ` grow.
* **Not a loop modulo `b`.** If `b` in `H b` is replaced by a variable, the schematic replay stops being
  a frame after 225 digits. The descent inspects `b`, so a certificate needs a grammar for the `b`s, in
  the same way that `NestOK` describes the counter of `U`.
* **Nested counter.** Splitting the digit string at each `1` shows ruler-like blocks of the form
  `A B A C A B A D`, with `A = 66252662663` and `B = 43336662663`. The DAG size of the frames is a nested
  sawtooth:
  * There are deep drops at frames 1194 and 12 664.
  * The second macro-segment repeats the first one's sub-level checkpoints *exactly*, with offset
    11 169. Frames 2282/13451, 2713/13882, 3511/14680 and 6299/17468 have equal `c1..c4` and equal DAG
    sizes, and differ only in `b`.
  * The second macro-segment then continues past frame 30 000 without a deep drop. Its sub-level minima
    rise: 8 314, 12 004, 15 874, 19 548, 23 108, …
  * So macro-segments lengthen by more than a constant. This is a multi-level counter, unlike `U`'s
    single W-nest, whose segments grow by 22 digits per level.

  A proof in the style of `fresh/PROOF.md` would need one inductive predicate for each counter level, or a
  single predicate over a richer grammar. That is plausible, but it is a new project and was not done
  here.
* `logs/trace30k.tsv` has, for each frame, the digit, the DAG size and the node ids of `c1..c4, b`.
  It is the starting data for that project. `lgg14.py` (anti-unification of frames at a digit block)
  timed out on 20 occurrences, because pairwise anti-unification of DAGs of that size needs a better
  algorithm (`fresh/bplan.py` has one that works on registers).

## 4. Does the written proof cover `U a b c` for all a, b, c?

* **Written proof and audit: yes, schematically.** Σ's constant registers contain the leaves `a, b, c`,
  and Lemma B is replayed with `a, b, c` as variables (audit `B`, and P5 here). Lemmas U, T and C are
  schematic in their own variables and treat `a, b, c` as inert constants. So by closure under
  substitution, the invariant argument goes through for every instance.
* **Lean: only `a = b = c = X`.** The store does keep `a, b, c` as variables 1, 2, 3, but every
  valuation used fixes them to `X`. `σX` is `fun _ => X`, and `zv z` sends every variable outside
  401..424 to `X`, so `Sig z`, `sig27`, `NP` and therefore `Inv` are all at `a = b = c = X`.
  `LemmaB.base_step` states `Reach4 UXXX (Sig z6)`. Since T14 does not reach a `U`-instance here, this
  gap does not matter for T14. `LEAN_NOTES.md` says what would have to change if it ever did.

## 5. How it is checked

    cd computations/combinators/s4/min
    python3 check14.py                  # ALL PASS, about 5 min (logs/check14.log)
    python3 check14.py --mutate-digit   # one digit changed: P3, P4 FAIL
    python3 check14.py --mutate-rule 2000   # x,y swapped in the plain-tree rule: P1 FAIL

`check14.py` imports `../audit/engine.py` read-only. That engine uses shared terms with in-place graph
contraction, so each contraction is ≥ 1 genuine tree step. It has no normal-form cache. The plain-tree
code for the prefix is my own and is in `check14.py`. The data file `data14.json` was recorded by
`check14.py --record` from the trace that `trace14.py` produced.

## 6. Weakest points and what was not done

* The conclusion is UNDECIDED. The structural observations in §3 are observations, not lemmas.
* The negative result in §2 covers two strategies only: the innermost descent for 30 000 frames, and head
  reduction for 2 000 steps. T14 has many other reduction paths, and the route through the `U` family could still succeed
  on one of them or later on the innermost path. Nothing here excludes that.
* The step counts in P3 are lower bounds (one step per digit). The true number of tree steps is far
  larger.

## Files (`min/`)

| file | content |
|---|---|
| `PROOF14.md` | this file |
| `LEAN_NOTES.md` | what a Lean formalisation would need |
| `check14.py`, `logs/check14.log`, `data14.json` | the replay checker, its log (with mutation runs), and the recorded digits, fingerprints and hub indices |
| `explore14.py`, `trace14.py`, `match14.py`, `subscan14.py`, `headscan14.py`, `lgg14.py` | search aids (greedy descent, trace, U-family matching, subterm scan, head-reduction scan, anti-unification) |
| `logs/trace4k*.{tsv,digits}`, `logs/trace30k.{tsv,digits,progress}`, `logs/subscan30k.log` | traces and scan logs |
