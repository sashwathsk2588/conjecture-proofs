# Upper end of the S4 minimal non-terminating term (2026-12-21)

Rule `S4: X x y z w v -> z (x w v) (y w v)`. Known before: every term with at most 13 leaves normalises
(exhaustive), the 14-leaf `T14 = X X X (X X X) X X X X X X X X` is undecided (not worked on here), and `U X X X`
(26 leaves) diverges (PROOF.md, audit).

## Result

**Interval for the smallest non-terminating term: [14, 16]** (was [14, 26]).

**Witness, 16 leaves:**

    W16 = X X X (X (X X) X (X X) X) X X X X X X

    W16 -> X (X X) X (X X) X (X X X) (X X X) X X X X                     (root of the 5-arg prefix at position ffff)
        -> X X (X X X (X X X)) (X X (X X X)) (X X X) X X X X             (fffff)
        -> X X (X X X) (X (X X X) X) (X X X (X X X) (X X X) X) X X X    (fff)
        -> X X (X X X) (X (X X X) X) (X X X (X (X X X) X) (X (X X X) X)) X X X   (fffa)
         =  U X X X     with a = b = c = X,  U = X X P N V,  P = X X X, N = X P X, V = X X X N N.

So W16 reaches `U X X X` in 4 steps, and `U X X X` has an infinite reduction by `fresh/PROOF.md` (Lean-checked per
the repo; the Lean statement is not re-checked here). The 4-step reduction is checked by plain tree rewriting;
the divergence of `U X X X` itself rests on the existing proof. Hence **W16 is non-terminating** (reductions lift through
the root, here the whole term is the `U` instance). It is consistent with the exhaustive enumeration: W16 is
in the over-budget source list (`../logs/enum16_b200k_over.log.sources`, entry with 16 leaves `X X X (X (X X) X (X X) X) X X X X X X`).

Why `a, b, c` are not extra cost: `W16 = Z X X X X X X` where the last three `X` become `a, b, c`; the schematic version
`Z X X X a b c -> U a b c` holds for all terms `a, b, c` (the 4 steps never look inside the last three arguments), so
`Z X X X a b c` with any `a, b, c` also diverges.

Certificate: `cert16.json` (start term, per-step position over f/a from the root and full result, position of `U a b c`).
Check (own parser, plain trees, no sharing, no memo, imports nothing):

    python3 check_cert.py cert16.json --mutate

Output (`logs/check_cert16.log`): `OK: 16 leaves, 4 steps, U a b c at position "" with a=X b=X c=X; final term 26 leaves`
and six corrupted certificates (wrong position, wrong result, dropped step, wrong `a`, extra leaf, swapped steps) all rejected.

## What was searched

1. **Backward search** (`backsearch.py`, `backwide.py`). Reverse step at a node `z A B` with `A = x w v`, `B = y w v`
   gives `X x y z w v` and saves `|w|+|v|-1 >= 1` leaves, so every reverse step shrinks. Exhaustive closure
   (Dijkstra by leaf count, reverse steps at every position) from `U a b c` with
   * `a, b, c` ranging over the variables `a, b, c` and all terms of at most 4 leaves, total argument size at most 12
     (1728 start terms), plus up to 2 padding leaves `(t X)` / `(X t)` at the root, cap 40 leaves: 80 724 terms explored;
   * (`explore1.py`, earlier run) argument size at most 6 without padding.
   Minimum reached: **16**, always the single chain above (16 -> 17 -> 20 -> 23 -> 26 leaves; the 22-leaf term is a side branch).
   Nothing of 15 or fewer leaves is an ancestor of any of these starts. Log: `logs/backwide_40_12_4_2.log`.
2. **Forward descendants of `U a b c`** (`fwdback.py`, variables a, b, c; depth 12, size cap 400): no descendant contains a
   second `U`-instance (the loop is only reached after the 1308 base digits; those frames have about 10^64 leaves),
   so no larger terms with room for more reverse steps were obtained this way. A deeper run with cap 300 (`fwdback2.py`
   idea: reverse-close all descendants) was too slow in Python and was stopped, no result.
3. **Forward scan of the undecided 15-leaf terms** (`fwdscan.py`, `fwdscan2.py`, built on `../min/explore14.py` and
   `../audit/engine.py`). Terms 2-6 of `../over_sources_flat.txt`. Method: innermost fold to the first frame, then
   greedy innermost frame descent (explore14's rule), every visited frame tested for a subterm `X X P N V _ _ _`.
   * `fwdscan.py`: 600 frames each, deterministic (logs `logs/fwd15_*.log`): no hit.
   * `fwdscan2.py`: 300 frames each, 4 seeds that randomise between the two digit chains (`logs/fwd15r_*`): no hit
     (all 20 runs completed).
   This is evidence only. These descents are one strategy family, depth 300-600 of an unbounded descent.
   The 16-leaf undecided terms were not scanned (not needed: 16 is already reached).
4. Not done: leftmost-outermost / other strategies on shared terms; extending the enumeration to 17+ leaves (not useful now);
   matching `Sigma`/`NestOK` frames from outside the U family; pattern-matching base-path frames other than `U a b c`.

## What remains open (what the interval [14, 16] means)

From the exhaustive enumeration (`../README.md`), the only 14-leaf term that can diverge is `T14`. At 15 leaves a
diverging term must be one of the 5 undecided sources or one of the 2 terms that contain `T14` as a proper subterm
(`T14 X`, `X T14`): 7 terms. So the minimum is 14 or 15 only if `T14`, or one of those 5 terms, or (via `T14`) one of the 2,
diverges. Each was only scanned along the descents above; nothing was proved about them, and no claim of normalisation
or divergence is made.

## Files

`backsearch.py` (reverse-step search), `backwide.py`, `fwdback.py` (forward successors, `U` detector), `make_cert.py`
(builds the certificate from the search chain), `check_cert.py` (independent checker), `cert16.json`, `fwdscan.py`,
`fwdscan2.py`, `srcs.py` (parses `../logs/enum16_b200k_over.log.sources`), `logs/`. `explore1.py`, `explore2.py`,
`fwdback2.py` are throwaway exploration scripts.
