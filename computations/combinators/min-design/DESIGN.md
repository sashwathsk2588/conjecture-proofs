> **Status (2026-12-21).** Everything described here is implemented and proved; no `sorry` remains.
> Both data sets are generated at bound 13 by `gen_split.py` (S3 at 14 was projected at about 31
> minutes of build time and not built). The text below is kept as the design record, so its
> "remaining" lists and stand-in remarks describe the state before implementation.

# Smallest non-terminating S3 / S4 terms: Lean design (2026-12-21)

Status: **design ready.** The whole `ConjectureProofs/Combinators/Min/` tree compiles (0 errors).
The theory half is **proved**: Klop's lemma, local confluence for any one-rule system of this
shape, the increasing measures, and `S4_sn_of_wn` / `S3_sn_of_wn` (axioms: `propext`,
`Classical.choice`, `Quot.sound`). The certificate checker is real and kernel-checked on stand-in
data. Five `sorry`s remain (done; see the status note at the top):
* `sub_spec` and `claims_sound` in `ClaimsSound.lean`;
* `tables_sound` in `TablesSound.lean`;
* `S4_bound_ok` and `S3_bound_ok` in `Main.lean`. These two become `by decide` once the data is
  generated at the final bounds.

**Bounds.** S4 at 13 is feasible: about 7 to 8 minutes of CPU, if the check is split as described
in section 5. S3 at 17 is **not realistic** with this design: about 15 hours of CPU, about 1,100
data files and about 7 GB of `.olean` files. The recommended S3 bound is **15**, at about 70
minutes of CPU. Bound 16 is possible, at about 4 hours. `Main.lean` states the S3 theorem at 13
(see the status note at the top).
This is a deliberate, stated change from the intended 17.

## 1. The route

```
WN  --(certificate, decide +kernel)-->  every term with <= N leaves has a normal form
WN  --(Klop: WCR + increasing measure)-->  SN  (Acc form of the target theorems)
```

**Klop's lemma** (`Klop.lean`, proved). Let `R` be locally confluent and increasing, that is,
`μ : α → ℕ` strictly increases along every step. Then every weakly normalising element is
strongly normalising. The proof is by strong induction on `μ n − μ a`. Every reduct of `a`
reduces to the normal form `n`, so every reduct has `μ ≤ μ n`.

**Local confluence** (`Rule.lean`, proved once for all ρ). `RStep ρ` is the context closure of
`X x y z w v → ρ x y z w v`. The left-hand side has no critical pair: a proper non-variable
subterm has fewer than five spine arguments. So two steps either commute or one of them is
inside an argument of a root redex. In the second case the join needs only `Mono ρ`: reducing
the arguments reduces `ρ x y z w v`. `Mono ρ3` and `Mono ρ4` each take one line. `step3_eq` and
`step4_eq` identify the frozen `Step3` and `Step4` with `RStep ρ3` and `RStep ρ4`. The generic
proof cost less than two concrete ones would: about 60 lines in total.

**Measures** (`Measure.lean`, proved).
* S4: `leaves` strictly increases. The contractum has `|w| + |v| − 1 ≥ 1` more leaves.
* S3: `leaves` only weakly increases, and is unchanged exactly when `v = X`. In that case the
  step `X x y z w X → x y (z X) (w X)` lowers `ldSum` by `|x| + |y| + 4`. Here `ldSum` is the sum
  over the leaves of their *left depth*, the number of function-part edges from the root.
  Because `ldSum ≤ leaves²`, the measure
  **`mu3 t = leaves t ^ 3 − ldSum t`** strictly increases on every step.

  Tested before it was proved. `test_measure.py 13` covers every step from every term with at
  most 13 leaves, at every position: 66,691 steps, 42,484 of them leaf-preserving. Results:

  | measure | failures |
  |---|---|
  | `leaves` alone | 42,484 |
  | `−ldSum` alone | 9,446 |
  | `leaves³ − ldSum` | **0** |

  The log is `test_measure.log`.

## 2. Weak-normalisation certificates

Format: `Cert.lean`, real definitions; generator: `gen_wn.py`.

**Approach.** Normal forms are computed compositionally, as in `../nf_search.py`:
`nf(u b) = apply(nf u, nf b)`. `apply(U, B)` for normal `U` and `B` is the application itself
when `U` has fewer than 4 spine arguments. Otherwise it is the contractum, evaluated innermost.
Every memoised `apply` call becomes one *claim* (`⟦u⟧ ⟦b⟧ →* ⟦r⟧`):
* `triv u b r`: node `r` is `app u b`;
* `red u b r ks`: `u = X c₁ c₂ c₃ c₄`, and sub-claims `ks` (all `< k`) evaluate the contractum.
  S4 uses six sub-claims, S3 uses five.

The *store* is a trie of shared nodes. Each node carries a locally checked *tag*: `≤ 4` means
"normal, with that many spine arguments". The *tables* hold, for each size `i`, normal forms of
the `i`-leaf terms. `res[i][j][pU][pB]` names the claim for the pair `(U, B)` from tables `j` and
`i − j`.

**Pruning (the 5x saving).** A normal form with `i` leaves and `t` spine arguments can still
head a redex inside a term with at most `N` leaves only if `5 + i ≤ N + t`. Call such a normal
form *relevant*. The tables keep only relevant normal forms. They are complete up to size
`N − 5`, and only sizes `≤ N − 5` ever occur as arguments. A head `U` with fewer than four
arguments whose `U B` is irrelevant is skipped: `U B` is then normal and needs nothing. At S4,
bound 13, this gives 47k nodes, 69k claims and 40k pairs, instead of 283k, 305k and 290k.
The soundness argument is in the docstring of `TablesSound.tables_sound`. Its one non-local
ingredient is `spineLen_succ_le_leaves`: a term reducing to a normal form with `s ≤ 4` spine
arguments has at least `s + 1` leaves. Either it is that normal form, or it has a redex and so
at least 6 leaves.

**Checks.** `Cert.check = store.wf && claims.all checkClaim && tab1OK && pairsOK`. All of it is
structural recursion, so `decide +kernel` evaluates it. `#print axioms` on the stand-in
`check_ok` gives `[propext]`. Six of six mutation tests are rejected (see `feasibility.log`).

## 3. Feasibility (measured; raw numbers in `feasibility.log`)

The machine was shared at load 10–12, so the figures below are CPU seconds. Memory is the Lean
process's own peak footprint. The baseline import costs 0.74 GB.

| S4, pruned | nodes | claims | pairs | source | elaboration | + single kernel check |
|---|---|---|---|---|---|---|
| N=9 | 298 | 402 | 246 | 39 KB | 2.7 s, 0.80 GB | 3.3 s, 0.97 GB |
| N=10 | 1,035 | 1,442 | 872 | 138 KB | 5.1 s, 0.92 GB | 7.9 s, 1.61 GB |
| N=11 | 3,652 | 5,205 | 3,108 | 501 KB | 14.4 s, 1.35 GB | 25.9 s, **4.11 GB** (split into 13 theorems: 2.64 GB) |
| N=12 | 13,057 | 18,925 | 11,154 | 1.85 MB | 49.3 s, **3.03 GB** | 104 s + 64 s sys, **14.07 GB** (swapping) |

S3 has the same constants: at N=10, elaboration takes 4.8 s and 0.91 GB, and the check
7.4 s and 1.53 GB.

**Two of these runs broke the 3 GB budget.** The single-theorem checks at N=11 (4.1 GB) and
N=12 (14.1 GB) both went over it. That is how the memory wall was found. Every later run stayed
under 3 GB.

**Constants.**
* Elaboration: about 27 s of CPU per MB of source. Its memory is **cumulative per file**, at
  about 1.2 GB per MB of source; the chunk size does not change it.
* Source: about 43 bytes per entry.
* `.olean` size: about 7x the source with `noncomputable def`, and about 125x with a plain
  `def` (17.2 MB against 1.0 MB measured). The generator now emits `noncomputable def`.
* Kernel: about 1 ms and **about 200 KB per checked object** (node, claim, pair entry). The
  memory is released between declarations.

The binding constraint is therefore memory, not time. Two rules follow:
1. Split the data over files of at most 0.9 MB each, so each file peaks at about 1.9 GB.
2. Split the check into `decide +kernel` pieces of at most about 4,000 objects each, so each
   piece adds at most about 1 GB.

Pieces are reassembled by `Assemble.lean`, which is proved. The assembly was tested on the
stand-in: the claims check was cut into 4 pieces and reassembled, axioms `[propext]`.

**Projections**, from the measured constants and the exact certificate sizes. The certificate
sizes are computed by the generator's search.

| target | entries | objects | source | elaboration | kernel | total CPU | data files | check pieces | `.olean` |
|---|---|---|---|---|---|---|---|---|---|
| **S4 ≤ 13** | 157k | 198k | 6.7 MB | ~3 min | ~3.5 min | **~7 min** | 8 | ~50 | ~50 MB |
| S3 ≤ 13 | 133k | 171k | 5.7 MB | ~2.6 min | ~3 min | ~6 min | 7 | 43 | 42 MB |
| S3 ≤ 14 | 478k | 607k | 21 MB | ~9 min | ~10 min | ~20 min | 23 | 152 | 150 MB |
| **S3 ≤ 15** | 1.72M | 2.17M | 74 MB | ~33 min | ~36 min | **~70 min** | 82 | 543 | 540 MB |
| S3 ≤ 16 | 6.24M | 7.8M | 268 MB | ~2 h | ~2.2 h | ~4.2 h | 300 | ~2,000 | 2 GB |
| S3 ≤ 17 | 22.7M | 28.3M | 976 MB | ~7.3 h | ~7.9 h | **~15 h** | ~1,100 | ~7,000 | ~7 GB |

S4 at 14 cannot be certified at all. The generator's evaluation of the 14-leaf term
`X X X (X X X) X X X X X X X X` does not terminate, as `../s4/README.md` documents.

**Verdict.**
* **S4 ≤ 13: feasible.** About 7 minutes of CPU, peak under 2 GB per process once split.
* **S3 ≤ 15: realistic** at about 70 minutes, and recommended.
* **S3 ≤ 16:** possible as a long background job.
* **S3 ≤ 17: not realistic as designed.** It needs roughly a day of single-process CPU under the
  3 GB cap, about 1,100 source files and about 7 GB of oleans. The generator itself would also
  hold about 23M entries in Python.

Possible ways to reach 17 (none of them measured):
* pack records into `Nat` literals, about 64 per trie leaf. This cuts the number of `Expr`
  nodes, and with it elaboration time and memory, and lowers trie depth by 6;
* fold `triv` claims into their parents, about 40% fewer entries;
* evaluate schematically over `B`, grouped by spine class.

## 4. Modules (all under `ConjectureProofs/Combinators/Min/`)

Dependency order: `Basic → Klop → Rule → Measure → SN`. Then
`Rule + S4/Store → Cert → Sound → ClaimsSound → TablesSound`; `Cert → Assemble`;
`Cert (+ Assemble) → Data/S4, Data/S3`; and all of these feed `Main`.

### `Basic.lean` (proved)
`leaves`, `ldSum`, `spineLen`, `Normal R t`, `WN R t`, `SN R t`; `leaves_pos`, `leaves_eq_one`,
`ldSum_le : ldSum t ≤ leaves t ^ 2`.

### `Klop.lean` (proved)
```lean
def WCR (R : α → α → Prop) : Prop := ∀ a b c, R a b → R a c → ∃ d, ReflTransGen R b d ∧ ReflTransGen R c d
theorem klop (μ : α → ℕ) (hinc : ∀ a b, R a b → μ a < μ b) (hwcr : WCR R) {a n : α}
    (han : ReflTransGen R a n) (hn : ∀ u, ¬ R n u) : Acc (fun x y => R y x) a
```
Why it suffices: with `R = Step4` and `R = Step3` it is exactly the shape of the `_sn_of_wn`
targets.

### `Rule.lean` (proved)
`RStep ρ`, `ρ3`, `ρ4`, `step3_eq : Step3 = RStep ρ3`, `step4_eq`, `rt_app`, `Mono ρ`,
`root_join`, `wcr (hρ : Mono ρ) : WCR (RStep ρ)`, `mono3`, `mono4`, `wcr3 : WCR Step3`,
`wcr4 : WCR Step4`.

### `Measure.lean` (proved)
```lean
def mu3 (t : Term) : ℕ := leaves t ^ 3 - ldSum t
theorem step3_lex (h : Step3 a b) : leaves a < leaves b ∨ (leaves a = leaves b ∧ ldSum b < ldSum a)
theorem mu3_lt (h : Step3 a b) : mu3 a < mu3 b
theorem leaves_lt4 (h : Step4 a b) : leaves a < leaves b
```

### `SN.lean` (proved, final form)
```lean
theorem S4_sn_of_wn (t : Term) (h : ∃ n, Relation.ReflTransGen Step4 t n ∧ ∀ u, ¬ Step4 n u) :
    Acc (fun t' t => Step4 t t') t
theorem S3_sn_of_wn (t : Term) (h : ∃ n, Relation.ReflTransGen Step3 t n ∧ ∀ u, ¬ Step3 n u) :
    Acc (fun t' t => Step3 t t') t
```

### `Cert.lean` (definitions real, FROZEN)
`MNode`, `MStore`, `.node`, `.tag`, `.tagOf`, `.wf`, `.denote` (well-founded, proofs only),
`.spine4`; `Claim`, `Rl`, `Rl.rho`, `Cert`; and the checks `sub`, `red3`, `red4`, `red`,
`checkClaim`, `relevant`, `entryOK`, `pairBody`, `pairOK`, `allBelow`, `tab1OK`, `pairsOK`,
`check`. Tries reuse `S4.Tr` and its proved `Tr.all_get`.

### `Sound.lean` (proved)
`normal_app`, `six_le_leaves`, `spineLen_lt_leaves`,
`spineLen_succ_le_leaves`, `MStore.denote_x`, `wf_app`, `denote_app`, `spine4_sound`, and
```lean
theorem MStore.tag_sound (hs : s.wf = true) (ρ) {i : ℕ} (h : s.tag i ≤ 4) :
    spineLen (s.denote i) = s.tag i ∧ Normal (RStep ρ) (s.denote i)
```

### `ClaimsSound.lean` (2 sorry; task T1) (done; see the status note at the top)
```lean
def Cert.Sem (rl : Rl) (c : Cert) (cl : Claim) : Prop :=
  ReflTransGen (RStep rl.rho) (c.store.denote cl.u ⬝ c.store.denote cl.b) (c.store.denote cl.r)
theorem Cert.sub_spec {c : Cert} {bound k u b r : ℕ} (h : c.sub bound k u b = some r) :
    k < bound ∧ ∃ cl, c.claims.get k = some cl ∧ cl.u = u ∧ cl.b = b ∧ cl.r = r
theorem Cert.claims_sound {rl : Rl} {c : Cert} (hs : c.store.wf = true)
    (h : c.claims.all (c.checkClaim rl) = true) : ∀ k cl, c.claims.get k = some cl → Sem rl c cl
```
Why it holds: strong induction on `k`, using `Tr.all_get`.
* `triv`: `denote_app` gives reflexivity.
* `red`: `spine4_sound` turns `⟦u⟧ ⟦b⟧` into `X C₁ C₂ C₃ C₄ B`. One `RStep.root` step gives
  `ρ C₁ C₂ C₃ C₄ B`. The sub-claims, through the induction hypothesis and `rt_app`, then reduce
  it to `⟦r⟧`. For S4 the chain is `C₁C₄ ↦ R₁`, `R₁B ↦ R₂`, `C₂C₄ ↦ R₃`, `R₃B ↦ R₄`,
  `C₃R₂ ↦ R₅`, `R₅R₄ ↦ r`.

Why it suffices: `tables_sound` uses only `Sem` of the claims named by entries.

### `TablesSound.lean` (1 sorry; task T2) (done; see the status note at the top)
```lean
def Cert.Inv (rl : Rl) (c : Cert) (i : ℕ) (t : Term) : Prop :=
  ∃ n, ReflTransGen (RStep rl.rho) t n ∧ Normal (RStep rl.rho) n ∧ spineLen n ≤ 4 ∧
    (c.relevant i (spineLen n) = true →
      ∃ p r, (c.tabs.get i).bind (·.get p) = some r ∧ c.store.denote r = n ∧ c.store.tag r = spineLen n)
theorem Cert.tables_sound {rl : Rl} {c : Cert} (h : c.check rl = true) :
    ∀ i, 1 ≤ i → i ≤ c.N → ∀ t, leaves t = i → Inv rl c i t
theorem Cert.wn_of_check {rl : Rl} {c : Cert} (h : c.check rl = true) {t : Term}
    (ht : leaves t ≤ c.N) : WN (RStep rl.rho) t                      -- proved from tables_sound
```
Why it holds: the case analysis written in the docstring of `tables_sound`. It is strong
induction on `i`, with `Assemble.allBelow_of` read backwards (`allBelow` true implies every
`f k` true; prove that small converse in the same file). Why it suffices: `wn_of_check` is one
line from it.

### `Assemble.lean` (proved)
`allAux_node`, `allAux_node_of`, `pairOK_of`, `allBelow_of`, `pairsOK_of`, `check_of`. These
are the only glue the split data modules need.

### `Data/S4.lean`, `Data/S3.lean` (stand-ins at bound 7, kernel-checked; task T3 and T4) (done, both at bound 13; see the status note at the top)
The interface is frozen: `bound : ℕ`, `cert : Cert` with `cert.N = bound` by `rfl`, and
`theorem check_ok : cert.check .s4 = true` (`.s3` for S3).

### `Main.lean` (2 sorry; task T5) (done; the S3 bounds below are 13, not 15; see the status note at the top)
```lean
theorem S4_wn_of_leaves_le_data (t) (h : leaves t ≤ Data.S4.bound) : ∃ n, ReflTransGen Step4 t n ∧ ∀ u, ¬ Step4 n u  -- proved
theorem S3_wn_of_leaves_le_data (t) (h : leaves t ≤ Data.S3.bound) : …                                            -- proved
theorem S4_bound_ok : 13 ≤ Data.S4.bound      -- sorry → `by decide` after T3
theorem S3_bound_ok : 15 ≤ Data.S3.bound      -- sorry → `by decide` after T4
theorem S4_wn_of_leaves_le (t : Term) (h : leaves t ≤ 13) : ∃ n, Relation.ReflTransGen Step4 t n ∧ ∀ u, ¬ Step4 n u
theorem S3_wn_of_leaves_le (t : Term) (h : leaves t ≤ 15) : ∃ n, Relation.ReflTransGen Step3 t n ∧ ∀ u, ¬ Step3 n u
theorem S4_sn_of_leaves_le (t : Term) (h : leaves t ≤ 13) : Acc (fun t' t => Step4 t t') t
theorem S3_sn_of_leaves_le (t : Term) (h : leaves t ≤ 15) : Acc (fun t' t => Step3 t t') t
```

## 5. Data format, generator, split layout

* `gen_wn.py RULE N OUT [NS] [--no-check] [--limit=CHARS]` is the generator. It builds the
  certificate and re-checks it with a Python mirror of `Cert.check` (`pycheck`). It then writes
  one Lean module: `noncomputable def`s for named sub-tries of at most `limit` characters, plus
  `bound`, `cert` and `check_ok`. Generation is fast: 0.1 s for S4 at 13 and 15 s for S3 at 17.
* `measure.sh RULE "Ns" DIR` reproduces the feasibility table.
* `test_measure.py MAXL` is the measure test.

**Split layout (task T3 builds it; it is required from S4 N=12 upwards).**
* `Data/S4/Part<k>.lean`: `noncomputable def`s only, at most 0.9 MB each. Each part imports
  the previous one, or all parts are imported by `Data/S4/Cert.lean`.
* `Data/S4/Cert.lean`: `bound`, `cert`.
* `Data/S4/Check<m>.lean`: pieces of at most 4,000 objects each, every one a `decide +kernel`
  of one of these forms:
  * `Tr.allAux P d b w = true`, where `d` is a named sub-trie of the store (`P` = the `wf`
    predicate) or of the claims (`P = cert.checkClaim .s4`);
  * `Tr.allAux (cert.pairBody i tk ti rij) d b w = true`, where `d` is a sub-trie of table `j`.
* `Data/S4.lean`: assembles the pieces with `allAux_node_of` up the named skeleton. The
  side conditions of `pairOK_of` (`cert.tabs.get j = some tⱼ`, …) are cheap
  `decide +kernel` / `rfl` lookups. Then `pairsOK_of` and `check_of` give `check_ok`.

The generator knows each sub-trie's `(base, w)`. The root is `(0, 1)`; children of `(b, w)` are
at `(b, 2w)` and `(b + w, 2w)`. The skeleton is emitted bottom-up.

Build one module at a time:
`lake build ConjectureProofs.Combinators.Min.Data.S4`, or the parts one by one if lake
schedules parts in parallel beyond 3 GB.

## 6. Tasks for implementers

Statements are frozen in `Cert.lean`, `Sound.lean`, `Assemble.lean` and the statement lines of
`ClaimsSound.lean`, `TablesSound.lean` and `Main.lean`.

| task | parallel group | write surface (sole owner) | depends on | size | verification |
|---|---|---|---|---|---|
| T1 claims soundness | A | `Min/ClaimsSound.lean` | frozen `Cert`, `Sound` | 120–180 lines | `lake env lean` the file, 0 sorry; `#print axioms Cert.claims_sound` |
| T2 tables soundness | A | `Min/TablesSound.lean` | statement of `claims_sound` only | 200–300 lines | 0 sorry; axioms |
| T3 split generator + S4 data at 13 | A | `min-design/gen_split.py` (new), `Min/Data/S4.lean`, `Min/Data/S4/**` | frozen `Cert`, `Assemble` | ~300 lines of Python; ~8 min build | validate the generator at S4 N=11 and 12 (every process ≤ 3 GB), then build 13; `#print axioms Data.S4.check_ok` = `[propext]` |
| T4 S3 data at 15 | B (after T3) | `Min/Data/S3.lean`, `Min/Data/S3/**` | T3's generator | about 70 min CPU build, as a background job | as T3 |
| T5 final glue | C (after T1–T4) | `Min/Main.lean` | all | 2 lines | `S4_bound_ok` / `S3_bound_ok` by `decide`; `lake build ConjectureProofs.Combinators.Min.Main`; `#print axioms` on the four targets shows only the standard three |
| T6 (optional) packed encoding | any | `min-design/packed/**` and scratch | — | experiment | measure against `feasibility.log`; decide whether S3 16 or 17 becomes reasonable |

T1, T2 and T3 are independent: three writers on three disjoint surfaces. T3 and T4 share the
single Lean slot (machine memory), so they run one after the other. T1 and T2 together are
about 2 to 3 Lean-hours of proof work.

## 7. Risks

1. **Kernel and elaborator memory** is the binding constraint. A piece or data file sized
   wrongly swaps: at N=12 one theorem reached 14 GB. Mitigation: the hard per-file and
   per-piece limits in section 5, and validation at N=11 and N=12 before running 13.
2. `tables_sound` is the one intricate proof: the pruning case analysis. The argument is fully
   written in its docstring, and it was mirrored by `pycheck` on every generated certificate.
3. The S3 bound is lowered from 17 to 15 (or 16) (built at 13; see the status note at the top). This is a statement change the caller must
   accept, or fund the packed-encoding experiment (T6) first.
