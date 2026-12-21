# S4 non-termination in Lean: design (2026-12-21)

Status: **design ready.** The skeleton compiles. All four finite lemmas (U, T, C, B) replay **on the real
data, kernel-checked by `decide +kernel`, in 0.3 s to 23 s each**. The invariant argument and the
final glue are **proved** from the lemma statements. 15 `sorry`s remain. Each is either a short
soundness lemma or a bridge proof. One bridge proof (`trans_step`) is already written in full, as
the template for the others.

## 1. The idea in one paragraph

Terms are shared. A *store* is a binary trie from node ids to nodes (`X`, `var k`, `app f a`, with
children before parents). A *certificate* is a list of *claims*. Each claim relates two node ids
(`rt` = `→*`, `tg` = `→⁺`, `ctx` = `→⁺ C[·]`) and is justified by one local rule from claims with
smaller indices. The kernel checks every claim locally, using a few trie lookups. A soundness
theorem then turns a checked claim into a statement about the denoted `Term`s under **every**
valuation of the variables. That is how a schematic lemma lifts to all instances.

Sharing is exploited because a claim about node `i` is a fact about every occurrence of `⟦i⟧`.
This is not a trusted normal-form cache. Each reuse is the reuse of a proved lemma.

A second, smaller certificate kind (`InstEq`) proves that a node is the instance of a pattern
node under a substitution. It also proves "variables of `p` ⊆ V" as a by-product. The proof's
structural facts (`E6 = Σθ6`, `Fr.v27 = Σ.v27 θ'`, `vars(NP) ⊆ V27`, the nest shape, …) all go
through it.

## 2. Feasibility measurement (real data, this machine)

The generator is `gen_all.py`. It reads `../proof/unit_data.json` and `../fresh/sigma_data.json`
as data, builds one shared store of **21 378 nodes**, and replays each lemma with the referee's
digit semantics (`../audit/engine.py`, `next_digit`). `nf` is computed innermost on the immutable
store. The final frame of every run equals the referee engine's result (cross-check
`xcheck_final_equal: true` in `gen_cert.py`). The Python mirror of both Lean checkers re-checks
every certificate before it is written. Generation takes 0.1 s.

| lemma | digits | root steps (engine graph steps) | reduction claims | instance-eq claims | kernel: `red_ok` | `lake build` of the module |
|---|---|---|---|---|---|---|
| U | 22 | 50 (50) | 190 | 317 | 0.26 s | 5.8 s |
| T | 112 | 264 (279) | 1 041 | 8 247 (incl. closedness) | 1.7 s | 40 s |
| C | 66 | 150 (150) | 572 | 3 831 | 1.0 s | 26 s |
| B | 2 + 1308 | 2 915 (3 177) | 11 551 | 5 337 | 22.6 s | 70 s |
| store `G` | | | | | `G_wf`: 1.0 s | 14–19 s |

Notes on the table:
* All checks are kernel-checked with `decide +kernel`. There is no `native_decide`, no
  `implemented_by` and no extra axioms. `#print axioms CertB.red_ok` gives `[propext]`.
* The data modules build in parallel, so a clean build of the S4 tree takes about 1.5 minutes
  of wall time.
* The remaining module time is elaboration of the large literals and the Σ-sized
  instance-equality checks, which take about 5 s each.

Mutation tests on the T certificate were run as Lean files in the scratch directory. Each
mutation is rejected by `decide`:
* a root claim's target changed;
* a `sub` path bit flipped;
* the two premises of a `cong` swapped.

Changing a child of a store node that no claim inspects is *accepted*. That is correct: the
certificate is then valid for a different Σ. The link to the real Σ is the definition
`Sig z := G.denote (zv z) idSIG` on the same store.

**Conclusion: feasible, with large margin.** The kernel cost is linear in the number of claims,
at about 2 ms per claim including O(log n) trie lookups. The largest lemma, B, needs 11.5k
claims.

Two representation decisions were forced by measurement:
1. Big literals must be split into 32 sub-trie definitions (`G_0 … G_31`). One 21k-leaf literal
   hits `maxRecDepth` during elaboration.
2. Data files set `maxRecDepth 100000` and `maxHeartbeats 0`. These are options, not axioms.

## 3. Modules

All files are under `ConjectureProofs/Combinators/S4/`. The namespace is `SoleCombinator.S4`,
except `Main.lean`.

Dependency order: `Basics → Store → {Claims, InstEq} → Data.Store → Data.Cert{U,T,C,B} → Frame →
Lemma{U,T,C,B} → Invariant → Main`. (`Frame` needs only `Data.Store`.)

### 3.1 `Basics.lean` (proved, 0 sorry)
* `def Reach4 (s t : Term) : Prop := ∃ t', Relation.TransGen Step4 s t' ∧ Sub t t'`. This is
  `s →⁺ C[t]`. `Sub` is reused from `S3.lean`.
* Proved:
  * `rt_appL`, `rt_appR`, `rt_app` (congruence of `→*`);
  * `lift_sub4`, `lift_sub4_tg` (Lemma L);
  * `Reach4.of_tg_sub`, `Reach4.rt_right`, `Reach4.rt_left`, `Reach4.trans`, `Reach4.of_tg`.
* Why they suffice: they are exactly the composition rules the claim checker and the invariant
  use.

### 3.2 `Store.lean` (definitions real; 4 sorry)
* `inductive Node | x | var (k) | app (f a)`.
* `inductive Tr α | nil | leaf a | node l r`.
* `Tr.get` and `Tr.all`: structural, so the kernel can evaluate them.
* `Store := Tr Node`.
* `Store.node`, `Store.wf` (children before parents), `Store.follow` (a path).
* `Store.denote (s) (σ : ℕ → Term) (i) : Term`. Well-founded on `i`, and used only in proofs.
* `Store.termEq`: a node equals a literal `Term`, with variables 1–3 read as `X`.

Statements:

```lean
theorem Tr.all_get {t : Tr α} {p} (h : t.all p = true) {i a} (hi : t.get i = some a) : p i a = true
theorem denote_x   (h : s.node i = .x) : s.denote σ i = X                                   -- proved
theorem denote_var (h : s.node i = .var k) : s.denote σ i = σ k                             -- proved
theorem denote_app (hs : s.wf = true) (h : s.node i = .app f a) : s.denote σ i = s.denote σ f ⬝ s.denote σ a
theorem follow_sub (hs : s.wf = true) (h : s.follow i p = some j) : Sub (s.denote σ j) (s.denote σ i)
theorem termEq_sound (hs : s.wf = true) (hσ : ∀ k, 1 ≤ k → k ≤ 3 → σ k = X) (h : s.termEq i t = true) : s.denote σ i = t
```

Why each holds:
* `all_get`: induction on the trie with `allAux p t base w` and the invariant "entry at key
  `j` ↦ index `base + w·j`".
* `denote_app`: unfold `denote`. `wf` together with `all_get` gives `f < i` and `a < i`.
* `follow_sub`: induction on the path, using `denote_app`.
* `termEq_sound`: induction on `t`.

Why they suffice: they are the only facts the two soundness theorems need about the store.

### 3.3 `Claims.lean` (definitions real; 1 sorry)
* `Rel := rt | tg | ctx`, with composition `Rel.comp`: `ctx` absorbs everything, then `tg`,
  then `rt`.
* `Rule`:
  * `refl`;
  * `root` (twelve lookups: `src = X x y z w v`, `dst = z (x w v) (y w v)`);
  * `cong c₁ c₂` (premises `rt` or `tg`, conclusion `rt`);
  * `trans c₁ c₂` (relation `comp`);
  * `sub c p` (premise `tg` or `ctx`, `dst` at path `p` in the premise's target, conclusion
    `ctx`).
* `Cert := ⟨store, claims : Tr Claim⟩`.
* `Cert.checkClaim` checks one claim. Every referenced claim index must be strictly smaller.
* `Cert.ok c := c.claims.all c.checkClaim`.
* `Cert.asserts`.
* `Cert.Holds s σ cl`:
  * `rt` gives `ReflTransGen Step4`;
  * `tg` gives `TransGen Step4`;
  * `ctx` gives `Reach4`.

```lean
theorem Cert.sound {c : Cert} (hs : c.store.wf = true) (h : c.ok = true) {k cl}
    (hk : c.claims.get k = some cl) (σ : ℕ → Term) : Holds c.store σ cl          -- sorry
theorem Cert.sound_asserts (hs) (h) (ha : c.asserts k rel src dst = true) (σ) :
    Holds c.store σ ⟨rel, src, dst, .refl⟩                                         -- proved from `sound`
```

Why `sound` is true: strong induction on `k`, one case per rule.
* `root` is `Step4.root` after twelve uses of `denote_app`.
* `cong` is `rt_app`.
* `trans` covers the nine `comp` cases. Each is a lemma of `Basics` or Mathlib's
  `TransGen` / `ReflTransGen`.
* `sub` is `follow_sub` plus `Sub.trans`.

Why it suffices: the lemma files need exactly the top claim, read through `sound_asserts`.

### 3.4 `InstEq.lean` (definitions real; 1 sorry)
* `IRule := var | x | app c₁ c₂`.
* `IClaim := ⟨p, t, rule⟩`.
* `ICert := ⟨θ : List (ℕ × ℕ), claims⟩`.
* `ICert.ok s c`, `ICert.asserts`.
* `Agrees s θ σ ρ := ∀ k v, (k, v) ∈ θ → ρ k = s.denote σ v`.

```lean
theorem ICert.sound (hs : s.wf = true) (h : c.ok s = true) (ha : c.asserts k p t = true)
    (hρ : Agrees s c.θ σ ρ) : s.denote σ t = s.denote ρ p                          -- sorry
```

Why it is true: strong induction on the claim index. In the `var` case, `lookup θ j = some v`
gives `(j, v) ∈ θ`, so `ρ j = ⟦v⟧σ = ⟦t⟧σ`. A pattern variable outside `θ` fails the check, so
`p = t` with an identity `θ` on `V` proves that `⟦p⟧` depends only on `V`.

### 3.5 `Data/Store.lean`, `Data/Cert{U,T,C,B}.lean` (generated; proved by `decide +kernel`)
* `G : Store` (21 378 nodes).
* `G_wf : G.wf = true`.
* The ids `idFRAME`, `idWP`, `idSIG`, `idSIG27`, `idNP`, `idNEST3..6`, `idFR`, `idUABC`,
  `idE6`, … and the tables `idCTab`, `idFRTTab`, `idFRWTab`, `idTHPTab`, `idTH6Tab`, `idRSTab`,
  `idPETab`.

Each `CertL` file contains:
* `claims`, `red : Cert := ⟨G, claims⟩`, `red_ok`, `red_top : red.asserts k .ctx start final`;
* instance-equality certificates `ie_<name>` with `ie_<name>_ok` and `ie_<name>_top`:
  * U: `start`, `wrap`, `final`;
  * T: `fr`, `w1`, `v27`, `np`, `npvars`, plus `closed` (c1..c26 and R* depend only on a, b, c),
    with one `ie_closed_<id>` per root;
  * C: `start`, `end`;
  * B: `e6`, `nest6`, `lvl6`, `lvl5`, `lvl4`.

Variable numbering, frozen:

| variables | numbers |
|---|---|
| a, b, c | 1, 2, 3 |
| v_i | 100 + i |
| y_i | 200 + i |
| w_i | 300 + i |
| z_j | 400 + j |
| q | 500 |
| HOLE | 600 |
| E_v_i | 600 + i |

### 3.6 `Frame.lean` (proved, 0 sorry)
The named terms as `Term`-valued functions read off `G`:
* `σX`, `fv`, `F r` (the frame with registers `r 1..r 28`);
* `wv`, `W h e` (the wrapper);
* `zv`, `Sig z` (= Σθ), `sig27`, `NP`;
* `c i`, `frT z i`, `frW z i`, `thP z` (= θ'θ), `z6` (= θ6), `nest6 := NP z6`, `nest3`, `pe k i`;
* `bank`, `Rstar`, `shift` (the unit's register map).

It also has the lemmas `F_congr`, `W_congr`, `fv_of`, `wv_hole`, `wv_of` and `zv_of`.

### 3.7 Lemma files (Term-level statements; bridge proofs)

```lean
-- LemmaU.lean (1 sorry)
theorem unit_step (r : ℕ → Term) (x : Term) (y : ℕ → Term)
    (h1 : r 1 = W x (fun i => if 4 ≤ i ∧ i ≤ 9 then r i else y i)) :
    ∃ b', Reach4 (F r) (F (shift r x y b'))
-- LemmaT.lean (trans_step PROVED; 5 sorry)
theorem trans_step (z : ℕ → Term) : Reach4 (Sig z) (F (frT z))
theorem frT_const (z) {i} (h4 : 4 ≤ i) (h9 : i ≤ 9) : frT z i = c i
theorem frT_one (z) : frT z 1 = W (NP z) (fun i => if 4 ≤ i ∧ i ≤ 9 then c i else frW z i)
theorem frT_27 (z) : frT z 27 = sig27 (thP z)
theorem NP_thP (z) : NP (thP z) = frT z 1
theorem NP_congr {z z'} (h : ∀ j, 1 ≤ j → j ≤ 23 → z j = z' j) : NP z = NP z'
-- LemmaC.lean (1 sorry)
theorem close_step (z : ℕ → Term) (q : Term) :
    Reach4 (F (fun i => if i ≤ 26 then Rstar i else if i = 27 then sig27 z else q))
      (Sig (Function.update z 24 q))
-- LemmaB.lean (2 sorry)
def UXXX : Term := X ⬝ X ⬝ (X ⬝ X ⬝ X) ⬝ (X ⬝ (X ⬝ X ⬝ X) ⬝ X) ⬝ (X ⬝ X ⬝ X ⬝ (X ⬝ (X ⬝ X ⬝ X) ⬝ X) ⬝ (X ⬝ (X ⬝ X ⬝ X) ⬝ X)) ⬝ X ⬝ X ⬝ X
theorem base_step : Reach4 UXXX (Sig z6)
theorem nest6_eq : nest6 = W (W (W nest3 (pe 4)) (pe 5)) (pe 6)
```

Why each is true, and why it suffices:

**U.** The certificate is a schematic run of the 22-digit unit, with y_i and w_i as variables.
It is instantiated with `σ(200+i) = y i` (`σ 201 = x`), `σ(300+i) = r i`, and `σ ≤ 3 = X`.
* `ie_start` and `ie_wrap` turn the start node into `F r`. This uses `h1`, the hypothesis that
  the wrapper's e4..e9 are the frame's own v4..v9.
* `ie_final` turns the final node into `F (shift …)`, with `b' := ⟦θ_final(128)⟧σ`.

`shift` is exactly the bank shift that U* needs.

**T.** The certificate is schematic in z1..z24, with `σ = zv z`.
* `frT_const`: the register nodes are the very nodes `c4..c9`, which are closed (`ie_closed`).
* `frT_one`: `ie_w1`.
* `frT_27`: `ie_v27`. Its θ' has domain z1..z23, so it also proves `vars(Σ.v27) ⊆ V27`.
* `NP_thP`: `ie_np`.
* `NP_congr`: `ie_npvars`.

These are exactly parts 1–4 of `PROOF.md` Lemma T.

**C.** Use `σ = zv z` with `σ 500 = q`.
* `ie_start` turns the start node into `F (R*, Σ.v27, q)`. `R*` comes from the closed nodes
  through `ie_closed`, and the node ids coincide with the `pe`/`nest3` ids, checked by
  `decide`.
* `ie_end` shows that the end node is `Σ[z24 := q]` with z1..z23 kept.

**B.** Use `σ = σX`.
* `termEq` matches the start node with `UXXX`.
* The claims `nf(U a b)`, `cong` with `c`, and the 1308 digits give `Reach4`.
* `ie_e6` gives `Sig z6`.
* `ie_nest6`, `ie_lvl6`, `ie_lvl5` and `ie_lvl4` give the nest shape, with e4..e9 = c4..c9
  checked by the θ entries `604..609 ↦ idC i`.

### 3.8 `Invariant.lean` (proved, 0 sorry, modulo the lemma statements)
* `inductive NestOK`:
  * `base : NestOK nest6`;
  * `wrap (e) (he : ∀ i, 4 ≤ i → i ≤ 9 → e i = c i) : NestOK x → NestOK (W x e)`.
* `finalRegs r27 b' i` = `R* i` for `i ≤ 26`, `r27` for `i = 27`, and `b'` otherwise.
* `theorem unitStar (hx : NestOK x) : ∀ r, r 1 = x → (∀ i, 4 ≤ i → i ≤ 9 → r i = c i) → ∃ b', Reach4 (F r) (F (finalRegs (r 27) b'))`.
  This is Corollary U\*, by induction on `NestOK`:
  * the `wrap` case is one `unit_step`;
  * the `base` case is three `unit_step`s plus a 28-case register computation (`interval_cases`
    and `simp_all`).
* `def Inv t := ∃ z, t = Sig z ∧ NestOK (NP z)`.
* `theorem inv_step : Inv t → ∃ t', Reach4 t t' ∧ Inv t'`. The steps are T, then U\*, then C.
  The new witness is `update (thP z) 24 b'`, and `NP_congr` and `NP_thP` carry `NestOK`
  across.
* `theorem inv_base : ∃ t, Reach4 UXXX t ∧ Inv t`.
* `Good`, `good_step`, `no_acc_aux`, `theorem not_acc_UXXX : ¬ Acc (fun t' t => Step4 t t') UXXX`.
  This is S3's argument.

### 3.9 `Main.lean` (proved, 0 sorry, modulo the above)
The frozen block is verbatim. Between the four definitions and the three theorems there is one
extra lemma, `U_XXX_eq : U ⬝ X ⬝ X ⬝ X = S4.UXXX := rfl`. The three proofs are:
* `S4_not_acc`: by `rw [U_XXX_eq]` and `not_acc_UXXX`;
* `S4_infinite_reduction`: S3's choice argument, verbatim;
* `S4_not_terminating`: from `S4_infinite_reduction`.

**Name clashes: none.** `P`, `N`, `V`, `U` and `S4_*` are new in `SoleCombinator`. The S4
internals live in `SoleCombinator.S4`, so `S4.no_acc_aux` does not clash with S3's
`no_acc_aux`.

## 4. Kernel traps (read before writing a bridge proof)

1. **Never let the kernel unfold `Store.denote`.** A goal such as `fv r k = G.denote σ n` closed
   by `rfl` makes the kernel unfold `denote`. That is the well-founded definition with greater
   definitional height, and it hits a kernel deterministic timeout (measured: 53 s, then
   failure).
   * Fix: rewrite `fv`/`wv`/`zv` away first with `fv_of`, `wv_of`, `wv_hole` or `zv_of`.
   * After that, `rfl` compares `G.denote σ (idTab i)` with `G.denote σ n` argument by argument,
     which is instant. See `trans_step`.
2. **Pass certificates explicitly**, for example `Cert.sound_asserts (c := CertT.red) …` and
   `ICert.sound (s := G) (c := CertT.ie_fr) …`. Otherwise the elaborator unifies against the
   huge literals and hits `maxRecDepth`.
3. **Node-shape facts** such as `G.node 15 = .var 2` are `by decide +kernel`, which is instant.

## 5. Certificate generation

`gen_all.py` (uses `gen_cert.py`'s store, claims and emitter) is the generator of record.
`gen_cert.py LEMMA` is the per-lemma feasibility tool. It has its own store, and with
`--no-xcheck` absent it cross-checks the final frame against `../audit/engine.py`.

Procedure: `python3 gen_all.py`, which writes `S4/Data/*.lean`. Every assertion of
`../audit/audit.py` is reproduced as a Python `assert` before anything is written:
* Lemma U's register map;
* T1–T4;
* `E6 = Σθ6`;
* the nest depth and e4..e9 at three levels;
* `C` ends at `Σ[r := q]`.

Format:
* A trie literal uses `node`/`leaf`/`nil`, least-significant bit first, and is split into
  2^5 = 32 sub-tries (`G_r` holds ids ≡ r mod 32). Claim tries over 4000 entries are split
  into 16.
* `Claim.mk Rel.r src dst Rule.…`.
* `IClaim.mk p t IRule.…`.

The data files carry `decide +kernel` theorems only. They contain no hand-written proof.

## 6. Task breakdown

Every task owns the files listed and nothing else. Every statement is frozen: an implementer may
add private helper lemmas in its own file, but may not change a statement. **Group A tasks are
mutually independent and can run in parallel**, because each uses the other tasks' statements as
black boxes.

| task | files (sole writer) | must prove | depends on | size |
|---|---|---|---|---|
| A1 Store lemmas | `S4/Store.lean` | `Tr.all_get`, `denote_app`, `follow_sub`, `termEq_sound` | – | S (≈80 lines) |
| A2 Claim soundness | `S4/Claims.lean` | `Cert.sound` (strong induction, 5 rules, 9 `comp` cases) | A1 statements | M (≈150) |
| A3 InstEq soundness | `S4/InstEq.lean` | `ICert.sound` (+ `lookup_mem`) | A1 statements | S (≈60) |
| A4 Lemma U bridge | `S4/LemmaU.lean` | `unit_step` (piecewise σ; `ie_start`, `ie_wrap`, `ie_final`) | A1–A3 statements | M (≈120) |
| A5 Lemma T bridge | `S4/LemmaT.lean` | `frT_const`, `frT_one`, `frT_27`, `NP_thP`, `NP_congr` (template: `trans_step`) | A1–A3 statements | M (≈150) |
| A6 Lemma C bridge | `S4/LemmaC.lean` | `close_step` (needs `CertT.ie_closed_*` for R*) | A1–A3 statements | M (≈120) |
| A7 Lemma B bridge | `S4/LemmaB.lean` | `base_step` (`termEq` + `decide`), `nest6_eq` (four `ie`s) | A1–A3 statements | M (≈120) |
| G Data (on demand) | `lean-design/gen_*.py`, `S4/Data/*` | regenerate if a bridge needs another id or certificate; keep every `decide` green | – | S each |
| I Integration (after A1–A7) | `ConjectureProofs.lean` (add `import …S4.Main`), `Combinators/Check.lean` (S4 acceptance statements and axiom check) | full `lake build`; `#print axioms SoleCombinator.S4_not_terminating` = `[propext, Classical.choice, Quot.sound]`; grep for no `sorry`/`native_decide`/`axiom` | A1–A7 | S |

Lanes A4–A7 only *read* `S4/Data/*`. If one of them needs new data, it goes through task G,
which is serial for that file. Task I writes files outside `S4/` and `lean-design/`, so it needs
the owner's go-ahead. It is out of this brief's write scope.

## 7. Risks

1. **Bridge-proof ergonomics** (largest). The 28–31-entry `Agrees` obligations and the
   kernel-unfolding trap of §4. This is mitigated: the full `trans_step` bridge is written and
   checks in about 3 s.
2. **Build time.** About 2.5 minutes of CPU for the data modules, 1.5 minutes wall in parallel.
   That is acceptable. Lemma B's 22.6 s `decide` is the single largest run.
3. **Soundness proofs** (`Cert.sound`, `ICert.sound`). These are routine inductions. Their
   statements were checked against every rule; the "why true" paragraphs are above.

## 8. Standards compliance
* No `native_decide`, `axiom`, `unsafe` or `implemented_by` anywhere.
* The data files use `set_option maxRecDepth 100000` and `set_option maxHeartbeats 0`. These
  are options, not trust.
* `#print axioms` on the data theorems gives `[propext]`.
* The frozen statements are unchanged.
