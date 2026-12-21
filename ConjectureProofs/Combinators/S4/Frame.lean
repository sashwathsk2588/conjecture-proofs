import ConjectureProofs.Combinators.S4.Data.Store

/-!
# S4: the named terms, as `Term`-valued functions

Everything here is read off the shared store `Data.G` through `Store.denote`, so the lemma files
can relate certificates (statements about node ids) to these functions by instance equalities.

Registers. A frame is `F(v1, …, v27) v28` (`PROOF.md` §2). `F r` is the frame whose register `i`
is `r i` for `1 ≤ i ≤ 28`; other values of `r` are ignored. Variables `1, 2, 3` (the `a, b, c` of
`U a b c`) are always read as `X`.
-/

namespace SoleCombinator.S4
open Term Data

/-- Every variable read as `X`. -/
def σX : ℕ → Term := fun _ => X

/-- Valuation of the skeleton: `v_i ↦ r i` (variables `100 + i`). -/
def fv (r : ℕ → Term) : ℕ → Term := fun k => if 101 ≤ k ∧ k ≤ 128 then r (k - 100) else X

/-- The frame with registers `r 1, …, r 28`. -/
def F (r : ℕ → Term) : Term := G.denote (fv r) idFRAME

/-- Valuation of the wrapper: `HOLE ↦ h` (variable 600), `E_vi ↦ e i` (variables `600 + i`). -/
def wv (h : Term) (e : ℕ → Term) : ℕ → Term :=
  fun k => if k = 600 then h else if 602 ≤ k ∧ k ≤ 616 then e (k - 600) else X

/-- The wrapper `W(h; e2, e3, e4, …, e16)`. -/
def W (h : Term) (e : ℕ → Term) : Term := G.denote (wv h e) idWP

/-- Valuation of the pattern variables: `z_j ↦ z j` (variables `400 + j`). -/
def zv (z : ℕ → Term) : ℕ → Term := fun k => if 401 ≤ k ∧ k ≤ 424 then z (k - 400) else X

/-- `Σθ`, for `θ = z`. -/
def Sig (z : ℕ → Term) : Term := G.denote (zv z) idSIG

/-- `Σ.v27 θ`. Depends on `z 1, …, z 23` only (`LemmaT.sig27` certificate). -/
def sig27 (z : ℕ → Term) : Term := G.denote (zv z) idSIG27

/-- `NP θ`. -/
def NP (z : ℕ → Term) : Term := G.denote (zv z) idNP

/-- The closed registers `c1, …, c26` of `Σ`. -/
def c (i : ℕ) : Term := G.denote σX (idCTab i)

/-- Registers of the frame `Fr θ` reached by Lemma T. -/
def frT (z : ℕ → Term) (i : ℕ) : Term := G.denote (zv z) (idFRTTab i)

/-- Wrapper parameters of `Fr.v1`. -/
def frW (z : ℕ → Term) (i : ℕ) : Term := G.denote (zv z) (idFRWTab i)

/-- `θ'θ`: the new history substitution, on `z1..z23`. -/
def thP (z : ℕ → Term) : ℕ → Term := fun j => G.denote (zv z) (idTHPTab j)

/-- `θ6`, the substitution with `E6 = Σθ6` (Lemma B). -/
def z6 : ℕ → Term := fun j => G.denote σX (idTH6Tab j)

/-- `nest6 = NP θ6`. -/
def nest6 : Term := NP z6

/-- The bottom of the top three wrapper levels of `nest6`. -/
def nest3 : Term := G.denote σX idNEST3

/-- Parameters `p4, p5, p6` of the three top levels of `nest6`; `e4..e9 = c4..c9`. -/
def pe (k i : ℕ) : Term := if 4 ≤ i ∧ i ≤ 9 then c i else G.denote σX (idPETab k i)

/-- Bank 2 (`v17..v25`) is a copy of bank 1 (`v2, v3, v10..v16`). -/
def bank (i : ℕ) : ℕ := [2, 3, 10, 11, 12, 13, 14, 15, 16].getD (i - 17) 0

/-- `R*`, registers `1..26` of the frame Lemma C starts from. -/
def Rstar (i : ℕ) : Term :=
  if i = 1 then nest3
  else if 4 ≤ i ∧ i ≤ 9 then c i
  else if 17 ≤ i ∧ i ≤ 25 then pe 5 (bank i)
  else if i = 26 then pe 6 15
  else pe 4 i

/-- Register map of one unit (Lemma U): a bank shift. -/
def shift (r : ℕ → Term) (x : Term) (y : ℕ → Term) (b' : Term) : ℕ → Term := fun i =>
  if i = 1 then x
  else if 4 ≤ i ∧ i ≤ 9 then r i
  else if i ≤ 16 then y i
  else if i ≤ 25 then r (bank i)
  else if i = 26 then r 24
  else if i = 27 then r 27
  else b'

/-! Rewriting lemmas. Bridge proofs must rewrite `fv`/`wv`/`zv` away before any `rfl`: a goal
`fv r k = G.denote σ i` makes the kernel unfold `Store.denote` (a well-founded definition with a
greater definitional height than `fv`), which does not terminate in practice. After the rewrite,
`rfl` compares `G.denote σ (idTab i)` with `G.denote σ n` argument-wise and is instant. -/

theorem fv_of {r : ℕ → Term} {k : ℕ} (h1 : 101 ≤ k) (h2 : k ≤ 128) : fv r k = r (k - 100) := by
  simp [fv, h1, h2]

theorem wv_hole {h : Term} {e : ℕ → Term} : wv h e 600 = h := by simp [wv]

theorem wv_of {h : Term} {e : ℕ → Term} {k : ℕ} (h1 : 602 ≤ k) (h2 : k ≤ 616) :
    wv h e k = e (k - 600) := by
  simp [wv, h1, h2, show k ≠ 600 by omega]

theorem zv_of {z : ℕ → Term} {k : ℕ} (h1 : 401 ≤ k) (h2 : k ≤ 424) : zv z k = z (k - 400) := by
  simp [zv, h1, h2]

/-- `F` reads registers `1..28` only. -/
theorem F_congr {r r' : ℕ → Term} (h : ∀ i, 1 ≤ i → i ≤ 28 → r i = r' i) : F r = F r' := by
  unfold F
  congr 1
  funext k
  unfold fv
  split
  · exact h _ (by omega) (by omega)
  · rfl

/-- `W` reads parameters `2..16` only. -/
theorem W_congr {h : Term} {e e' : ℕ → Term} (he : ∀ i, 2 ≤ i → i ≤ 16 → e i = e' i) :
    W h e = W h e' := by
  unfold W
  congr 1
  funext k
  unfold wv
  split
  · rfl
  · split
    · exact he _ (by omega) (by omega)
    · rfl

end SoleCombinator.S4
