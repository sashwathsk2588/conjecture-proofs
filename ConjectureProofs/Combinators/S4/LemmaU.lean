import ConjectureProofs.Combinators.S4.Frame
import ConjectureProofs.Combinators.S4.Claims
import ConjectureProofs.Combinators.S4.InstEq
import ConjectureProofs.Combinators.S4.Data.CertU

/-!
# Lemma U (one unit, 22 digits)

`F(W(y1; y2, y3, w4..w9, y10..y16), w2, …, w27) w28 →⁺ C[F(y1, y2, y3, w4..w9, y10..y16,
w2, w3, w10..w16, w24, w27) b']`, for all terms. Certificate: `Data.CertU` (190 reduction claims,
317 instance-equality claims; kernel-checked).

Proof plan (task L-U). Put `σ k := X` for `k ≤ 3`, `σ (200 + i) := if i = 1 then x else y i`,
`σ (300 + i) := r i`. Then
* `Cert.sound_asserts G_wf red_ok red_top σ : Reach4 ⟦start⟧σ ⟦final⟧σ`;
* `ie_start`, `ie_wrap` and `h1` give `⟦start⟧σ = F r`;
* `ie_final` gives `⟦final⟧σ = F (shift r x y b')` with `b' := ⟦θ_final 128⟧σ`.
-/

namespace SoleCombinator.S4
open Term Data

/-- The valuation of the certificate: `σ 201 = x`, `σ (200+i) = y i`, `σ (300+i) = r i`. -/
private def σU (r : ℕ → Term) (x : Term) (y : ℕ → Term) : ℕ → Term := fun k =>
  if k = 201 then x else if 202 ≤ k ∧ k ≤ 216 then y (k - 200)
  else if 301 ≤ k ∧ k ≤ 328 then r (k - 300) else X

/-- Wrapper parameters of `h1`. -/
private def eU (r y : ℕ → Term) : ℕ → Term := fun i => if 4 ≤ i ∧ i ≤ 9 then r i else y i

private theorem σU_y (r x y) {k : ℕ} (h1 : 202 ≤ k) (h2 : k ≤ 216) : σU r x y k = y (k - 200) := by
  unfold σU
  rw [if_neg (by omega), if_pos (by omega)]

private theorem σU_w (r x y) {k : ℕ} (h1 : 301 ≤ k) (h2 : k ≤ 328) : σU r x y k = r (k - 300) := by
  unfold σU
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]

private theorem nodes_w : ∀ j < 27, G.node (3886 + j) = .var (302 + j) := by decide +kernel
private theorem nodes_y : ∀ j < 7, G.node (3879 + j) = .var (210 + j) := by decide +kernel

private theorem uA1 (r x y) : G.denote (σU r x y) 1 = X := by
  rw [Store.denote_var (show G.node 1 = .var 1 by decide +kernel)]; simp [σU]
private theorem uA2 (r x y) : G.denote (σU r x y) 15 = X := by
  rw [Store.denote_var (show G.node 15 = .var 2 by decide +kernel)]; simp [σU]
private theorem uA3 (r x y) : G.denote (σU r x y) 21 = X := by
  rw [Store.denote_var (show G.node 21 = .var 3 by decide +kernel)]; simp [σU]

private theorem uDx (r x y) : G.denote (σU r x y) 3876 = x := by
  rw [Store.denote_var (show G.node 3876 = .var 201 by decide +kernel)]; simp [σU]

private theorem uDy23 (r x y) {i : ℕ} (h : 2 ≤ i ∧ i ≤ 3) :
    G.denote (σU r x y) (i + 3875) = y i := by
  have h3 : i = 2 ∨ i = 3 := by omega
  rcases h3 with rfl | rfl
  · rw [Store.denote_var (show G.node (2 + 3875) = .var 202 by decide +kernel)]
    rw [σU_y r x y (by omega) (by omega)]
  · rw [Store.denote_var (show G.node (3 + 3875) = .var 203 by decide +kernel)]
    rw [σU_y r x y (by omega) (by omega)]

private theorem uDy10 (r x y) {i : ℕ} (h : 10 ≤ i ∧ i ≤ 16) :
    G.denote (σU r x y) (i + 3869) = y i := by
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < 7 ∧ i = 10 + j := ⟨i - 10, by omega, by omega⟩
  rw [show 10 + j + 3869 = 3879 + j by omega, Store.denote_var (nodes_y j hj),
    σU_y r x y (by omega) (by omega)]
  exact congrArg y (by omega)

private theorem uDw (r x y) {i : ℕ} (h1 : 2 ≤ i) (h2 : i ≤ 28) :
    G.denote (σU r x y) (i + 3884) = r i := by
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < 27 ∧ i = 2 + j := ⟨i - 2, by omega, by omega⟩
  rw [show 2 + j + 3884 = 3886 + j by omega, Store.denote_var (nodes_w j hj),
    σU_w r x y (by omega) (by omega)]
  exact congrArg r (by omega)

private theorem weC (r x y) {k : ℕ} (h1 : 604 ≤ k) (h2 : k ≤ 609) :
    wv x (eU r y) k = r (k - 600) := by
  rw [wv_of (by omega) (by omega)]; unfold eU; rw [if_pos (by omega)]

private theorem weY (r x y) {k : ℕ} (h : (602 ≤ k ∧ k ≤ 603) ∨ (610 ≤ k ∧ k ≤ 616)) :
    wv x (eU r y) k = y (k - 600) := by
  rw [wv_of (by omega) (by omega)]; unfold eU; rw [if_neg (by omega)]

private theorem sh1 (r x y b') : shift r x y b' 1 = x := by simp [shift]
private theorem shc (r x y b') {i : ℕ} (h1 : 4 ≤ i) (h2 : i ≤ 9) : shift r x y b' i = r i := by
  unfold shift; split_ifs <;> first | rfl | (exfalso; omega)
private theorem shy (r x y b') {i : ℕ} (h : (2 ≤ i ∧ i ≤ 3) ∨ (10 ≤ i ∧ i ≤ 16)) :
    shift r x y b' i = y i := by
  unfold shift; split_ifs <;> first | rfl | (exfalso; omega)
private theorem shb (r x y b') {i : ℕ} (h1 : 17 ≤ i) (h2 : i ≤ 25) :
    shift r x y b' i = r (bank i) := by
  unfold shift; split_ifs <;> first | rfl | (exfalso; omega)
private theorem sh26 (r x y b') : shift r x y b' 26 = r 24 := by simp [shift]
private theorem sh27 (r x y b') : shift r x y b' 27 = r 27 := by simp [shift]
private theorem sh28 (r x y b') : shift r x y b' 28 = b' := by simp [shift]

private theorem bank_range {i : ℕ} (h1 : 17 ≤ i) (h2 : i ≤ 25) : 2 ≤ bank i ∧ bank i ≤ 16 := by
  interval_cases i <;> decide

/-- Bank registers `17..25` of the final frame: node `bank (k-100) + 3884`. -/
private theorem uFb (r x y b') {k : ℕ} (h1 : 117 ≤ k) (h2 : k ≤ 125) {N : ℕ}
    (hN : N = bank (k - 100) + 3884) :
    fv (shift r x y b') k = G.denote (σU r x y) N := by
  subst hN
  have hb := bank_range (i := k - 100) (by omega) (by omega)
  rw [fv_of (by omega) (by omega), shb r x y b' (by omega) (by omega)]
  exact (uDw r x y hb.1 (by omega)).symm

/-- **Lemma U.** -/
theorem unit_step (r : ℕ → Term) (x : Term) (y : ℕ → Term)
    (h1 : r 1 = W x (fun i => if 4 ≤ i ∧ i ≤ 9 then r i else y i)) :
    ∃ b', Reach4 (F r) (F (shift r x y b')) := by
  have h := Cert.sound_asserts (c := CertU.red) G_wf CertU.red_ok CertU.red_top (σU r x y)
  have h' : Reach4 (G.denote (σU r x y) 4006) (G.denote (σU r x y) 4298) := h
  -- the wrapper node `3959` is `r 1`
  have e2 := ICert.sound (s := G) (c := CertU.ie_wrap) (σ := σU r x y) (ρ := wv x (eU r y)) G_wf
    CertU.ie_wrap_ok CertU.ie_wrap_top (by
    intro k v hk
    simp only [CertU.ie_wrap, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | (rw [uA1]; simp [wv])
      | (rw [uA2]; simp [wv])
      | (rw [uA3]; simp [wv])
      | (rw [wv_hole]; exact (uDx r x y).symm)
      | (rw [weY r x y (by omega)]; exact (uDy23 r x y (by omega)).symm)
      | (rw [weC r x y (by omega) (by omega)]; exact (uDw r x y (by omega) (by omega)).symm)
      | (rw [weY r x y (by omega)]; exact (uDy10 r x y (by omega)).symm))
  have e2' : G.denote (σU r x y) 3959 = r 1 := by rw [h1]; exact e2
  have e1 := ICert.sound (s := G) (c := CertU.ie_start) (σ := σU r x y) (ρ := fv r) G_wf
    CertU.ie_start_ok CertU.ie_start_top (by
    intro k v hk
    simp only [CertU.ie_start, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | (rw [uA1]; simp [fv])
      | (rw [uA2]; simp [fv])
      | (rw [uA3]; simp [fv])
      | (rw [fv_of (by omega) (by omega)]; exact e2'.symm)
      | (rw [fv_of (by omega) (by omega)]; exact (uDw r x y (by omega) (by omega)).symm))
  have e1' : G.denote (σU r x y) 4006 = F r := e1
  have ef := ICert.sound (s := G) (c := CertU.ie_final) (σ := σU r x y)
    (ρ := fv (shift r x y (G.denote (σU r x y) 4294))) G_wf
    CertU.ie_final_ok CertU.ie_final_top (by
    intro k v hk
    simp only [CertU.ie_final, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | (rw [uA1]; simp [fv])
      | (rw [uA2]; simp [fv])
      | (rw [uA3]; simp [fv])
      | (rw [fv_of (by omega) (by omega), sh1]; exact (uDx r x y).symm)
      | (rw [fv_of (by omega) (by omega), shy r x y _ (by omega)]
         exact (uDy23 r x y (by omega)).symm)
      | (rw [fv_of (by omega) (by omega), shy r x y _ (by omega)]
         exact (uDy10 r x y (by omega)).symm)
      | (rw [fv_of (by omega) (by omega), shc r x y _ (by omega) (by omega)]
         exact (uDw r x y (by omega) (by omega)).symm)
      | exact uFb r x y _ (by omega) (by omega) (by decide)
      | (rw [fv_of (by omega) (by omega), sh26]
         exact (uDw r x y (by omega) (by omega)).symm)
      | (rw [fv_of (by omega) (by omega), sh27]
         exact (uDw r x y (by omega) (by omega)).symm)
      | (rw [fv_of (by omega) (by omega), sh28]))
  have ef' : G.denote (σU r x y) 4298 = F (shift r x y (G.denote (σU r x y) 4294)) := ef
  refine ⟨G.denote (σU r x y) 4294, ?_⟩
  rw [e1', ef'] at h'
  exact h'

end SoleCombinator.S4
