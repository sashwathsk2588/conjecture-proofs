import ConjectureProofs.Combinators.S4.Frame
import ConjectureProofs.Combinators.S4.Claims
import ConjectureProofs.Combinators.S4.InstEq
import ConjectureProofs.Combinators.S4.Data.CertC
import ConjectureProofs.Combinators.S4.Data.CertT

/-!
# Lemma C (closure, 66 digits = 3 units), schematic in `z1..z23` and `q`

Certificate: `Data.CertC` (572 reduction claims; instance equalities `start`, `end`). The
closedness of `R*` comes from `Data.CertT.ie_closed`. Valuation: `σ k := if k = 500 then q else
zv z k`.
-/

namespace SoleCombinator.S4
open Term Data

/-- The valuation of Lemma C: `q` at variable 500, `zv z` elsewhere. -/
def σC (z : ℕ → Term) (q : Term) : ℕ → Term := fun k => if k = 500 then q else zv z k

theorem σC_small (z : ℕ → Term) (q : Term) {k : ℕ} (h : k ≤ 3) : σC z q k = X := by
  simp [σC, zv, show k ≠ 500 by omega, show ¬ (401 ≤ k) by omega]

theorem σC_500 (z : ℕ → Term) (q : Term) : σC z q 500 = q := by simp [σC]

theorem zv_upd (z : ℕ → Term) (q : Term) {k : ℕ} (h1 : 401 ≤ k) (h2 : k ≤ 423) :
    zv (Function.update z 24 q) k = σC z q k := by
  simp [σC, zv, h1, h2, show k ≠ 500 by omega, show k - 400 ≠ 24 by omega,
    show k ≤ 424 by omega]

/-- Nodes `≤ n` containing no variable 500 do not see it. -/
theorem denote_congr500 {n : ℕ} (hn : ∀ i ≤ n, G.node i ≠ Node.var 500) {σ σ' : ℕ → Term}
    (h : ∀ k, k ≠ 500 → σ k = σ' k) : G.denote σ n = G.denote σ' n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  cases hg : G.node n with
  | x => rw [Store.denote_x hg, Store.denote_x hg]
  | var k =>
    rw [Store.denote_var hg, Store.denote_var hg]
    exact h k (fun hk => hn n le_rfl (by rw [hg, hk]))
  | app f a =>
    have hg' : G.get n = some (.app f a) := by
      unfold Store.node at hg
      cases hgi : G.get n with
      | none => simp [hgi] at hg
      | some m => simp [hgi] at hg; rw [hg]
    have hp := Tr.all_get G_wf hg'
    simp only [Bool.and_eq_true, Nat.blt_eq] at hp
    rw [Store.denote_app G_wf hg, Store.denote_app G_wf hg,
      ih f hp.1 (fun i hi => hn i (by omega)), ih a hp.2 (fun i hi => hn i (by omega))]

theorem noVar500_chunks : ∀ m < 26, ∀ j < 128, G.node (128 * m + j) ≠ Node.var 500 := by
  decide +kernel

theorem noVar500_3226 : ∀ i ≤ 3226, G.node i ≠ Node.var 500 := by
  intro i hi
  have := noVar500_chunks (i / 128) (by omega) (i % 128) (by omega)
  rwa [Nat.div_add_mod] at this

private theorem closed_eq {σ : ℕ → Term} (h1 : σ 1 = X) (h2 : σ 2 = X) (h3 : σ 3 = X) {k n : ℕ}
    (hk : CertT.ie_closed.asserts k n n = true) : G.denote σ n = G.denote σX n :=
  ICert.sound (s := G) (c := CertT.ie_closed) (σ := σ) (ρ := σX) G_wf CertT.ie_closed_ok hk (by
    intro k v hk
    simp only [CertT.ie_closed, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
    have hv1 : G.node 1 = .var 1 := by decide +kernel
    have hv2 : G.node 15 = .var 2 := by decide +kernel
    have hv3 : G.node 21 = .var 3 := by decide +kernel
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Store.denote_var hv1, h1]; rfl
    · rw [Store.denote_var hv2, h2]; rfl
    · rw [Store.denote_var hv3, h3]; rfl)

/-- The node ids of `R*` (closed nodes). -/
def closedIds : List ℕ :=
  [2453, 2753, 2754, 55, 268, 273, 318, 372, 373, 2496, 2495, 2505, 2743, 2750, 2758, 3324, 3686,
    3687, 3369, 3368, 3378, 3676, 3683, 3691, 11289, 13482]

theorem closed_all {σ : ℕ → Term} (h1 : σ 1 = X) (h2 : σ 2 = X) (h3 : σ 3 = X) :
    ∀ n ∈ closedIds, G.denote σ n = G.denote σX n := by
  intro n hn
  simp only [closedIds, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_eq h1 h2 h3 CertT.ie_closed_2453
  · exact closed_eq h1 h2 h3 CertT.ie_closed_2753
  · exact closed_eq h1 h2 h3 CertT.ie_closed_2754
  · exact closed_eq h1 h2 h3 CertT.ie_closed_55
  · exact closed_eq h1 h2 h3 CertT.ie_closed_268
  · exact closed_eq h1 h2 h3 CertT.ie_closed_273
  · exact closed_eq h1 h2 h3 CertT.ie_closed_318
  · exact closed_eq h1 h2 h3 CertT.ie_closed_372
  · exact closed_eq h1 h2 h3 CertT.ie_closed_373
  · exact closed_eq h1 h2 h3 CertT.ie_closed_2496
  · exact closed_eq h1 h2 h3 CertT.ie_closed_2495
  · exact closed_eq h1 h2 h3 CertT.ie_closed_2505
  · exact closed_eq h1 h2 h3 CertT.ie_closed_2743
  · exact closed_eq h1 h2 h3 CertT.ie_closed_2750
  · exact closed_eq h1 h2 h3 CertT.ie_closed_2758
  · exact closed_eq h1 h2 h3 CertT.ie_closed_3324
  · exact closed_eq h1 h2 h3 CertT.ie_closed_3686
  · exact closed_eq h1 h2 h3 CertT.ie_closed_3687
  · exact closed_eq h1 h2 h3 CertT.ie_closed_3369
  · exact closed_eq h1 h2 h3 CertT.ie_closed_3368
  · exact closed_eq h1 h2 h3 CertT.ie_closed_3378
  · exact closed_eq h1 h2 h3 CertT.ie_closed_3676
  · exact closed_eq h1 h2 h3 CertT.ie_closed_3683
  · exact closed_eq h1 h2 h3 CertT.ie_closed_3691
  · exact closed_eq h1 h2 h3 CertT.ie_closed_11289
  · exact closed_eq h1 h2 h3 CertT.ie_closed_13482

/-- **Lemma C.** `F(R*, Σ.v27, q) →⁺ C[Σ[r := q]]`. -/
theorem close_step (z : ℕ → Term) (q : Term) :
    Reach4 (F (fun i => if i ≤ 26 then Rstar i else if i = 27 then sig27 z else q))
      (Sig (Function.update z 24 q)) := by
  have h1 : σC z q 1 = X := σC_small z q (by norm_num)
  have h2 : σC z q 2 = X := σC_small z q (by norm_num)
  have h3 : σC z q 3 = X := σC_small z q (by norm_num)
  have h := Cert.sound_asserts (c := CertC.red) G_wf CertC.red_ok CertC.red_top (σC z q)
  have es := ICert.sound (s := G) (c := CertC.ie_start) (σ := σC z q)
    (ρ := fv (fun i => if i ≤ 26 then Rstar i else if i = 27 then sig27 z else q)) G_wf
    CertC.ie_start_ok CertC.ie_start_top (by
    intro k v hk
    simp only [CertC.ie_start, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
    have hv1 : G.node 1 = .var 1 := by decide +kernel
    have hv2 : G.node 15 = .var 2 := by decide +kernel
    have hv3 : G.node 21 = .var 3 := by decide +kernel
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hk
    · rw [Store.denote_var hv1, h1]; simp [fv]
    · rw [Store.denote_var hv2, h2]; simp [fv]
    · rw [Store.denote_var hv3, h3]; simp [fv]
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    all_goals try (
      rw [fv_of (by omega) (by omega)]
      refine Eq.trans ?_ (closed_all h1 h2 h3 _ ?_).symm
      swap
      · simp [closedIds]
      · simp [Rstar, pe, c, nest3, idCTab, idPETab, idNEST3, bank])
    · rw [fv_of (by omega) (by omega)]
      show (if 127 - 100 ≤ 26 then Rstar (127 - 100) else if 127 - 100 = 27 then sig27 z else q)
        = _
      rw [if_neg (by omega), if_pos (by omega)]
      unfold sig27
      exact denote_congr500 noVar500_3226 (fun k hk => by simp [σC, hk])
    · rw [fv_of (by omega) (by omega)]
      have hv : G.node 20595 = .var 500 := by decide +kernel
      rw [Store.denote_var hv, σC_500]
      simp)
  have ee := ICert.sound (s := G) (c := CertC.ie_end) (σ := σC z q)
    (ρ := zv (Function.update z 24 q)) G_wf CertC.ie_end_ok CertC.ie_end_top (by
    intro k v hk
    simp only [CertC.ie_end, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
    have hv1 : G.node 1 = .var 1 := by decide +kernel
    have hv2 : G.node 15 = .var 2 := by decide +kernel
    have hv3 : G.node 21 = .var 3 := by decide +kernel
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hk
    · rw [Store.denote_var hv1, h1]; simp [zv]
    · rw [Store.denote_var hv2, h2]; simp [zv]
    · rw [Store.denote_var hv3, h3]; simp [zv]
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals try first
      | (rw [Store.denote_var (show G.node 214 = Node.var 401 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 242 = Node.var 402 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 241 = Node.var 403 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 220 = Node.var 404 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 213 = Node.var 405 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 212 = Node.var 406 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 211 = Node.var 407 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 208 = Node.var 408 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 204 = Node.var 409 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 201 = Node.var 410 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 200 = Node.var 411 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 199 = Node.var 412 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 194 = Node.var 413 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 191 = Node.var 414 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 190 = Node.var 415 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 189 = Node.var 416 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 188 = Node.var 417 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 187 = Node.var 418 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 186 = Node.var 419 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 185 = Node.var 420 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 184 = Node.var 421 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 183 = Node.var 422 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
      | (rw [Store.denote_var (show G.node 182 = Node.var 423 by decide +kernel)]
         exact zv_upd z q (by norm_num) (by norm_num))
    · have hv : G.node 20595 = .var 500 := by decide +kernel
      rw [Store.denote_var hv, σC_500]
      simp [zv])
  have h' : Reach4 (G.denote (σC z q) 20597) (G.denote (σC z q) 21372) := h
  have es' : G.denote (σC z q) 20597 =
      F (fun i => if i ≤ 26 then Rstar i else if i = 27 then sig27 z else q) := es
  have ee' : G.denote (σC z q) 21372 = Sig (Function.update z 24 q) := ee
  rw [es', ee'] at h'
  exact h'

end SoleCombinator.S4
