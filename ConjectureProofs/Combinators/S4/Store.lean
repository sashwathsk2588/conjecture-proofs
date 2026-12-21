import ConjectureProofs.Combinators.S4.Basics

/-!
# S4 certificates: shared terms

A *store* is a binary trie from node ids to nodes. A node is `X`, a variable, or the application
of two earlier ids. A node id denotes a `Term` once a valuation `σ : ℕ → Term` of the variables is
fixed; that is how one certificate covers every instance of a schematic term.

Everything the kernel has to evaluate (`Tr.get`, `Store.node`, `Store.wf`, `Store.follow`) is
defined by structural recursion, so `decide +kernel` reduces it. `denote` is used only in proofs
and is defined by well-founded recursion on the id.
-/

namespace SoleCombinator.S4
open Term

/-- A node of a shared term. `app f a` refers to the nodes with ids `f` and `a`. -/
inductive Node : Type
  | x : Node
  | var (k : ℕ) : Node
  | app (f a : ℕ) : Node
  deriving DecidableEq, Repr

/-- A binary trie indexed by the bits of a natural number, least significant bit first. -/
inductive Tr (α : Type) : Type
  | nil : Tr α
  | leaf (a : α) : Tr α
  | node (l r : Tr α) : Tr α
  deriving Repr

namespace Tr
variable {α : Type}

/-- Lookup. Structural in the trie, so the kernel evaluates it in `O(depth)` steps. -/
def get : Tr α → ℕ → Option α
  | nil, _ => none
  | leaf a, i => if Nat.beq i 0 then some a else none
  | node l r, i => if Nat.beq (i % 2) 0 then l.get (i / 2) else r.get (i / 2)

/-- `all t p` checks `p i a` for every entry `a` stored at index `i`. `base` and `step` rebuild
the index from the path: the entry reached by the bits `b₀ b₁ …` has index `base + Σ bⱼ 2^(step·…)`. -/
def allAux (p : ℕ → α → Bool) : Tr α → ℕ → ℕ → Bool
  | nil, _, _ => true
  | leaf a, base, _ => p base a
  | node l r, base, w => allAux p l base (2 * w) && allAux p r (base + w) (2 * w)

/-- Every stored entry satisfies `p` (with its index). -/
def all (t : Tr α) (p : ℕ → α → Bool) : Bool := allAux p t 0 1

end Tr

/-- A store of shared nodes. -/
abbrev Store := Tr Node

namespace Store

/-- The node at an id; a missing id reads as `X`. -/
def node (s : Store) (i : ℕ) : Node := (s.get i).getD .x

/-- Children come before parents. This is what makes `denote` well defined. -/
def wf (s : Store) : Bool :=
  s.all fun i n => match n with
    | .app f a => Nat.blt f i && Nat.blt a i
    | _ => true

/-- Follow a path from node `i`: `false` goes to the function part, `true` to the argument. -/
def follow (s : Store) : ℕ → List Bool → Option ℕ
  | i, [] => some i
  | i, b :: p => match s.node i with
    | .app f a => follow s (if b then a else f) p
    | _ => none

/-- The term denoted by node `i` under the valuation `σ`. A child that does not come before its
parent (impossible when `s.wf`) is read as `X`, so `denote` is total. -/
def denote (s : Store) (σ : ℕ → Term) (i : ℕ) : Term :=
  match s.node i with
  | .x => X
  | .var k => σ k
  | .app f a =>
    (if _hf : f < i then denote s σ f else X) ⬝ (if _ha : a < i then denote s σ a else X)
termination_by i

/-- `t` is the term denoted by node `i` once `a, b, c` (variables `1, 2, 3`) are read as `X`.
Structural in `t`, for the kernel. Used for the 26-leaf start term of Lemma B. -/
def termEq (s : Store) : ℕ → Term → Bool
  | i, .X => match s.node i with
    | .x => true
    | .var k => Nat.ble 1 k && Nat.ble k 3
    | _ => false
  | i, .app t u => match s.node i with
    | .app f a => termEq s f t && termEq s a u
    | _ => false

/-! ### Lemmas (statements for the implementers; see DESIGN.md, task K1) -/

theorem _root_.SoleCombinator.S4.Tr.allAux_get {α : Type} {p : ℕ → α → Bool} :
    ∀ (t : Tr α) (base w : ℕ), Tr.allAux p t base w = true → ∀ {i : ℕ} {a : α},
      t.get i = some a → p (base + w * i) a = true
  | .nil, _, _, _, _, _, hi => by simp [Tr.get] at hi
  | .leaf b, base, w, h, i, a, hi => by
    simp only [Tr.get] at hi
    split_ifs at hi with hb
    · have hi0 : i = 0 := by simpa using hb
      cases hi
      subst hi0
      simpa [Tr.allAux] using h
  | .node l r, base, w, h, i, a, hi => by
    simp only [Tr.allAux, Bool.and_eq_true] at h
    simp only [Tr.get] at hi
    split_ifs at hi with hb
    · have := Tr.allAux_get l base (2 * w) h.1 hi
      have hm : i % 2 = 0 := by simpa using hb
      have : base + 2 * w * (i / 2) = base + w * i := by
        have : i = 2 * (i / 2) := by omega
        calc base + 2 * w * (i / 2) = base + w * (2 * (i / 2)) := by ring
          _ = base + w * i := by rw [← this]
      simp_all
    · have := Tr.allAux_get r (base + w) (2 * w) h.2 hi
      have hm : i % 2 ≠ 0 := by simpa using hb
      have : base + w + 2 * w * (i / 2) = base + w * i := by
        have : i = 2 * (i / 2) + 1 := by omega
        calc base + w + 2 * w * (i / 2) = base + w * (2 * (i / 2) + 1) := by ring
          _ = base + w * i := by rw [← this]
      simp_all

/-- An entry found by `get` passes the test of `all`. -/
theorem _root_.SoleCombinator.S4.Tr.all_get {α : Type} {t : Tr α} {p : ℕ → α → Bool}
    (h : t.all p = true) {i : ℕ} {a : α} (hi : t.get i = some a) : p i a = true := by
  simpa using Tr.allAux_get t 0 1 h hi

theorem denote_x {s : Store} {σ : ℕ → Term} {i : ℕ} (h : s.node i = .x) : s.denote σ i = X := by
  rw [denote, h]

theorem denote_var {s : Store} {σ : ℕ → Term} {i k : ℕ} (h : s.node i = .var k) :
    s.denote σ i = σ k := by
  rw [denote, h]

/-- In a well-formed store, an application node denotes the application of its children. -/
theorem denote_app {s : Store} (hs : s.wf = true) {σ : ℕ → Term} {i f a : ℕ}
    (h : s.node i = .app f a) : s.denote σ i = s.denote σ f ⬝ s.denote σ a := by
  have hg : s.get i = some (.app f a) := by
    unfold node at h
    cases hgi : s.get i with
    | none => simp [hgi] at h
    | some n => simp [hgi] at h; rw [h]
  have hp := Tr.all_get hs hg
  simp only [Bool.and_eq_true, Nat.blt_eq] at hp
  rw [denote, h]
  simp [hp.1, hp.2]

/-- A path names a subterm. -/
theorem follow_sub {s : Store} (hs : s.wf = true) {σ : ℕ → Term} {i j : ℕ} {p : List Bool}
    (h : s.follow i p = some j) : Sub (s.denote σ j) (s.denote σ i) := by
  induction p generalizing i with
  | nil =>
    simp only [follow, Option.some.injEq] at h
    subst h; exact Sub.refl _
  | cons b p ih =>
    simp only [follow] at h
    split at h
    · rename_i f a hn
      rw [denote_app hs hn]
      cases b
      · exact Sub.appL _ (ih h)
      · exact Sub.appR _ (ih h)
    · simp at h

theorem termEq_sound {s : Store} (hs : s.wf = true) {σ : ℕ → Term}
    (hσ : ∀ k, 1 ≤ k → k ≤ 3 → σ k = X) {i : ℕ} {t : Term} (h : s.termEq i t = true) :
    s.denote σ i = t := by
  induction t generalizing i with
  | X =>
    simp only [termEq] at h
    split at h
    · rename_i hn; exact denote_x hn
    · rename_i k hn
      simp only [Bool.and_eq_true, Nat.ble_eq] at h
      rw [denote_var hn]; exact hσ k h.1 h.2
    · simp at h
  | app t u iht ihu =>
    simp only [termEq] at h
    split at h
    · rename_i f a hn
      simp only [Bool.and_eq_true] at h
      rw [denote_app hs hn, iht h.1, ihu h.2]
    · simp at h

end Store

end SoleCombinator.S4
