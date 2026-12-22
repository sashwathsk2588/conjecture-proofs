import ConjectureProofs.Combinators.Min.Rule
import ConjectureProofs.Combinators.S4.Store

/-!
# Weak-normalisation certificates for all small terms

A certificate proves that every term with at most `N` leaves has a normal form, for `S₃` or `S₄`.

**Store.** A binary trie (`S4.Tr`, reused) from node ids to `MNode`s: `X`, or `app f a t` with
children `f, a` before the parent and a *tag* `t`. The tag is checked locally (`wf`): `tag X = 0`;
`tag (app f a) = tag f + 1` when `tag f < 4` and `tag a ≤ 4`, else `5`. So `tag i ≤ 4` means: the
denoted term is a normal form with `tag i` arguments on its spine.

**Claims.** Claim `k` asserts `⟦u⟧ ⟦b⟧ →* ⟦r⟧`. It is
* `triv u b r`: node `r` is `app u b` (reflexivity);
* `red u b r ks`: node `u` is `X c₁ c₂ c₃ c₄`, and the claims `ks` (all `< k`) evaluate the
  contractum innermost. For `S₄`: `c₁ c₄ ↦ r₁`, `r₁ b ↦ r₂`, `c₂ c₄ ↦ r₃`, `r₃ b ↦ r₄`,
  `c₃ r₂ ↦ r₅`, `r₅ r₄ ↦ r`. For `S₃`: `c₁ c₂ ↦ r₁`, `c₃ b ↦ r₂`, `r₁ r₂ ↦ r₃`, `c₄ b ↦ r₄`,
  `r₃ r₄ ↦ r`.

**Tables (pruned).** A normal form with `i` leaves and `t` spine arguments is *relevant* when
`5 + i ≤ N + t`: only then can it still become the head of a redex inside a term with at most
`N` leaves. `tabs.get i` lists the relevant normal forms of the terms with `i` leaves (all of them
when `i ≤ N - 5`); `tabs.get 1` holds `X` at position `0`. For `2 ≤ i ≤ N` and `1 ≤ j < i`,
every `U` of table `j` is either skipped (fewer than four arguments and `U B` irrelevant: `U B` is
then normal and needs nothing) or has, for every `B` of table `i - j`, an entry
`res[i][j][pU][pB] = (k, pR)`: claim `k` is `U B ↦ R`, `R` is tagged normal, and if `R` is
relevant it sits at position `pR` of table `i`. By induction on `i`, every term with `i` leaves
reduces to a normal form (`Min/Sound.lean`, `tables_sound`).

Everything here is structural recursion, so `decide +kernel` evaluates `Cert.check`.
`MStore.denote` is used only in proofs.
-/

namespace SoleCombinator.Min
open Term
open SoleCombinator.S4 (Tr)

/-- A shared node. -/
inductive MNode : Type
  | x : MNode
  | app (f a tag : ℕ) : MNode
  deriving DecidableEq, Repr

abbrev MStore := Tr MNode

namespace MStore

/-- The node at an id; a missing id reads as `X`. -/
def node (s : MStore) (i : ℕ) : MNode := (s.get i).getD .x

def tag (s : MStore) (i : ℕ) : ℕ :=
  match s.node i with
  | .x => 0
  | .app _ _ t => t

/-- The tag an application node `app f a` must carry. -/
def tagOf (s : MStore) (f a : ℕ) : ℕ :=
  if Nat.blt (s.tag f) 4 && Nat.ble (s.tag a) 4 then s.tag f + 1 else 5

/-- Children before parents, and tags as computed by `tagOf`. -/
def wf (s : MStore) : Bool :=
  s.all fun i n => match n with
    | .x => true
    | .app f a t => Nat.blt f i && Nat.blt a i && Nat.beq t (s.tagOf f a)

/-- The term denoted by a node. Well-founded on the id; used only in proofs. -/
def denote (s : MStore) (i : ℕ) : Term :=
  match s.node i with
  | .x => X
  | .app f a _ =>
    (if _hf : f < i then denote s f else X) ⬝ (if _ha : a < i then denote s a else X)
termination_by i

/-- `u = X c₁ c₂ c₃ c₄`: returns the four arguments. -/
def spine4 (s : MStore) (u : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  match s.node u with
  | .app u3 c4 _ => match s.node u3 with
    | .app u2 c3 _ => match s.node u2 with
      | .app u1 c2 _ => match s.node u1 with
        | .app u0 c1 _ => match s.node u0 with
          | .x => some (c1, c2, c3, c4)
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

end MStore

/-- Claim: `⟦u⟧ ⟦b⟧ →* ⟦r⟧`. -/
inductive Claim : Type
  | triv (u b r : ℕ) : Claim
  | red (u b r : ℕ) (ks : List ℕ) : Claim
  deriving Repr

namespace Claim
def u : Claim → ℕ | triv u _ _ => u | red u _ _ _ => u
def b : Claim → ℕ | triv _ b _ => b | red _ b _ _ => b
def r : Claim → ℕ | triv _ _ r => r | red _ _ r _ => r
end Claim

/-- Which rule. -/
inductive Rl : Type
  | s3 | s4
  deriving DecidableEq, Repr

/-- The right-hand side of the rule. -/
def Rl.rho : Rl → (Term → Term → Term → Term → Term → Term)
  | .s3 => ρ3
  | .s4 => ρ4

/-- The certificate. -/
structure Cert : Type where
  N : ℕ
  store : MStore
  claims : Tr Claim
  tabs : Tr (Tr ℕ)
  res : Tr (Tr (Tr (Tr (ℕ × ℕ))))

namespace Cert

/-- Claim `k` exists, `k < bound`, and it is about `(u, b)`: its result. -/
def sub (c : Cert) (bound k u b : ℕ) : Option ℕ :=
  if Nat.blt k bound then
    match c.claims.get k with
    | some cl => if Nat.beq cl.u u && Nat.beq cl.b b then some cl.r else none
    | none => none
  else none

/-- The result of the `S₄` contractum of `⟦u⟧ ⟦b⟧`, evaluated by the claims `ks`. -/
def red4 (c : Cert) (k u b : ℕ) : List ℕ → Option ℕ
  | [k1, k2, k3, k4, k5, k6] =>
    match c.store.spine4 u with
    | some (c1, c2, c3, c4) =>
      match c.sub k k1 c1 c4 with
      | some r1 => match c.sub k k2 r1 b with
        | some r2 => match c.sub k k3 c2 c4 with
          | some r3 => match c.sub k k4 r3 b with
            | some r4 => match c.sub k k5 c3 r2 with
              | some r5 => c.sub k k6 r5 r4
              | none => none
            | none => none
          | none => none
        | none => none
      | none => none
    | none => none
  | _ => none

/-- The result of the `S₃` contractum of `⟦u⟧ ⟦b⟧`, evaluated by the claims `ks`. -/
def red3 (c : Cert) (k u b : ℕ) : List ℕ → Option ℕ
  | [k1, k2, k3, k4, k5] =>
    match c.store.spine4 u with
    | some (c1, c2, c3, c4) =>
      match c.sub k k1 c1 c2 with
      | some r1 => match c.sub k k2 c3 b with
        | some r2 => match c.sub k k3 r1 r2 with
          | some r3 => match c.sub k k4 c4 b with
            | some r4 => c.sub k k5 r3 r4
            | none => none
          | none => none
        | none => none
      | none => none
    | none => none
  | _ => none

def red (rl : Rl) (c : Cert) (k u b : ℕ) (ks : List ℕ) : Option ℕ :=
  match rl with
  | .s3 => c.red3 k u b ks
  | .s4 => c.red4 k u b ks

/-- Local check of claim `k`. -/
def checkClaim (rl : Rl) (c : Cert) (k : ℕ) : Claim → Bool
  | .triv u b r => match c.store.node r with
    | .app f a _ => Nat.beq f u && Nat.beq a b
    | .x => false
  | .red u b r ks => match c.red rl k u b ks with
    | some r' => Nat.beq r' r
    | none => false

/-- A normal form with `i` leaves and `t` spine arguments can still be the head of a redex inside
a term with at most `N` leaves: it needs `5 - t` more arguments of at least one leaf each. -/
def relevant (c : Cert) (i t : ℕ) : Bool := Nat.ble (5 + i) (c.N + t)

/-- The entry for the pair `(U, B)`: a claim `U B ↦ R`, `R` normal, and `R` at position `pR` of
table `i` when it is relevant. -/
def entryOK (c : Cert) (ti : Tr ℕ) (i U B : ℕ) : Option (ℕ × ℕ) → Bool
  | some (k, pR) => match c.claims.get k with
    | some cl => Nat.beq cl.u U && Nat.beq cl.b B && Nat.ble (c.store.tag cl.r) 4 &&
        (!(c.relevant i (c.store.tag cl.r)) || match ti.get pR with
          | some r => Nat.beq r cl.r
          | none => false)
    | none => false
  | none => false

/-- The check for one head `U` at position `pU` of table `j` (see `pairOK`). A separate
definition so that the kernel check can be cut into pieces along the trie of table `j`. -/
def pairBody (c : Cert) (i : ℕ) (tk ti : Tr ℕ) (rij : Tr (Tr (ℕ × ℕ))) (pU U : ℕ) : Bool :=
  (Nat.blt (c.store.tag U) 4 && !(c.relevant i (c.store.tag U + 1))) ||
  match rij.get pU with
  | some row => tk.all fun pB B => c.entryOK ti i U B (row.get pB)
  | none => false

/-- Every pair from tables `j` and `i - j` is covered. A head `U` with fewer than four arguments
whose application `U B` is not relevant is skipped: `U B` is then normal and needs no entry.
Only sizes `≤ N - 5` are ever used on the argument side, and their tables are complete. -/
def pairOK (c : Cert) (i j : ℕ) : Bool :=
  match c.tabs.get j, c.tabs.get (i - j), c.tabs.get i, (c.res.get i).bind (·.get j) with
  | some tj, some tk, some ti, some rij => tj.all (c.pairBody i tk ti rij)
  | _, _, _, _ => false

/-- `f i` for every `i < n`. Structural; only used with small `n`. -/
def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allBelow n f

/-- Table `1` holds `X` at position `0`. -/
def tab1OK (c : Cert) : Bool :=
  match (c.tabs.get 1).bind (·.get 0) with
  | some r => match c.store.node r with
    | .x => true
    | _ => false
  | none => false

def pairsOK (c : Cert) : Bool :=
  allBelow (c.N + 1) fun i => Nat.ble i 1 || allBelow i fun j => Nat.beq j 0 || c.pairOK i j

/-- The whole check. -/
def check (rl : Rl) (c : Cert) : Bool :=
  c.store.wf && c.claims.all (c.checkClaim rl) && c.tab1OK && c.pairsOK

end Cert

end SoleCombinator.Min
