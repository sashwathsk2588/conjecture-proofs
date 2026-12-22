import ConjectureProofs.Combinators.Min.Assemble

/-!
# Glue for the split `S₄` certificate

`MStore.wf` is `Tr.all` of an anonymous predicate. The kernel-checked pieces need that predicate
by name, so `wfP` restates it and `wf_eq` shows by `rfl` that nothing changed.

Build order: the generated modules of this directory are chained by `import`
(`Part0 ← Part1 ← … ← Def ← Check0 ← Check1 ← …`), so Lake builds them one after another
and never holds two multi-gigabyte Lean processes at once.
-/

namespace SoleCombinator.Min.Data.S4
open SoleCombinator.Min SoleCombinator.S4

/-- The per-node predicate inside `MStore.wf`. -/
def wfP (s : MStore) : ℕ → MNode → Bool := fun i n =>
  match n with
  | .x => true
  | .app f a t => Nat.blt f i && Nat.blt a i && Nat.beq t (s.tagOf f a)

theorem wf_eq (s : MStore) : s.wf = Tr.allAux (wfP s) s 0 1 := rfl

end SoleCombinator.Min.Data.S4
