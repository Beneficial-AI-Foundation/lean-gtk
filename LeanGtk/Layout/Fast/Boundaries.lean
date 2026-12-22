import LeanGtk.Layout.Fast.Cache

/-! # Child relayout boundaries (Plan.md §4.5 L-5, §8.4 P-3)

Keep a boundary with each retained child, even when siblings change or move.
A replacement child starts cold. Replan the parent from current summaries on
every pass and check each resulting proposal separately.
-/

namespace LeanGtk.Relayout

/-- The node travels with its certified summary and bounded proposal history.
Changing the environment requires fresh boundaries. -/
structure Child (env : LayoutEnv) (capacity : Nat) where
  node : LayoutNode
  summary : Intrinsics
  queries : Nat
  summary_eq : summary = (node.prepare env).summary
  queries_eq : queries = (node.prepare env).queries
  cache : LayoutCache.Bounded node env capacity

/-- Start a boundary for a new or changed subtree. -/
def Child.cold (node : LayoutNode) (env : LayoutEnv) (capacity : Nat) : Child env capacity :=
  let p := node.prepare env
  ⟨node, p.summary, p.queries, rfl, rfl, .empty node env capacity⟩

/-- Partial pass with the updated children and their hit flags in input order. -/
structure Batch (env : LayoutEnv) (capacity : Nat) where
  batch : LayoutBatch := {}
  children : Array (Child env capacity) := #[]
  hits : Array Bool := #[]

variable {env : LayoutEnv} {capacity : Nat}

/-- A hit skips the entire child. Replay its local diagnostics ahead of earlier siblings. -/
def step (cs : Array Constraints) (acc : Batch env capacity) (child : Child env capacity) :
    Batch env capacity :=
  let b := acc.batch
  let out := child.cache.access (cs[b.boxes.size]?.getD .unbounded)
  let pass := out.entry.pass
  ⟨⟨b.boxes.push pass.box, b.calls + pass.calls, pass.diagnostics ++ b.diagnostics⟩,
    acc.children.push { child with cache := out.cache }, acc.hits.push out.hit⟩

/-- Complete measured output, retained boundaries and actual reuse by child. -/
structure Result (env : LayoutEnv) (capacity : Nat) where
  pass : LayoutPass
  children : List (Child env capacity)
  hits : Array Bool

/-- Run a parent policy over a mixture of retained and fresh subtrees. -/
def run (rule : LayoutRule) (children : List (Child env capacity)) (c : Constraints) :
    Result env capacity :=
  let plan := rule.plan env (children.map Child.summary).toArray c
  let queries := children.foldl (fun n child => n + child.queries) 2
  let acc := children.foldl (step plan.proposals) {}
  let b := plan.finish acc.batch.boxes
  ⟨⟨b, acc.batch.calls + 1, queries, b.recordOverflows acc.batch.diagnostics⟩,
    acc.children.toList, acc.hits⟩

end LeanGtk.Relayout
