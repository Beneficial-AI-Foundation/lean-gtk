import LeanGtk.Layout.Node

/-! # Measured layout (Plan.md §4.5 L-1, L-2, L-5, L-6)

Preparation is bottom-up and independent of the eventual constraints. The resulting
closure visits each child with its proposal exactly once, in order. Diagnostics are
threaded through the traversal so that even a deep tree of overruns avoids copying lists.
-/

namespace LeanGtk

/-- An overflowing placement, in its parent's local coordinates. -/
structure LayoutOverflow where
  bounds : Rect
  frame : Rect
  deriving BEq, Repr

/-- Add all local overflows, including ones that will be clipped during painting. -/
def Box.recordOverflows (b : Box) (prior : List LayoutOverflow) : List LayoutOverflow :=
  b.children.toList.foldl (fun ds p =>
    if p.Fits b.bounds then ds else ⟨b.bounds, p.frame⟩ :: ds) prior

/-- Output of one pass, including the number of intrinsic queries on each axis. -/
structure LayoutPass where
  box : Box
  calls : Nat
  intrinsicQueries : Nat
  diagnostics : List LayoutOverflow

/-- Work accumulated while laying out the children of a single node. -/
structure LayoutBatch where
  boxes : Array Box := #[]
  calls : Nat := 0
  diagnostics : List LayoutOverflow := []

/-- The intrinsic summary and a suspended layout computation. -/
structure PreparedLayout where
  summary : Intrinsics
  queries : Nat
  run : Constraints → List LayoutOverflow → LayoutPass

/-- Visit the next child and keep its box, call count and any new diagnostics. -/
def LayoutBatch.step (cs : Array Constraints) (acc : LayoutBatch) (child : PreparedLayout) :
    LayoutBatch :=
  let pass := child.run (cs[acc.boxes.size]?.getD .unbounded) acc.diagnostics
  ⟨acc.boxes.push pass.box, acc.calls + pass.calls, pass.diagnostics⟩

/-- Combine prepared children without calling any of their layout closures. -/
def LayoutRule.prepare (rule : LayoutRule) (e : LayoutEnv) (children : List PreparedLayout) :
    PreparedLayout :=
  let xs := (children.map PreparedLayout.summary).toArray
  let queries := children.foldl (fun n child => n + child.queries) 2
  { summary := rule.intrinsic e xs
    queries
    run := fun c ds =>
      let plan := rule.plan e xs c
      let acc := children.foldl (LayoutBatch.step plan.proposals) { diagnostics := ds }
      let b := plan.finish acc.boxes
      ⟨b, acc.calls + 1, queries, b.recordOverflows acc.diagnostics⟩ }

/-- Number of input nodes, independent of layout decisions and of the resulting boxes. -/
def LayoutNode.count (node : LayoutNode) : Nat :=
  match node with
  | .mk _ cs => cs.attach.foldl (fun n child => n + child.val.count) 1
termination_by sizeOf node
decreasing_by have h := List.sizeOf_lt_of_mem child.property; simp; omega

/-- Query each summary once. Proposals are deferred until the resulting closure is run. -/
def LayoutNode.prepare (node : LayoutNode) (e : LayoutEnv) : PreparedLayout :=
  match node with
  | .mk rule cs => rule.prepare e (cs.attach.map fun child => child.val.prepare e)
termination_by sizeOf node
decreasing_by have h := List.sizeOf_lt_of_mem child.property; simp; omega

/-- Minimum and natural sizes on both axes without a layout pass. -/
def LayoutNode.intrinsic (node : LayoutNode) (e : LayoutEnv) : Intrinsics :=
  (node.prepare e).summary

/-- Run one measured layout, starting with an empty diagnostic log. -/
def layoutPass (node : LayoutNode) (e : LayoutEnv) (c : Constraints) : LayoutPass :=
  (node.prepare e).run c []

/-- Pure layout at the supplied constraints. -/
def layout (node : LayoutNode) (e : LayoutEnv) (c : Constraints) : Box :=
  (layoutPass node e c).box

/-- A one-entry cache tied to a specific node and environment. -/
structure LayoutCache (node : LayoutNode) (e : LayoutEnv) where
  constraints : Constraints
  pass : LayoutPass
  valid : pass = layoutPass node e constraints

/-- Reuse the whole result on a hit, recompute on changed constraints or a cold start. -/
def layoutCached (node : LayoutNode) (e : LayoutEnv) (c : Constraints)
    (cache : Option (LayoutCache node e)) : LayoutCache node e :=
  match cache with
  | some hit => if hit.constraints = c then hit else ⟨c, layoutPass node e c, rfl⟩
  | none => ⟨c, layoutPass node e c, rfl⟩

end LeanGtk
