import LeanGtk.Layout.Fast.Boundaries

/-! # Retained child measurements across parent proposals (Plan.md §4.5 L-5, §8.4 P-3)

Preserve the root policy and its ordered child boundaries. The environment
and per-child proposal capacity stay fixed throughout a resize sequence.
-/

namespace LeanGtk.LayoutSession
open Relayout

/-- One root with bounded caches for each of its direct children. -/
structure Core (env : LayoutEnv) (capacity : Nat) where
  rule : LayoutRule
  children : List (Child env capacity)

/-- Prepare each child's intrinsic summary once when starting the session. -/
def Core.start (node : LayoutNode) (env : LayoutEnv) (capacity : Nat) : Core env capacity :=
  match node with
  | .mk rule children => ⟨rule,children.map fun child => .cold child env capacity⟩

variable {env : LayoutEnv} {capacity : Nat}

/-- The original layout tree represented by the current child boundaries. -/
def Core.node (core : Core env capacity) : LayoutNode :=
  .mk core.rule (core.children.map Child.node)

/-- Replan the parent, retaining the updated proposal history at each boundary. -/
def Core.resize (core : Core env capacity) (c : Constraints) :
    Core env capacity × LayoutPass × Array Bool :=
  let next := run core.rule core.children c
  (⟨core.rule,next.children⟩,next.pass,next.hits)

/-- Complete placement key. Changing the clip or absolute origin requires
new attachment even when every child allocation is reusable. -/
structure Request where
  constraints : Constraints
  origin : Point := ⟨0,0⟩
  clip : Option Rect := none
  deriving DecidableEq

end LeanGtk.LayoutSession
