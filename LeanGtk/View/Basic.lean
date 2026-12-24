import LeanGtk.Tree.Node

/-!
# The view builder (Plan.md §5.2, §4.7 V-1, V-8)

A block appends declarative nodes in order. Its message type is fixed by the surrounding
view, so event handlers receive an expected type even inside nested blocks. As in
`docs/probes/ViewDsl.lean`, a container takes `ViewM μ PUnit` as its first positional
argument. The public return type may be abbreviated to `View μ`.
-/

namespace LeanGtk

/-- Pure builder state. The array belongs to the current block and receives its siblings. -/
structure ViewM (μ α : Type) where
  /-- Append the block's nodes to the array and return the block's result. -/
  run : Array (Node μ) → α × Array (Node μ)

variable {μ : Type}

instance : Monad (ViewM μ) where
  pure a := ⟨fun acc => (a, acc)⟩
  bind x f := ⟨fun acc =>
    let (a, next) := x.run acc
    (f a).run next⟩

/-- A block of views emitting messages of type `μ`. -/
abbrev View (μ : Type) := ViewM μ PUnit

namespace ViewM

/-- Collect just this block's top-level nodes, with an initially empty accumulator. -/
def nodes (v : ViewM μ PUnit) : Array (Node μ) := (v.run #[]).2

/-- Append one sibling. -/
def emit (n : Node μ) : ViewM μ PUnit := ⟨fun acc => (⟨⟩, acc.push n)⟩

/-- Change only the roots emitted by this block, preserving any earlier siblings. -/
def mapNodes (f : Node μ → Node μ) (v : ViewM μ PUnit) : ViewM μ PUnit :=
  ⟨fun acc => (⟨⟩, acc ++ v.nodes.map f)⟩

/-- Extract a single child. Empty and multi-root blocks receive a structural group. -/
def one (v : ViewM μ PUnit) : Node μ :=
  let ns := v.nodes
  if h : ns.size = 1 then ns[0] else .group ns

/-- Materialize a single root and check it against the window budgets. -/
def checked (v : ViewM μ PUnit) (lim : Limits := .default) : Result (Node μ) := do
  let root := v.one
  root.validate lim
  return root

/-- A singleton needs no group, so its key and state tag remain on the root. -/
@[simp] theorem one_emit (n : Node μ) : (emit n).one = n := by
  simp [one, nodes, emit]

/-- A block-local modifier transforms precisely the emitted roots. -/
@[simp] theorem nodes_mapNodes (v : ViewM μ PUnit) (f : Node μ → Node μ) :
    (v.mapNodes f).nodes = v.nodes.map f := by simp [mapNodes, nodes]

end ViewM

/-- Supply the expected monad for a bare block without adding an identity level. -/
def Group (content : ViewM μ PUnit) : View μ := content

end LeanGtk
