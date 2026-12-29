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

/-! ### Loops

The library's `for` binds the first round to the rest of the loop. In this monad every round then
waits on the stack for the next one. Run the loop on the array of nodes instead, where the compiler
turns it into a real loop. `forIn_list`, `forIn_array` and `forIn_range` show that nothing changes
but the stack.

This works for `for` only. `xs.foldlM`, `xs.foldrM` and `n.forM` are functions of Lean's library that call the
monad's bind for each round, so in a view builder they use stack for each round. With a stack of 1 MiB they fail
between 5,000 and 100,000 rounds. Use `for` with `let mut` in place of them. `forM` and `mapM` over a list or an
array are loops. -/

/-- `for` in a view builder, in constant stack for each collection whose loop is a tail call. -/
@[always_inline] instance (priority := high) ViewM.instForIn {ρ : Type _} {α : Type _}
    [ForIn (StateM (Array (Node μ))) ρ α] : ForIn (ViewM μ) ρ α where
  forIn xs init f := ⟨fun acc =>
    (forIn (m := StateM (Array (Node μ))) xs init fun a b acc => (f a b).run acc) acc⟩

/-- `for h : x in xs` in a view builder, in the same way. -/
@[always_inline] instance (priority := high) ViewM.instForIn' {ρ : Type _} {α : Type _}
    {d : Membership α ρ} [ForIn' (StateM (Array (Node μ))) ρ α d] : ForIn' (ViewM μ) ρ α d where
  forIn' xs init f := ⟨fun acc =>
    (forIn' (m := StateM (Array (Node μ))) xs init fun a h b acc => (f a h b).run acc) acc⟩

/-- A loop over a list emits the nodes and returns the value of the library's loop. -/
theorem ViewM.forIn_list {α β : Type} (xs : List α) (init : β) (f : α → β → ViewM μ (ForInStep β)) :
    forIn xs init f = (@instForInOfForIn' _ _ _ _
      List.instForIn'InferInstanceMembershipOfMonad).forIn xs init f := by
  have h (acc) : (forIn xs init f : ViewM μ β).run acc = ((@instForInOfForIn' _ _ _ _
      List.instForIn'InferInstanceMembershipOfMonad).forIn xs init f).run acc := by
    induction xs generalizing init acc with
    | nil => rfl
    | cons x xs ih =>
      rw [@List.forIn_cons (ViewM μ)]
      change (forIn (m := StateM (Array (Node μ))) (x :: xs) init
        fun a b acc => (f a b).run acc) acc = _
      rw [List.forIn_cons]
      change (match ((f x init).run acc).1 with
          | .done b => (pure b : StateM (Array (Node μ)) β)
          | .yield b => forIn (m := StateM (Array (Node μ))) xs b fun a b acc => (f a b).run acc)
          ((f x init).run acc).2 = ViewM.run (match ((f x init).run acc).1 with
          | .done b => pure b
          | .yield b => (@instForInOfForIn' _ _ _ _
              List.instForIn'InferInstanceMembershipOfMonad).forIn xs b f)
          ((f x init).run acc).2
      rcases (f x init).run acc with ⟨r | r, next⟩
      · rfl
      · exact ih r next
  exact congrArg ViewM.mk (funext h)

/-- The same for a loop over an array. -/
theorem ViewM.forIn_array {α β : Type} (xs : Array α) (init : β)
    (f : α → β → ViewM μ (ForInStep β)) :
    forIn xs init f = (@instForInOfForIn' _ _ _ _
      Array.instForIn'InferInstanceMembershipOfMonad).forIn xs init f := by
  rw [← Array.forIn_toList (m := ViewM μ), ← ViewM.forIn_list]
  refine congrArg ViewM.mk (funext fun acc => ?_)
  rw [← Array.forIn_toList]

/-- The same for a loop over a range of numbers. -/
theorem ViewM.forIn_range {β : Type} (xs : Std.Legacy.Range) (init : β)
    (f : Nat → β → ViewM μ (ForInStep β)) :
    forIn xs init f = (@instForInOfForIn' _ _ _ _
      Std.Legacy.Range.instForIn'NatInferInstanceMembershipOfMonad).forIn xs init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range' (m := ViewM μ), ← ViewM.forIn_list]
  refine congrArg ViewM.mk (funext fun acc => ?_)
  rw [Std.Legacy.Range.forIn_eq_forIn_range']

/-- A block of views emitting messages of type `μ`. Write its loops with `for` or `ForEach`. In a block with tens
of thousands of rounds, `foldlM`, `foldrM` and `Nat.forM` can overflow the stack. -/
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
