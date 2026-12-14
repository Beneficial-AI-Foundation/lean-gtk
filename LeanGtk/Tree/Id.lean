import LeanGtk.Core.Storable

/-!
# View identity paths (Plan.md §4.7 V-2, V-3 and §5.3)

A key replaces a sibling position. Tagged components keep the numeric key zero
distinct from the first unkeyed child. Paths are stored leaf first, so descendants
share their parents' tails. Compare the path together with kind and state tag
when matching retained nodes.
-/

namespace LeanGtk

/-- One identity component after resolving the optional key of a child. -/
inductive IdPart where
  | position (index : Nat)
  | key (value : Value)
  deriving DecidableEq, Repr, Inhabited

/-- A path relative to the window. The empty path is the parent of the root view. -/
structure IdPath where
  reversed : List IdPart := []
  deriving DecidableEq, Repr, Inhabited

namespace IdPath

/-- Parent path for a top-level block. -/
def root : IdPath := {}

/-- Descend to a child by its zero-based index, or by its explicit key when present. -/
def child (parent : IdPath) (index : Nat) (key : Option Value := none) : IdPath :=
  let part := match key with
    | none => IdPart.position index
    | some v => IdPart.key v
  ⟨part :: parent.reversed⟩

/-- Components in traversal order, from root to leaf. -/
def parts (path : IdPath) : List IdPart := path.reversed.reverse

/-- Ascend one level. The empty path has no parent. -/
def parent? (path : IdPath) : Option IdPath :=
  match path.reversed with
  | [] => none
  | _ :: rest => some ⟨rest⟩

/-- Parent recovery works for both positions and keys. -/
@[simp] theorem parent_child (p : IdPath) (i : Nat) (k : Option Value) :
    (p.child i k).parent? = some p := rfl

/-- Reordering siblings does not move an explicitly keyed identity. -/
theorem keyed (p : IdPath) (i j : Nat) (key : Value) :
    p.child i (some key) = p.child j (some key) := rfl

/-- Siblings without keys agree only at the same position. -/
@[simp] theorem position_eq (p : IdPath) (i j : Nat) :
    p.child i = p.child j ↔ i = j := by simp [child]

/-- Numeric keys and numeric positions never alias. -/
@[simp] theorem key_ne_position (p : IdPath) (i j : Nat) (key : Value) :
    p.child i (some key) ≠ p.child j := by simp [child]

/-- Within a given key type, equality of keyed paths is exactly key equality. -/
theorem key_eq {α : Type} [Storable α] (p : IdPath) (i j : Nat) (a b : α) :
    p.child i (some (Storable.encode a)) = p.child j (some (Storable.encode b)) ↔ a = b := by
  simp only [child, IdPath.mk.injEq, List.cons.injEq, IdPart.key.injEq, and_true]
  constructor
  · intro h
    simpa using congrArg (Storable.decode (α := α)) h
  · intro h; rw [h]

end IdPath
end LeanGtk
