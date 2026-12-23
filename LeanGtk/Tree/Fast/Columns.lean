import LeanGtk.Tree.Fast.Arena

/-! # Retained tree columns (Plan.md §4.12 P-2, P-5, §8.4)

Transpose an arena in one pass into seven equally sized arrays. The row
array and source tree are absent from the stored representation. Traversal
uses only edges. Individual queries read just the requested columns.
Reassemble rows at the interface to existing reconciliation and expansion.

As with TreeArena, maintain one lineage per window and carry its generation
through clears. No column or slot from a prior generation is a live handle.
-/

namespace LeanGtk.TreeArena

variable {μ : Type}

/-- Parallel arrays in arena slot order. A single length indexes every vector. -/
structure Block (μ : Type) where
  size : Nat
  ids : Vector NodeId size
  props : Vector NodeProps size
  handlers : Vector (Handlers μ) size
  keys : Vector (Option Value) size
  initial : Vector Value size
  states : Vector Value size
  edges : Vector (Array Nat) size

namespace Block

private def reserve {α : Type} (n : Nat) : Vector α 0 :=
  ⟨Array.emptyWithCapacity n,rfl⟩

private def start (n : Nat) : Block μ :=
  ⟨0,reserve n,reserve n,reserve n,reserve n,reserve n,reserve n,reserve n⟩

private def push (b : Block μ) (r : Row μ) : Block μ :=
  ⟨b.size+1,b.ids.push r.id,b.props.push r.props,b.handlers.push r.handlers,
    b.keys.push r.key,b.initial.push r.initialState,b.states.push r.state,b.edges.push r.children⟩

/-- Gather one complete payload from a checked slot. -/
def get (b : Block μ) (i : Fin b.size) : Row μ :=
  ⟨b.ids[i.val],b.props[i.val],b.handlers[i.val],b.keys[i.val],b.initial[i.val],
    b.states[i.val],b.edges[i.val]⟩

/-- Restore row order when handing the whole table back to the arena. -/
def rows (b : Block μ) : Array (Row μ) := Array.ofFn b.get

/-- Preallocate each column and visit each source row once. -/
def split (rs : Array (Row μ)) : Block μ := rs.foldl push (start rs.size)

private theorem rows_push (b : Block μ) (r : Row μ) :
    (b.push r).rows = b.rows.push r := by
  apply Array.ext (by simp [rows,push])
  intro i h k
  by_cases hi : i < b.size
  · simp [rows,get,push,Array.getElem_push,hi]
  · have eq : i = b.size := by simp [rows] at k; omega
    subst i
    simp [rows,get,push,Array.getElem_push]

/-- Splitting then gathering preserves all fields, including functions. -/
theorem rows_split (rs : Array (Row μ)) : (split rs).rows = rs := by
  let inv := fun i (b : Block μ) => b.rows = rs.extract 0 i
  have h : inv rs.size (split rs) := by
    unfold split
    apply Array.foldl_induction inv
    · simp [inv,start,rows]
    intro i acc prev
    unfold inv at *
    rw [rows_push,prev,Array.extract_succ_right (Nat.zero_lt_succ _) i.isLt]
    rfl
  simpa only [inv,Array.extract_size] using h

end Block

/-- One window's column store. Well-formedness is erased from the executable. -/
structure Columns (μ : Type) where
  generation : Nat
  data : Block μ
  valid : WellFormed data.rows

namespace Columns

/-- Transpose a published arena without invalidating handles. -/
def ofArena (a : Arena μ) : Columns μ :=
  ⟨a.generation,Block.split a.rows,by rw [Block.rows_split]; exact a.valid⟩

/-- Reconstruct the row arena, preserving the current generation. -/
def toArena (c : Columns μ) : Arena μ := ⟨c.generation,c.data.rows,c.valid⟩

/-- Start a window lineage without a root. -/
def empty : Columns μ := ofArena TreeArena.empty

/-- Decode the complete retained tree. -/
def abs (c : Columns μ) : Option (Retained μ) := TreeArena.abs c.toArena

/-- Retire the previous generation without reconstructing its rows. -/
def replace (c : Columns μ) (next : Option (Retained μ)) : Columns μ :=
  ofArena (TreeArena.replace {TreeArena.empty with generation := c.generation} next)

/-- Traverse sibling positions using only the edge array. -/
def walkEdges (edges : Array (Array Nat)) (slot : Nat) : List Nat → Option Nat
  | [] => if slot < edges.size then some slot else none
  | i :: path =>
    match edges[slot]?.bind (fun children => children[i]?) with
    | none => none
    | some child => walkEdges edges child path

/-- Issue a generation-scoped handle for an existing path. -/
def handleAt (c : Columns μ) (path : List Nat) : Option Handle :=
  (walkEdges c.data.edges.toArray (c.data.size-1) path).map (Handle.mk c.generation)

/-- Gather a full payload only on a live, in-bounds request. -/
def resolve (c : Columns μ) (h : Handle) : Option (Row μ) :=
  if h.generation = c.generation then
    if ok : h.slot < c.data.size then some (c.data.get ⟨h.slot,ok⟩) else none
  else none

/-- Fetch the owner and current state without loading props, handlers or keys. -/
def owner (c : Columns μ) (h : Handle) : Option (NodeId × Value) :=
  if h.generation = c.generation then
    if ok : h.slot < c.data.size then some (c.data.ids[h.slot],c.data.states[h.slot]) else none
  else none

/-- Resolve callbacks without reading other columns. -/
def callbacks (c : Columns μ) (h : Handle) : Option (Handlers μ) :=
  if h.generation = c.generation then c.data.handlers.toArray[h.slot]? else none

/-- Follow a path and return the owning identity and state. -/
def stateAt (c : Columns μ) (path : List Nat) : Option (NodeId × Value) :=
  (c.handleAt path).bind c.owner

/-- A published column store and the keyed update's diagnostics. -/
structure Update (μ : Type) where
  columns : Columns μ
  warnings : Array Keyed.Duplicate

/-- Validate before reconstructing the old tree. Preserve keyed diagnostics
and publish the new columns only on success. -/
def checked (lim : Limits) (c : Columns μ) (v : Node μ) : Result (Update μ) := do
  v.validate lim
  let result := Keyed.run c.abs v
  return ⟨c.replace (some result.tree),result.warnings⟩

end Columns
end LeanGtk.TreeArena
