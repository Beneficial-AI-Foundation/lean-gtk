import LeanGtk.Widgets.List

/-! # Disclosure controls and eager tree rows (Plan.md §4.7 V-3, §4.9 X-4, X-8, §5.5)

The header is a single button with an explicit expanded state. Collapsed
descendants are absent from layout, painting, keyboard traversal and the
accessibility tree. The expansion binding remains owned by the caller.
-/

namespace LeanGtk

variable {μ α κ : Type}

/-- Branch header usable as a single outline row. Right and left request
expansion and collapse through the same adjustment route as assistive actions. -/
def DisclosureGroup.header (title : String) (expanded : Binding Bool μ) : View μ :=
  let name := if title.trimAscii.isEmpty then "Details" else title
  let adjust := fun a => match a with
    | Adjustment.increment => if expanded.get then none else some (expanded.set true)
    | .decrement => if expanded.get then some (expanded.set false) else none
    | _ => none
  .emit {kind := .button
         props := {label := (if expanded.get then "[-] " else "[+] ") ++ name
                   accessibilityLabel := some name, accessibilityRole := some .disclosure
                   buttonStyle := some .plain, expanded := some expanded.get}
         handlers := {onTap := some (expanded.set (!expanded.get)),onAdjust := some adjust}}

/-- A controlled disclosure with one optional indented content block. -/
def DisclosureGroup (title : String) (expanded : Binding Bool μ)
    (content : ViewM μ PUnit) : View μ :=
  let heading := (DisclosureGroup.header title expanded).one
  let children := if expanded.get then
      #[heading,((VStack content (alignment := .leading)).insets {leading := 16}).one]
    else #[heading]
  .emit {kind := .vstack,children,props := {spacing := 4,alignment := {horizontal := .leading}}}

/-- The visible disclosure state and the next activation agree. -/
theorem DisclosureGroup.snapshot (title : String) (b : Binding Bool μ) :
    let n := (header title b).one
    n.props.expanded = some b.get ∧ n.handlers.onTap = some (b.set (!b.get)) :=
  ⟨rfl,rfl⟩

/-- Collapsing removes descendants from the actual emitted tree. -/
theorem DisclosureGroup.collapsed (title : String) (b : Binding Bool μ)
    (content : ViewM μ PUnit) (h : b.get = false) :
    (DisclosureGroup title b content).one.children = #[(header title b).one] := by
  simp only [DisclosureGroup,h,Bool.false_eq_true,↓reduceIte]
  rfl

/-- A finite tree with application data at every branch and leaf. -/
structure OutlineNode (α : Type) where
  /-- The application's data for this row. -/
  value : α
  /-- The rows below it. A node without children is a leaf. -/
  children : Array (OutlineNode α) := #[]

namespace OutlineGroup

/-- Render one visible entry, preserving its model key through indentation. -/
def row [Storable κ] (key : α → κ) (title : α → String) (expanded : α → Binding Bool μ)
    (onLeaf : α → μ) (node : OutlineNode α) (depth : Nat) : Node μ :=
  let v := node.value
  let control := if node.children.isEmpty then Button.plain (title v) (onLeaf v)
    else DisclosureGroup.header (title v) (expanded v)
  (ListRow control (.ofPx (16 * depth))).one.keyed (key v)

private def visit [Storable κ] (key : α → κ) (title : α → String)
    (expanded : α → Binding Bool μ) (onLeaf : α → μ) (node : OutlineNode α)
    (depth : Nat) (rows : Array (Node μ)) : Array (Node μ) :=
  let rows := rows.push (row key title expanded onLeaf node depth)
  if node.children.isEmpty || !(expanded node.value).get then rows else
  node.children.attach.foldl (fun acc child =>
    visit key title expanded onLeaf child.val (depth+1) acc) rows
termination_by sizeOf node
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases node
  simp at h ⊢
  omega

private theorem visit_eq [Storable κ] (key : α → κ) (title : α → String)
    (expanded : α → Binding Bool μ) (onLeaf : α → μ) (node : OutlineNode α) (depth : Nat)
    (rows : Array (Node μ)) :
    visit key title expanded onLeaf node depth rows =
      let rows := rows.push (row key title expanded onLeaf node depth)
      if node.children.isEmpty || !(expanded node.value).get then rows else
      node.children.foldl (fun acc child => visit key title expanded onLeaf child (depth+1) acc) rows := by
  rw [visit]
  simp only [Array.foldl_attach (f := fun acc child => visit key title expanded onLeaf child (depth+1) acc)]

-- Put children before the rest of the work.
private def before (children : Array (OutlineNode α)) (depth : Nat) (rest : List (OutlineNode α × Nat)) :
    List (OutlineNode α × Nat) :=
  children.foldr (fun c rest => (c,depth) :: rest) rest

private theorem before_eq (children : Array (OutlineNode α)) (depth : Nat)
    (rest : List (OutlineNode α × Nat)) :
    before children depth rest = children.toList.map (·,depth) ++ rest := by
  rw [before,← Array.foldr_toList,Walk.foldr_cons]

-- The rows still to come wait in a list, nearest first. Data of an application can have any depth, and nothing
-- checks it before. The rows themselves are siblings.
private def walk [Storable κ] (key : α → κ) (title : α → String) (expanded : α → Binding Bool μ)
    (onLeaf : α → μ) : List (OutlineNode α × Nat) → Array (Node μ) → Array (Node μ)
  | [],rows => rows
  | (node,depth) :: rest,rows =>
    let rows := rows.push (row key title expanded onLeaf node depth)
    if node.children.isEmpty || !(expanded node.value).get then walk key title expanded onLeaf rest rows else
    walk key title expanded onLeaf (before node.children (depth+1) rest) rows
termination_by todo => (todo.map fun x => sizeOf x.1).sum
decreasing_by
  · cases node; simp; omega
  · have : (node.children.toList.map fun x => sizeOf x).sum < sizeOf node.children :=
      Walk.sum_sizeOf_lt node.children
    rw [before_eq,List.map_append,List.sum_append,List.map_map]
    simp only [List.map_cons,List.sum_cons,Function.comp_def]
    cases node
    simp only [OutlineNode.mk.sizeOf_spec]
    dsimp only at this
    omega

private theorem walk_eq [Storable κ] (key : α → κ) (title : α → String) (expanded : α → Binding Bool μ)
    (onLeaf : α → μ) (todo : List (OutlineNode α × Nat)) (rows : Array (Node μ)) :
    walk key title expanded onLeaf todo rows =
      todo.foldl (fun acc x => visit key title expanded onLeaf x.1 x.2 acc) rows := by
  induction todo, rows using walk.induct key title expanded onLeaf with
  | case1 rows => rw [walk]; rfl
  | case2 node depth rest rows next leaf ih =>
    rw [walk,ite_eq_left leaf,ih,List.foldl_cons,visit_eq]
    simp only [leaf,↓reduceIte,next]
  | case3 node depth rest rows next open' ih =>
    rw [walk,ite_eq_right open',ih,List.foldl_cons,visit_eq]
    simp only [open',Bool.false_eq_true,↓reduceIte,next]
    rw [before_eq,List.foldl_append,List.foldl_map,← Array.foldl_toList]

/-- `rows` in constant stack: the entries still to come wait in a list. -/
def rowsWalk [Storable κ] (roots : Array (OutlineNode α)) (key : α → κ) (title : α → String)
    (expanded : α → Binding Bool μ) (onLeaf : α → μ) : Array (Node μ) :=
  walk key title expanded onLeaf (before roots 0 []) #[]

/-- Visible preorder in a single pass. Keys must distinguish all visible
entries because the flattened rows are siblings in the scroll viewport. -/
def rows [Storable κ] (roots : Array (OutlineNode α)) (key : α → κ) (title : α → String)
    (expanded : α → Binding Bool μ) (onLeaf : α → μ) : Array (Node μ) :=
  roots.foldl (fun acc root => visit key title expanded onLeaf root 0 acc) #[]

/-- Compiled code lists an outline of any depth in constant stack. -/
@[csimp] theorem rows_eq_rowsWalk : @rows = @rowsWalk := by
  funext μ α κ _ roots key title expanded onLeaf
  rw [rowsWalk,walk_eq,before_eq,List.append_nil,List.foldl_map,rows,← Array.foldl_toList]

instance : Nested (OutlineNode α) where
  kids n := n.children.toList
  ends := ⟨sizeOf,fun n c mem => by
    have h := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp mem)
    cases n
    simp at h ⊢
    omega⟩

private theorem visit_size [Storable κ] (key : α → κ) (title : α → String) (expanded : α → Binding Bool μ)
    (onLeaf : α → μ) (node : OutlineNode α) (depth : Nat) (rows : Array (Node μ)) :
    (visit key title expanded onLeaf node depth rows).size ≤ rows.size + Nested.nodes node := by
  induction node using Nested.induct generalizing depth rows with | step node ih =>
  rw [visit_eq,Nested.nodes_eq]
  dsimp only
  split
  · rw [Array.size_push]; omega
  rw [← Array.foldl_toList]
  have all (cs : List (OutlineNode α)) (sub : ∀ c ∈ cs, c ∈ Nested.kids node) (acc : Array (Node μ)) :
      (cs.foldl (fun acc c => visit key title expanded onLeaf c (depth+1) acc) acc).size ≤
        acc.size + (cs.map Nested.nodes).sum := by
    induction cs generalizing acc with
    | nil => simp
    | cons c cs more =>
      have one := ih c (sub c (by simp)) (depth+1) acc
      have rest := more (fun x mem => sub x (List.mem_cons_of_mem _ mem))
        (visit key title expanded onLeaf c (depth+1) acc)
      rw [List.foldl_cons,List.map_cons,List.sum_cons]
      omega
  have := all node.children.toList (fun _ mem => mem) (rows.push (row key title expanded onLeaf node depth))
  rw [Array.size_push] at this
  change _ ≤ rows.size + (1 + (node.children.toList.map Nested.nodes).sum)
  omega

/-- There is at most one row for each entry. -/
theorem rows_size [Storable κ] (roots : Array (OutlineNode α)) (key : α → κ) (title : α → String)
    (expanded : α → Binding Bool μ) (onLeaf : α → μ) :
    (rows roots key title expanded onLeaf).size ≤ (roots.toList.map Nested.nodes).sum := by
  rw [rows,← Array.foldl_toList]
  suffices ∀ (xs : List (OutlineNode α)) (acc : Array (Node μ)),
      (xs.foldl (fun acc root => visit key title expanded onLeaf root 0 acc) acc).size ≤
        acc.size + (xs.map Nested.nodes).sum by simpa using this roots.toList #[]
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro acc
    have one := visit_size key title expanded onLeaf x 0 acc
    have rest := ih (visit key title expanded onLeaf x 0 acc)
    rw [List.foldl_cons,List.map_cons,List.sum_cons]
    omega

end OutlineGroup

/-- A scrollable tree of individually keyed disclosure and leaf buttons. -/
def OutlineGroup [Storable κ] (roots : Array (OutlineNode α)) (key : α → κ)
    (title : α → String) (expanded : α → Binding Bool μ) (onLeaf : α → μ)
    (label : String := "Outline") : View μ :=
  ListView.rows label (OutlineGroup.rows roots key title expanded onLeaf)

end LeanGtk
