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

/-- Visible preorder in a single pass. Keys must distinguish all visible
entries because the flattened rows are siblings in the scroll viewport. -/
def rows [Storable κ] (roots : Array (OutlineNode α)) (key : α → κ) (title : α → String)
    (expanded : α → Binding Bool μ) (onLeaf : α → μ) : Array (Node μ) :=
  roots.foldl (fun acc root => visit key title expanded onLeaf root 0 acc) #[]

end OutlineGroup

/-- A scrollable tree of individually keyed disclosure and leaf buttons. -/
def OutlineGroup [Storable κ] (roots : Array (OutlineNode α)) (key : α → κ)
    (title : α → String) (expanded : α → Binding Bool μ) (onLeaf : α → μ)
    (label : String := "Outline") : View μ :=
  ListView.rows label (OutlineGroup.rows roots key title expanded onLeaf)

end LeanGtk
