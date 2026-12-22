import LeanGtk.Widgets.ScrollView
import LeanGtk.Widgets.Button
import LeanGtk.View.ForEach

/-! # Eager keyed lists (Plan.md §4.7 V-3, §4.9 X-1, §5.3–§5.5)

Every item owns a keyed list-item row in the scroll viewport. The ordinary
reconciler therefore handles row moves and reports duplicate keys exactly
as it does for ForEach. All rows participate in measurement, even offscreen.
-/

namespace LeanGtk

variable {ρ α κ μ : Type}

/-- A list row wraps the entire emitted block. Its leading inset also supports
tree indentation without changing the identity of the wrapped controls. -/
def ListRow (content : ViewM μ PUnit) (indent : Len := 0) : View μ :=
  .emit { kind := .padding
          props := {padding := ⟨4,8 + max 0 indent,4,8⟩,accessibilityRole := some .listItem}
          children := #[content.one] }

/-- Construct the list viewport directly over a collection of prepared rows. -/
def ListView.rows (label : String) (rows : Array (Node μ)) : View μ :=
  .emit { kind := .scrollView, children := rows
          props := {clipped := true, accessibilityRole := some .list
                    accessibilityLabel := some (if label.trimAscii.isEmpty then "List" else label)} }

/-- A keyed, eagerly materialized list. Qualify with View to keep Lean's List
type available. The final item builder may emit any number of controls. -/
def View.List [ForIn Id ρ α] [Storable κ] (items : ρ) (key : α → κ)
    (content : α → ViewM μ PUnit) (label : String := "List") : View μ :=
  ListView.rows label (ForEach items key (fun item => ListRow (content item))).one.children

/-- Unqualified spelling of View.List. -/
def ListView [ForIn Id ρ α] [Storable κ] (items : ρ) (key : α → κ)
    (content : α → ViewM μ PUnit) (label : String := "List") : View μ :=
  View.List items key content label

/-- A single-choice list keyed by the same stable value held in the binding.
The selected row carries both a visible mark and the exposed checked state. -/
def ListView.selectable [ForIn Id ρ α] [Storable κ] [DecidableEq κ]
    (items : ρ) (key : α → κ) (selection : Binding κ μ) (title : α → String)
    (label : String := "List") : View μ :=
  ListView items key (fun item =>
    let value := key item
    let active := decide (value = selection.get)
    let name := Button.title (title item)
    .emit {kind := .button
           props := {label := (if active then "(o) " else "( ) ") ++ name
                     checked := some active, accessibilityRole := some .radioButton
                     accessibilityLabel := some name
                     buttonStyle := some (if active then .prominent else .standard)}
           handlers := {onTap := some (selection.set value)}}) label

/-- The viewport keeps exactly the keyed rows in iteration order. -/
theorem ListView.rows_eq [ForIn Id ρ α] [Storable κ] (items : ρ) (key : α → κ)
    (content : α → ViewM μ PUnit) (label : String) :
    (ListView items key content label).one.children =
      (ForEach items key (fun item => ListRow (content item))).one.children := rfl

end LeanGtk
