import LeanGtk.Widgets.Button
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers

/-! # Typed stack navigation (Plan.md §4.7 V-2, §4.9 X-2, §7 phase 10)

The bound path excludes the root. Only the active destination is mounted,
so inactive pages cannot receive events. Keep persistent page state in the
model. The complete path identifies the active page even on repeated pushes.
-/

namespace LeanGtk
variable {α μ : Type}

/-- A link appends one typed route to the path at the time of presentation. -/
def NavigationLink (title : String) (path : Binding (Array α) μ) (destination : α) : View μ :=
  Button.standard title (path.set (path.get.push destination))

/-- Reversing a link's push recovers the previous path, including repeats. -/
theorem NavigationStack.pop_push (path : Array α) (next : α) :
    (path.push next).pop = path := by simp

/-- Show the root for an empty path. A nonempty path always has one Back
button above the page selected by its final route. -/
def NavigationStack [Storable α] (path : Binding (Array α) μ) (root : ViewM μ PUnit)
    (destination : α → ViewM μ PUnit) (backTitle : String := "Back") : View μ :=
  let controls : ViewM μ PUnit := match path.get.back? with
    | none => pure ⟨⟩
    | some _ => (Button.standard backTitle (path.set path.get.pop)).id "back"
  let page := match path.get.back? with
    | none => root
    | some route => destination route
  let slot := (Node.group page.nodes).keyed path.get
  .emit {kind := .vstack, props := {spacing := 8,alignment := {horizontal := .leading}}
         children := controls.nodes.push slot}

end LeanGtk
