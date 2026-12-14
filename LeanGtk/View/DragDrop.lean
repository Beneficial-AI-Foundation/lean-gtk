import LeanGtk.Tree.Reconcile
import LeanGtk.View.Map

/-! # Internal text drop targets (Plan.md §4.6 H-4, §4.11 C-1, C-4)

Use the activation from a physical primary press to issue Cmd.startDrag.
Attach the target handler directly to the foremost visible leaf under the
release. A covering decoration blocks the drop. No payload is disclosed
for hover, cancellation, a rejected release or a protected target.
-/

namespace LeanGtk

variable {μ ν : Type}

/-- Accept internal text at each emitted root. The handler receives the
source and target identities and window position at completion. -/
def ViewM.onDrop (v : ViewM μ PUnit) (receive : TextDrop → μ) : View μ :=
  v.mapNodes fun n => {n with handlers.onDrop := some receive}

/-- Accept the text alone when the application needs no geometry. -/
def ViewM.onDropText (v : ViewM μ PUnit) (receive : String → μ) : View μ :=
  v.onDrop (fun drop => receive drop.text)

/-- Namespace form of the complete text drop callback. -/
abbrev View.onDrop (v : View μ) (receive : TextDrop → μ) : View μ := ViewM.onDrop v receive

/-- Namespace form of the text-only callback. -/
abbrev View.onDropText (v : View μ) (receive : String → μ) : View μ := ViewM.onDropText v receive

/-- A mapped target postcomposes its original completion message. -/
theorem Node.mapMessages_onDrop (n : Node μ) (f : μ → ν) :
    (n.mapMessages f).handlers.onDrop = n.handlers.onDrop.map (fun k => f ∘ k) := by
  rw [Node.mapMessages_eq]
  rfl

/-- An identity match installs the latest drop registration. -/
theorem Reconcile.atPath_onDrop (resolve : Resolver μ) (old : Option (Retained μ))
    (n : Node μ) (p : IdPath) :
    (atPath resolve old n p).handlers.onDrop = n.handlers.onDrop := by
  rw [atPath]
  rfl

end LeanGtk
