import LeanGtk.Tree.Reconcile
import LeanGtk.View.Map

/-! # Text and local file drop targets (Plan.md §4.6 H-4, §4.11 C-1, C-4)

Use the activation from a physical primary press to issue Cmd.startDrag.
A view with a target handler takes a drop on itself and on everything inside
it, and of several around the pointer the innermost gets it. A view that lies
over it without being inside it, as with overlay, blocks the drop. No payload is disclosed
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

/-- Register a local file target on each emitted root. It takes files dropped on the
view and on what is inside it, such as a label, unless a view in between has a handler
of its own. Only a completed validated list is delivered. -/
def ViewM.onFileDrop (v : ViewM μ PUnit) (receive : DroppedFiles → μ) : View μ :=
  v.mapNodes fun n => {n with handlers.onFileDrop := some receive}

/-- Receive the local grants alone, in source order. -/
def ViewM.onDropFiles (v : ViewM μ PUnit) (receive : Array FileDrop.Grant → μ) : View μ :=
  v.onFileDrop (fun drop => receive drop.files)

/-- Namespace form of the full file callback. -/
abbrev View.onFileDrop (v : View μ) (receive : DroppedFiles → μ) : View μ :=
  ViewM.onFileDrop v receive

/-- Namespace form of the grants-only callback. -/
abbrev View.onDropFiles (v : View μ) (receive : Array FileDrop.Grant → μ) : View μ :=
  ViewM.onDropFiles v receive

/-- Mapping messages preserves the registered file handler. -/
theorem Node.mapMessages_onFileDrop (n : Node μ) (f : μ → ν) :
    (n.mapMessages f).handlers.onFileDrop = n.handlers.onFileDrop.map (fun k => f ∘ k) := by
  rw [Node.mapMessages_eq]
  rfl

/-- Retaining the node still installs the latest handler. -/
theorem Reconcile.atPath_onFileDrop (resolve : Resolver μ) (old : Option (Retained μ))
    (n : Node μ) (p : IdPath) :
    (atPath resolve old n p).handlers.onFileDrop = n.handlers.onFileDrop := by
  rw [atPath]
  rfl

end LeanGtk
