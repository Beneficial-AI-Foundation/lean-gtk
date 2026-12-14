import LeanGtk.Tree.Reconcile
import LeanGtk.View.Map

/-! # Declarative drag gestures (Plan.md §4.6 H-4 and H-6, §4.7 V-8, §5.6)

A drag competes in the target's exclusive arena after any host recognizers.
Use the displacement from the original press to position a moving card even
when its own presented bounds have changed. A short press can still tap.
-/

namespace LeanGtk

variable {μ ν : Type}

/-- Receive the total window-space displacement on each recognized motion.
The default threshold is three logical pixels. A nonpositive threshold claims
the primary press immediately, suppressing taps even without movement. -/
def Drag.onChanged (changed : Point → μ) (minimumDistance : Len := 3) : DragGesture μ :=
  {changed,minimumDistance}

/-- Receive the final displacement on a matching physical release, even
when the threshold was first reached at that release. Cancellation is silent. -/
def DragGesture.onEnded (g : DragGesture μ) (ended : Point → μ) : DragGesture μ :=
  {g with ended := some ended}

/-- Register a drag on each emitted root, replacing any previous drag there.
The nearest declaration on the hit path participates in recognition. -/
def ViewM.gesture (v : ViewM μ PUnit) (g : DragGesture μ) : View μ :=
  v.mapNodes fun n => {n with handlers.drag := some g}

/-- Namespace form of the drag modifier. -/
abbrev View.gesture (v : View μ) (g : DragGesture μ) : View μ := ViewM.gesture v g

/-- Mapping preserves both callbacks and the threshold on every node. -/
theorem Node.mapMessages_drag (n : Node μ) (f : μ → ν) :
    (n.mapMessages f).handlers.drag = n.handlers.drag.map (DragGesture.map f) := by
  rw [Node.mapMessages_eq]
  rfl

/-- Reconciliation always supplies the newest declaration's callbacks. -/
theorem Reconcile.atPath_drag (resolve : Resolver μ) (old : Option (Retained μ))
    (n : Node μ) (p : IdPath) :
    (atPath resolve old n p).handlers.drag = n.handlers.drag := by
  rw [atPath]
  rfl

end LeanGtk
