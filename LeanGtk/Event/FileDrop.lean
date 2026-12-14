import LeanGtk.Core.FileDrop
import LeanGtk.Event.DragDrop

/-! # File drop geometry and target lifetime (Plan.md §4.11 C-4) -/

namespace LeanGtk.FileDrop

/-- Platform-independent file notification for one retained node lifetime. -/
structure Drop (lim : Limits) where
  target : Lifecycle.Owner
  position : Point
  payload : Payload lim
  deriving DecidableEq, Repr

/-- The same acceptance and foremost-layer policy as internal drops. -/
def targetAt {μ : Type} {lim : Limits} (ctx : Grab.Context μ lim) (accept : DragDrop.Accept)
    (point : Point) : Option Lifecycle.Owner :=
  DragDrop.targetAt ctx accept .files point

end LeanGtk.FileDrop
