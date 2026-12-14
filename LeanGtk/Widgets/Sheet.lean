import LeanGtk.Event.ModalScope
import LeanGtk.Widgets.Layer

/-! # Modal sheets (Plan.md §4.6 H-5, R-PDF-6)

Compose the visible window first and add only the front sheet here. For
nested dialogs, the previous sheet becomes part of the disabled base.
Use the presented sheet root for focus and the same window size for layout.
-/

namespace LeanGtk

variable {μ : Type} {lim : Limits}

private def middle (total extent : Len) : Len := ⟨(total.units - extent.units) / 2⟩

/-- A centered, clipped and scrollable modal panel. Disable a fresh wrapper
around every background sibling without changing the model's own flags.
Choose a new key when changing the meaning of a default action. -/
def Sheet (window : Size) (base : ViewM μ PUnit) (key : String) (size : Size)
    (content : ViewM μ PUnit) (direction : LayoutDirection := .ltr) : View μ :=
  let x := middle window.w size.w
  let y := middle window.h size.h
  let anchor : Rect := ⟨x,y,x + size.w,y⟩
  let background := (base.frame (width := some window.w) (height := some window.h)).disabled
  Layer.stack window background #[.popover ("sheet:" ++ key) anchor size content .below 0] direction

/-- The front child of the presented two-layer sheet. If the presentation
has already changed, a missing panel closes access to all controls. -/
def Sheet.front (root : LaidOut μ lim) : Option (LaidOut μ lim) := root.children[1]?

/-- For a window's routing and accessibility policies with an open sheet. -/
def Sheet.focusable (root : LaidOut μ lim) (accept : Retained μ → Bool := Focus.defaultFocusable) :
    Retained μ → Bool :=
  ModalScope.restrict (front root) accept

/-- The same focus order as routing with Sheet.focusable installed. -/
def Sheet.scope (root : LaidOut μ lim) (accept : Retained μ → Bool := Focus.defaultFocusable) :
    Focus.Scope :=
  ModalScope.active root (front root) accept

end LeanGtk
