import LeanGtk.Layout.Place
import LeanGtk.Event.HitTest
import LeanGtk.View.Builder
import LeanGtk.View.Environment
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives

/-! # In-window popovers and tooltips (Plan.md §4.6 H-1, R-PDF-6)

Use a window-local anchor from the presented tree. The stack is a real
clipped ZStack, so paint, focus, accessibility and hit testing see the
same ordered children. Supply the current logical window size on resize.
-/
namespace LeanGtk

/-- An open layer. Distinct keys preserve identities as sibling layers close.
Tooltips accept text only. There is no interactive subtree behind a tooltip label. -/
inductive Layer (μ : Type) where
  /-- A panel with its own controls next to `anchor`, a rectangle in window coordinates. Content
  taller than `size` scrolls. If `side` has too little room, the panel goes to the opposite side
  when that has more. -/
  | popover (key : String) (anchor : Rect) (size : Size) (content : ViewM μ PUnit)
      (side : Placement.Side := .below) (gap : Len := 4)
  /-- A short text next to `anchor`. It takes no pointer input, and is placed like a popover. -/
  | tooltip (key : String) (anchor : Rect) (size : Size) (title : String)
      (side : Placement.Side := .above) (gap : Len := 4)

namespace Layer
variable {μ : Type} {lim : Limits}

/-- Window-relative rectangle occupied by this layer. -/
def frame (window : Size) (direction : LayoutDirection) (layer : Layer μ) : Rect :=
  match layer with
  | .popover _ a s _ side gap | .tooltip _ a s _ side gap =>
    Placement.place (.ofOriginSize ⟨0,0⟩ window) a s side gap (direction == .rtl)

private def view (window : Size) (direction : LayoutDirection) (layer : Layer μ) : View μ :=
  let r := frame window direction layer
  let left := r.x0
  let right := window.w - r.x1
  let edges : EdgeInsets := {
    top := r.y0, bottom := window.h - r.y1
    leading := if direction == .rtl then right else left
    trailing := if direction == .rtl then left else right }
  let panel := fun (v : View μ) =>
    (v.frame (width := some r.width) (height := some r.height)).clipped
  match layer with
  | .popover key _ _ content .. =>
    -- The viewport takes hits in the panel's unused area. Its children are
    -- tested first. A tall menu can scroll even when its proposal shrinks.
    let body := content.frame (minWidth := r.width) (minHeight := r.height)
      (alignment := {horizontal := .leading,vertical := .top})
    (panel (ScrollView body)).background .surface |>.insets edges |>.id key
  | .tooltip key _ _ title .. =>
    -- Neither the frame nor its text and padding are default pointer targets.
    (panel ((Text title).font .caption |>.foreground .onAccent |>.padding 4))
      |>.background .accent |>.insets edges |>.disabled true |>.id key

/-- Compose layers back to front. The host supplies the same direction used
to choose the physical side. A transparent tooltip never hides a pointer target. -/
def stack (window : Size) (base : ViewM μ PUnit) (layers : Array (Layer μ))
    (direction : LayoutDirection := .ltr) : View μ :=
  let content := base.frame (width := some window.w) (height := some window.h)
    (alignment := {horizontal := .leading,vertical := .top})
  (ZStack (alignment := {horizontal := .leading,vertical := .top}) do
    content
    for layer in layers do view window direction layer)
    |>.clipped |>.environment .layoutDirection direction

/-- Actual paint order of a band of sibling layers, retaining the stack root
in every hit path for ancestor clip and visibility checks. -/
def targets (root : LaidOut μ lim) (layers : List (LaidOut μ lim)) : List (HitTarget μ lim) :=
  layers.flatMap fun layer => HitTarget.paintOrder layer [root]

/-- Search the same presented tree that the ordinary input router uses. -/
def hit (root : LaidOut μ lim) (p : Point)
    (accept : Retained μ → Bool := HitTarget.defaultAccept) : Option (HitTarget μ lim) :=
  hitTest root p accept

/-- The last layers are always searched before the lower layers. Only when
none can receive this point can a lower layer or the stack root win. -/
theorem hit_split (root : LaidOut μ lim) (p : Point) (accept : Retained μ → Bool)
    (back front : List (LaidOut μ lim)) (h : root.children.toList = back ++ front) :
    hit root p accept =
      ((targets root front).reverse.find? (HitTarget.accepts accept p)).or
        ((⟨root,[]⟩ :: targets root back).reverse.find? (HitTarget.accepts accept p)) := by
  have order : HitTarget.paintOrder root =
      (⟨root,[]⟩ :: targets root back) ++ targets root front := by
    rw [HitTarget.paintOrder]
    simp [targets,h]
  rw [hit,hitTest,HitTarget.frontToBack_eq,order,List.reverse_append,List.find?_append]

end Layer
end LeanGtk
