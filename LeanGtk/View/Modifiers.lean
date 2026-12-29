import LeanGtk.View.Animation

/-!
# View modifiers (Plan.md §5.2, §5.4–§5.5)

A property modifier affects each root emitted by its receiver. Structural modifiers
use the receiver as a single child, grouping multiple roots without changing their
order. Apply `.id` to the outermost view whose identity should be stable.
-/

namespace LeanGtk.ViewM

variable {μ : Type}

private def props (v : ViewM μ PUnit) (f : NodeProps → NodeProps) : View μ :=
  v.mapNodes fun n => { n with props := f n.props }

/-- Wrap the block in directional edge insets. -/
def insets (v : ViewM μ PUnit) (edges : EdgeInsets) : View μ :=
  .emit { kind := .padding, props := { padding := edges }, children := #[v.one] }

/-- Request the same inset on all four sides. -/
def padding (v : ViewM μ PUnit) (distance : Len) : View μ :=
  v.insets (.uniform distance)

/-- Align the block inside fixed dimensions or a minimum and maximum range. -/
def frame (v : ViewM μ PUnit) (width height : Option Len := none)
    (minWidth minHeight : Len := 0) (maxWidth maxHeight : FrameLimit := .natural)
    (alignment : Alignment := .center) : View μ :=
  let frame : Frame := { width, height, minWidth, minHeight, maxWidth, maxHeight, alignment }
  .emit { kind := .frame, props := { frame }, children := #[v.one] }

/-- Set the background fill of each emitted node. -/
def background (v : ViewM μ PUnit) (color : ColorValue) : View μ :=
  v.props fun p => match color with
    | .fixed c => { p with background := some c, backgroundToken := none }
    | .token t => { p with background := none, backgroundToken := some t }

/-- Set the foreground color of each emitted node. -/
def foreground (v : ViewM μ PUnit) (color : ColorValue) : View μ :=
  v.props fun p => match color with
    | .fixed c => { p with foreground := some c, foregroundToken := none }
    | .token t => { p with foreground := none, foregroundToken := some t }

/-- Select a semantic font for the block. -/
def font (v : ViewM μ PUnit) (style : Font) : View μ :=
  v.props fun p => { p with font := some style }

/-- Request equal advances for digits. -/
def monospacedDigits (v : ViewM μ PUnit) : View μ :=
  v.props fun p => { p with monospacedDigits := true }

/-- Store normalized opacity, saturated to [0,1] and rounded to the nearest byte. -/
def opacity (v : ViewM μ PUnit) (amount : Rat) : View μ :=
  let alpha := (roundHalf (255 * min 1 (max 0 amount))).toNat.toUInt8
  v.props fun p => { p with opacity := alpha }

/-- Hide drawing while retaining the node's layout slot. -/
def hidden (v : ViewM μ PUnit) (flag : Bool := true) : View μ :=
  v.props fun p => { p with hidden := flag }

/-- Give the mouse pointer this shape while it is over the block. The innermost view that names a
shape wins. While a button is held, the view that was pressed decides, wherever the pointer is. -/
def pointer (v : ViewM μ PUnit) (shape : PointerShape) : View μ :=
  v.props fun p => { p with pointer := some fun _ => some shape }

/-- Choose the shape of the mouse pointer by its place, for a view that draws several things itself.
The place is in logical pixels from the upper left corner of the view. Where `shape` says `none`, the
views around this one decide. While a button is held on this view, places outside its frame are asked
for too. -/
def pointerAt (v : ViewM μ PUnit) (shape : Point → Option PointerShape) : View μ :=
  v.props fun p => { p with pointer := some shape }

/-- Mark the node unavailable for interaction. Its handlers remain part of the view. -/
def disabled (v : ViewM μ PUnit) (flag : Bool := true) : View μ :=
  v.props fun p => { p with disabled := flag }

/-- Clip descendant drawing to the node bounds. -/
def clipped (v : ViewM μ PUnit) (flag : Bool := true) : View μ :=
  v.props fun p => { p with clipped := flag }

/-- Paint an aligned decoration after the primary block. -/
def overlay (v : ViewM μ PUnit) (decoration : ViewM μ PUnit)
    (alignment : Alignment := .center) : View μ :=
  .emit { kind := .overlay, props := { alignment }, children := #[v.one, decoration.one] }

/-- Paint a view behind the primary block, retaining back-to-front order. -/
def backgroundView (v : ViewM μ PUnit) (decoration : ViewM μ PUnit)
    (alignment : Alignment := .center) : View μ :=
  .emit { kind := .background, props := { alignment }, children := #[decoration.one, v.one] }

/-- Assign a serializable sibling key once to the whole block. -/
def id {α : Type} [Storable α] (v : ViewM μ PUnit) (key : α) : View μ :=
  .emit (v.one.keyed key)

/-- Replace the spoken label. -/
def accessibilityLabel (v : ViewM μ PUnit) (label : String) : View μ :=
  v.props fun p => { p with accessibilityLabel := some label }

/-- Register the message sent on activation. A tap on a view lasts at most 250 ms and moves at most 8
pixels. A button has no such limits: it acts whenever the mouse button is released over it. -/
def onTap {α : Type} [TapAction α μ] (v : ViewM μ PUnit) (action : α) : View μ :=
  v.mapNodes fun n => n.withTap action

/-- Register a handler receiving true on entry and false on exit. -/
def onHover (v : ViewM μ PUnit) (handler : Bool → μ) : View μ :=
  v.mapNodes fun n => { n with handlers := { n.handlers with onHover := some handler } }

/-- Register a handler for the pinch gesture of a trackpad. The innermost view under the mouse pointer
that has one gets the whole gesture: `began`, any number of `changed`, and always one `ended` or
`cancelled`, also if the window loses the focus or the view goes away. The place is in logical pixels
from the upper left corner of the view. `MagnifyEvent.zoom` gives the new scale.

A view does not get clicks, hover or scrolling by this. A pinch that begins while a mouse button is
held goes to nobody. -/
def onMagnify (v : ViewM μ PUnit) (handler : MagnifyEvent → μ) : View μ :=
  v.mapNodes fun n => { n with handlers := { n.handlers with onMagnify := some handler } }

end LeanGtk.ViewM
