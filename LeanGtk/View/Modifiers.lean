import LeanGtk.View.Basic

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

/-- Register the message sent on activation. -/
def onTap (v : ViewM μ PUnit) (action : μ) : View μ :=
  v.mapNodes fun n => { n with handlers := { n.handlers with onTap := some action } }

/-- Register a handler receiving true on entry and false on exit. -/
def onHover (v : ViewM μ PUnit) (handler : Bool → μ) : View μ :=
  v.mapNodes fun n => { n with handlers := { n.handlers with onHover := some handler } }

end LeanGtk.ViewM
