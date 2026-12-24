import LeanGtk.Core.Color

/-! # Semantic colors and control styles (Plan.md §4.9 X-5, §5.5) -/

namespace LeanGtk

/-- Palette slots, resolved at each node using its presentation environment. -/
inductive ColorToken where
  /-- Background of the window. -/
  | canvas
  /-- Background of panels and other content areas. -/
  | surface
  /-- Fill of a standard button. -/
  | control
  /-- Fill of a text field. -/
  | field
  /-- Normal text. -/
  | primary
  /-- Less important text, and text of disabled buttons. -/
  | secondary
  /-- Highlighted text, and the fill of a prominent button. -/
  | accent
  /-- Text on an accent fill. -/
  | onAccent
  /-- Text that reports success. -/
  | positive
  /-- Text of an action that destroys something. -/
  | destructive
  /-- Edges of controls, and dividers. -/
  | boundary
  /-- The ring around the control with the keyboard focus. -/
  | focusRing
  deriving DecidableEq, Repr, Inhabited

/-- Accept explicit premultiplied color values as well as adaptive palette slots. -/
inductive ColorValue where
  /-- This color in every theme. -/
  | fixed (color : Rgba)
  /-- The theme's color for this role. -/
  | token (slot : ColorToken)
  deriving DecidableEq, Repr

instance : Coe Rgba ColorValue := ⟨ColorValue.fixed⟩
instance : Coe ColorToken ColorValue := ⟨ColorValue.token⟩

namespace ColorValue

/-- Preserve RGB literal spelling on color-taking view modifiers. -/
def ofRgb (r g b : UInt8) : ColorValue := .fixed (.ofRgb r g b)
/-- Transparent fill. -/
def transparent : ColorValue := .fixed .transparent
/-- Window background. -/
def canvas : ColorValue := .token .canvas
/-- Content surface. -/
def surface : ColorValue := .token .surface
/-- Standard control fill. -/
def control : ColorValue := .token .control
/-- Editable field fill. -/
def field : ColorValue := .token .field
/-- Default text. -/
def primary : ColorValue := .token .primary
/-- Supporting text. -/
def secondary : ColorValue := .token .secondary
/-- Accent foreground or prominent control fill. -/
def accent : ColorValue := .token .accent
/-- Foreground for the accent fill. -/
def onAccent : ColorValue := .token .onAccent
/-- Positive status text. -/
def positive : ColorValue := .token .positive
/-- Destructive action text. -/
def destructive : ColorValue := .token .destructive
/-- Visible control edge. -/
def boundary : ColorValue := .token .boundary
/-- Keyboard focus indicator. -/
def focusRing : ColorValue := .token .focusRing

end ColorValue

/-- Stable button appearance independent of action or identity. -/
inductive ButtonStyle where
  /-- Normal text on a neutral fill with an edge. -/
  | standard
  /-- Filled with the tint, for the main action. -/
  | prominent
  /-- Text in the tint, without fill or edge. -/
  | plain
  /-- Warning text on the neutral fill, for an action that destroys something. -/
  | destructive
  deriving DecidableEq, Repr, Inhabited

/-- Contrast requirement of a foreground and its immediate background. -/
inductive ContrastUse where
  | text | largeText | boundary
  deriving DecidableEq, Repr, Inhabited

/-- A declared foreground and background pairing audited by X-5. -/
structure ColorPair where
  foreground : ColorToken
  background : ColorToken
  usage : ContrastUse := .text
  deriving DecidableEq, Repr

end LeanGtk
