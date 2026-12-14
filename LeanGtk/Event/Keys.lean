/-! # Keyboard events (Plan.md §4.6 H-3, H-7, §5.7)

The physical code is retained alongside the logical key. Text input arrives on a
separate channel so shortcut handling need not reinsert a key's printable label.
-/

namespace LeanGtk

/-- Modifier and lock state attached to a key or pointer sample. -/
structure Modifiers where
  shift : Bool := false
  control : Bool := false
  alt : Bool := false
  «meta» : Bool := false
  capsLock : Bool := false
  numLock : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Layout-dependent meaning of a key. Keep unrecognized symbols for raw subscribers. -/
inductive LogicalKey where
  | character (value : Char)
  | enter | escape | space | tab | backspace | delete | insert
  | left | right | up | down | home | «end» | pageUp | pageDown
  | shift | control | alt | «meta» | capsLock | numLock
  | function (number : Nat)
  | other (symbol : UInt32)
  deriving DecidableEq, Repr, Inhabited

/-- An opt-in local Compose key is processed by the focused editor in
the physical event's own dispatch. It has no separate text companion.
A continuation can never start a sequence on a replacement editor. -/
inductive CompositionKey where
  | plain | start | continuation
  deriving DecidableEq, Repr, Inhabited

/-- One physical key transition. Auto-repeat presses are explicitly distinguishable. -/
structure KeyEvent where
  physical : UInt32
  logical : LogicalKey
  down : Bool
  modifiers : Modifiers := {}
  «repeat» : Bool := false
  composition : CompositionKey := .plain
  deriving DecidableEq, Repr, Inhabited

end LeanGtk
