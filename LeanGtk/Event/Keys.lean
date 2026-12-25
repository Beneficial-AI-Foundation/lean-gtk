/-! # Keyboard events (Plan.md §4.6 H-3, H-7, §5.7)

The physical code is retained alongside the logical key. Text input arrives on a
separate channel so shortcut handling need not reinsert a key's printable label.
-/

namespace LeanGtk

/-- Modifier and lock state attached to a key or pointer sample. -/
structure Modifiers where
  /-- Shift is held. -/
  shift : Bool := false
  /-- Control is held. -/
  control : Bool := false
  /-- Alt is held. On macOS this is Option. -/
  alt : Bool := false
  /-- Meta (Super) is held. On macOS this is Command. -/
  «meta» : Bool := false
  /-- Caps Lock is on. -/
  capsLock : Bool := false
  /-- Num Lock is on. The macOS backend never reports it. -/
  numLock : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Layout-dependent meaning of a key. Keep unrecognized symbols for raw subscribers. -/
inductive LogicalKey where
  /-- A key that produces a character, as the keyboard layout and the held modifiers give it. -/
  | character (value : Char)
  /-- Enter or Return, also on the keypad. -/
  | enter
  /-- The Escape key. -/
  | escape
  /-- The space bar. -/
  | space
  /-- The Tab key. -/
  | tab
  /-- Delete the character before the caret. -/
  | backspace
  /-- Delete the character after the caret. -/
  | delete
  /-- The Insert key. -/
  | insert
  /-- The left arrow. -/
  | left
  /-- The right arrow. -/
  | right
  /-- The up arrow. -/
  | up
  /-- The down arrow. -/
  | down
  /-- The Home key. -/
  | home
  /-- The End key. -/
  | «end»
  /-- The Page Up key. -/
  | pageUp
  /-- The Page Down key. -/
  | pageDown
  /-- A Shift key itself. -/
  | shift
  /-- A Control key itself. -/
  | control
  /-- An Alt key itself. On macOS this is Option. -/
  | alt
  /-- A Meta (Super) key itself. On macOS this is Command. -/
  | «meta»
  /-- Caps Lock itself. -/
  | capsLock
  /-- Num Lock itself. -/
  | numLock
  /-- A function key. F1 has number 1. -/
  | function (number : Nat)
  /-- A key without a name here. `symbol` is the keysym on X11 and the key code on macOS. -/
  | other (symbol : UInt32)
  deriving DecidableEq, Repr, Inhabited

/-- An opt-in local Compose key is processed by the focused editor in
the physical event's own dispatch. It has no separate text companion.
A continuation can never start a sequence on a replacement editor. -/
inductive CompositionKey where
  /-- An ordinary key. -/
  | plain
  /-- The key starts a compose sequence. -/
  | start
  /-- The key belongs to a compose sequence that has started. -/
  | continuation
  deriving DecidableEq, Repr, Inhabited

/-- One physical key transition. Auto-repeat presses are explicitly distinguishable. -/
structure KeyEvent where
  /-- The key's number on the platform: X11 keycode, Linux evdev code, macOS key code or
  Windows scan code. It does not depend on the keyboard layout. -/
  physical : UInt32
  /-- What the key means in the current layout. -/
  logical : LogicalKey
  /-- True for a press, false for a release. -/
  down : Bool
  /-- The modifiers reported with the event. -/
  modifiers : Modifiers := {}
  /-- A further press sent because the key is held. -/
  «repeat» : Bool := false
  /-- Whether the key belongs to a compose sequence. -/
  composition : CompositionKey := .plain
  deriving DecidableEq, Repr, Inhabited

end LeanGtk
