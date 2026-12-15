import LeanGtk.Backend.X11.Keysym
import LeanGtk.Backend.X11.Wire.Reply
import LeanGtk.Event.Keys

/-!
# Core X11 keyboard translation (Plan.md §4.10 B-6)

Resolve modifier assignments when the two mapping replies arrive. Refresh both
on MappingNotify. Core group/level selection follows X11 §Keyboard, using the
simple case pairs in the pinned header. No XKB, compose or input method.
-/

namespace LeanGtk.X11

/-- Core logical keys and text characters. Preserve other keysyms for raw listeners. -/
def Keysym.logical (k : UInt32) : LogicalKey :=
  match k with
  | 0x20 | 0xff80 => .space
  | 0xff0d | 0xff8d | 0xfe34 => .enter
  | 0xff09 | 0xff89 | 0xfe20 => .tab
  | 0xff1b => .escape
  | 0xff08 => .backspace
  | 0xffff | 0xff9f => .delete
  | 0xff63 | 0xff9e => .insert
  | 0xff50 | 0xff95 => .home
  | 0xff51 | 0xff96 => .left
  | 0xff52 | 0xff97 => .up
  | 0xff53 | 0xff98 => .right
  | 0xff54 | 0xff99 => .down
  | 0xff55 | 0xff9a => .pageUp
  | 0xff56 | 0xff9b => .pageDown
  | 0xff57 | 0xff9c => .end
  | 0xffe1 | 0xffe2 => .shift
  | 0xffe3 | 0xffe4 => .control
  | 0xffe5 | 0xffe6 => .capsLock
  | 0xff7f => .numLock
  | 0xffe7 | 0xffe8 | 0xffeb | 0xffec => .meta
  | 0xffe9 | 0xffea => .alt
  | n =>
    if 0xffbe ≤ n ∧ n ≤ 0xffe0 then .function (n.toNat - 0xffbd)
    else if 0xff91 ≤ n ∧ n ≤ 0xff94 then .function (n.toNat - 0xff90)
    else ((unicode? n).map LogicalKey.character).getD (.other n)

/-- A server keycode matrix with precomputed core modifier masks. -/
structure Keymap where
  private mk ::
  private first : UInt8
  private last : UInt8
  private width : Nat
  private syms : Array UInt32
  private altMask : UInt16
  private metaMask : UInt16
  private numMask : UInt16
  private modeMask : UInt16
  private caps : Bool
  private shiftLock : Bool

namespace Keymap

/-- Validate both mapping shapes and all modifier references before indexing.
Mod1–5 containing both Alt and Meta are treated as Alt (common on Xorg). -/
def create (first last perKeycode : UInt8) (syms : Array UInt32)
    (perModifier : UInt8) (codes : ByteArray) : Option Keymap := do
  let width := perKeycode.toNat
  guard (first ≥ 8 && first ≤ last && width > 0)
  guard (syms.size == (last.toNat + 1 - first.toNat) * width)
  guard (codes.size == 8 * perModifier.toNat)
  let mut alt : UInt16 := 0
  let mut metaMask : UInt16 := 0
  let mut num : UInt16 := 0
  let mut mode : UInt16 := 0
  let mut caps := false
  let mut shiftLock := false
  for row in [:8] do
    let mask : UInt16 := 1 <<< row.toUInt16
    for col in [:perModifier.toNat] do
      let code ← codes[row * perModifier.toNat + col]?
      if code == 0 then continue
      guard (first ≤ code && code ≤ last)
      for level in [:width] do
        let k ← syms[(code.toNat - first.toNat) * width + level]?
        if row == 1 then
          caps := caps || k == 0xffe5
          shiftLock := shiftLock || k == 0xffe6
        else if row ≥ 3 then
          match k with
          | 0xffe9 | 0xffea => alt := alt ||| mask
          | 0xffe7 | 0xffe8 | 0xffeb | 0xffec => metaMask := metaMask ||| mask
          | 0xff7f => num := num ||| mask
          | 0xff7e | 0xfe03 => mode := mode ||| mask
          | _ => pure ()
  return ⟨first, last, width, syms, alt, metaMask &&& (~~~alt), num, mode, caps,
    shiftLock && !caps⟩

/-- Use the setup keycode range and corresponding full mapping replies. -/
def ofReplies (first last : UInt8) (keys mods : Wire.ReplyData) : Option Keymap :=
  match keys, mods with
  | .keyboardMapping w syms, .modifierMapping n codes => create first last w syms n codes
  | _, _ => none

private def active (state mask : UInt16) : Bool := state &&& mask != 0

/-- Modifier state just before a key or pointer transition. Ignore button bits. -/
def modifiers (m : Keymap) (state : UInt16) : Modifiers where
  shift := active state 1 || (m.shiftLock && active state 2)
  control := active state 4
  capsLock := m.caps && active state 2
  numLock := active state m.numMask
  alt := active state m.altMask
  «meta» := active state m.metaMask

private def changeCase (f : Char → Char) : LogicalKey → LogicalKey
  | .character c => .character (f c)
  | key => key

/-- Select the server keysym and the local event together. Preserve the
group/level symbol before logical aliases or local case conversion, including
right-hand modifiers, keypad symbols and legacy encodings.
NoSymbol, VoidSymbol and codes outside the setup range produce no event. -/
def select (m : Keymap) (code : UInt8) (state : UInt16) (down : Bool)
    (isRepeat := false) : Option (UInt32 × KeyEvent) := do
  guard (m.first ≤ code && code ≤ m.last)
  let mods := m.modifiers state
  let base := (code.toNat - m.first.toNat) * m.width
  let atLevel := fun i => if i < m.width then m.syms[base + i]?.getD 0 else 0
  let group := if active state m.modeMask && (List.range (m.width - 2)).any (fun i => atLevel (i+2) != 0)
    then 2 else 0
  let low := atLevel group
  let high := atLevel (group + 1)
  let keypad := mods.numLock && high ≥ 0xff80 && high ≤ 0xffbd
  let shifted := if keypad then !mods.shift else mods.shift
  let k := if shifted && high != 0 then high else low
  guard (k != 0 && k != 0xffffff)
  let key := Keysym.logical k
  let logical := if !keypad && mods.capsLock then changeCase Keysym.toUpper key
    else if high != 0 then key
    else changeCase (if shifted then Keysym.toUpper else Keysym.toLower) key
  return (k,{physical := code.toUInt32,logical,down,modifiers := mods,«repeat» := down && isRepeat})

/-- Local projection of the same selection. The event loop supplies repeat detection. -/
def translate (m : Keymap) (code : UInt8) (state : UInt16) (down : Bool)
    (isRepeat := false) : Option KeyEvent :=
  (m.select code state down isRepeat).map Prod.snd

/-- Optional printable text for a press left unhandled by shortcuts. -/
def text? (key : KeyEvent) : Option String := do
  guard (key.down && !key.modifiers.alt && !key.modifiers.meta && !key.modifiers.control)
  match key.logical with
  | .space => return " "
  | .character c =>
    guard (c.toNat ≥ 32 && !(127 ≤ c.toNat && c.toNat ≤ 159))
    return String.singleton c
  | _ => none

end Keymap
end LeanGtk.X11
