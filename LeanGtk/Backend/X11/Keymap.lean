import LeanGtk.Backend.X11.Keysym
import LeanGtk.Backend.X11.Wire.Reply
import LeanGtk.Event.Keys

/-!
# Core X11 keyboard translation (Plan.md §4.10 B-6)

Resolve modifier assignments when the two mapping replies arrive. Refresh both
on MappingNotify. Core group/level selection follows X11 §Keyboard, using the
simple case pairs in the pinned header. No compose or input method.

A table is read in one of two ways (docs/requests-plan-2.md §4.2). On a
connection without XKB the second layout and AltGr arrive as the same modifier
bit, so both read columns 2 and 3 (`Keymap.selectCore`, the reference). With XKB
the state names the layout in bits 13 and 14, and the bit of AltGr means the
third level only.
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
  private level3Mask : UInt16
  private xkb : Bool
  private caps : Bool
  private shiftLock : Bool

namespace Keymap

/-- Validate both mapping shapes and all modifier references before indexing.
Mod1–5 containing both Alt and Meta are treated as Alt (common on Xorg).
Set `xkb` only on a connection that turned the XKB extension on: the state of its
events then holds the layout in bits 13 and 14. -/
def create (first last perKeycode : UInt8) (syms : Array UInt32)
    (perModifier : UInt8) (codes : ByteArray) (xkb : Bool := false) : Option Keymap := do
  let width := perKeycode.toNat
  guard (first ≥ 8 && first ≤ last && width > 0)
  guard (syms.size == (last.toNat + 1 - first.toNat) * width)
  guard (codes.size == 8 * perModifier.toNat)
  let mut alt : UInt16 := 0
  let mut metaMask : UInt16 := 0
  let mut num : UInt16 := 0
  let mut mode : UInt16 := 0
  let mut level3 : UInt16 := 0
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
          | 0xff7e => mode := mode ||| mask
          | 0xfe03 => level3 := level3 ||| mask
          | _ => pure ()
  return ⟨first, last, width, syms, alt, metaMask &&& (~~~alt), num, mode, level3, xkb, caps,
    shiftLock && !caps⟩

/-- Use the setup keycode range and corresponding full mapping replies. -/
def ofReplies (first last : UInt8) (keys mods : Wire.ReplyData) (xkb : Bool := false) :
    Option Keymap :=
  match keys, mods with
  | .keyboardMapping w syms, .modifierMapping n codes => create first last w syms n codes xkb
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

/-- The reference for a connection without XKB (docs/requests-plan-2.md §4.2).
`Mode_switch` and `ISO_Level3_Shift` act together: either one selects columns 2
and 3 when the key has a symbol after its first pair. `select` equals this
function on every table made with `xkb = false`. -/
def selectCore (m : Keymap) (code : UInt8) (state : UInt16) (down : Bool)
    (isRepeat := false) : Option (UInt32 × KeyEvent) := do
  guard (m.first ≤ code && code ≤ m.last)
  let mods := m.modifiers state
  let base := (code.toNat - m.first.toNat) * m.width
  let atLevel := fun i => if i < m.width then m.syms[base + i]?.getD 0 else 0
  let group := if active state (m.modeMask ||| m.level3Mask) && (List.range (m.width - 2)).any (fun i => atLevel (i+2) != 0)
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

/-- Whether the table was made for a connection that turned XKB on. -/
def usesXkb (m : Keymap) : Bool := m.xkb

/-- The symbol in one column of a key. It is 0 (NoSymbol) outside the table. -/
def symbolAt (m : Keymap) (code : UInt8) (column : Nat) : UInt32 :=
  if m.first ≤ code && code ≤ m.last && column < m.width then
    m.syms[(code.toNat - m.first.toNat) * m.width + column]?.getD 0
  else 0

/-- Whether the pair of columns that starts here has a symbol for the key. -/
def hasPair (m : Keymap) (code : UInt8) (column : Nat) : Bool :=
  m.symbolAt code column != 0 || m.symbolAt code (column + 1) != 0

/-- The layout, 0 to 3, that XKB puts into bits 13 and 14 of an event's state. -/
def layout (state : UInt16) : UInt16 := (state >>> 13) &&& 3

/-- The modifier bits of `ISO_Level3_Shift`, among Mod1 to Mod5 only. -/
def level3Bits (m : Keymap) : UInt16 := m.level3Mask &&& 0xf8

/-- Whether an event's state asks for the third level (AltGr). -/
def thirdLevel (m : Keymap) (state : UInt16) : Bool := active state m.level3Bits

/-- The same state with AltGr released. -/
def withoutThirdLevel (m : Keymap) (state : UInt16) : UInt16 := state &&& ~~~m.level3Bits

/-- The first column of the third level: 6 for the second layout, else 4. A third
or fourth layout reads as the first, because the core table does not say where
its columns are. -/
def thirdColumn (state : UInt16) : Nat := if layout state == 1 then 6 else 4

/-- The first column of the pair that a key reads with XKB on. An empty pair of
the third level reads as without AltGr. An empty pair of the second layout reads
the first layout. -/
def xkbColumn (m : Keymap) (code : UInt8) (state : UInt16) : Nat :=
  if m.thirdLevel state && m.hasPair code (thirdColumn state) then thirdColumn state
  else if layout state == 1 && m.hasPair code 2 then 2
  else 0

/-- The first column of the pair that a key reads without XKB, as in `selectCore`. -/
def coreColumn (m : Keymap) (code : UInt8) (state : UInt16) : Nat :=
  if active state (m.modeMask ||| m.level3Mask) &&
    (List.range (m.width - 2)).any (fun i => m.symbolAt code (i+2) != 0) then 2 else 0

/-- Whether Num Lock makes the key a number key: the second symbol `high` of its
pair is a keypad symbol. Shift then chooses the other way round. -/
def keypadLocked (m : Keymap) (state : UInt16) (high : UInt32) : Bool :=
  (m.modifiers state).numLock && high ≥ 0xff80 && high ≤ 0xffbd

/-- Choose inside one pair by Shift, Caps Lock and Num Lock, for both readings. -/
private def selectPair (m : Keymap) (column : Nat) (code : UInt8) (state : UInt16)
    (down isRepeat : Bool) : Option (UInt32 × KeyEvent) := do
  guard (m.first ≤ code && code ≤ m.last)
  let mods := m.modifiers state
  let low := m.symbolAt code column
  let high := m.symbolAt code (column + 1)
  let keypad := m.keypadLocked state high
  let shifted := if keypad then !mods.shift else mods.shift
  let k := if shifted && high != 0 then high else low
  guard (k != 0 && k != 0xffffff)
  let key := Keysym.logical k
  let logical := if !keypad && mods.capsLock then changeCase Keysym.toUpper key
    else if high != 0 then key
    else changeCase (if shifted then Keysym.toUpper else Keysym.toLower) key
  return (k,{physical := code.toUInt32,logical,down,modifiers := mods,«repeat» := down && isRepeat})

/-- Select the server keysym and the local event together. Preserve the
layout/level symbol before logical aliases or local case conversion, including
right-hand modifiers, keypad symbols and legacy encodings.
NoSymbol, VoidSymbol and codes outside the setup range produce no event.
Without XKB this is `selectCore`. With XKB `xkbColumn` chooses the pair. -/
def select (m : Keymap) (code : UInt8) (state : UInt16) (down : Bool)
    (isRepeat := false) : Option (UInt32 × KeyEvent) :=
  m.selectPair (if m.xkb then m.xkbColumn code state else m.coreColumn code state)
    code state down isRepeat

/-- The flag of `create` is the one the table keeps. -/
theorem create_usesXkb {first last perKeycode perModifier : UInt8} {syms : Array UInt32}
    {codes : ByteArray} {xkb : Bool} {m : Keymap}
    (made : create first last perKeycode syms perModifier codes xkb = some m) :
    m.usesXkb = xkb := by
  unfold create at made
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at made
  obtain ⟨_, _, _, _, _, _, _, _, made⟩ := made
  cases made
  rfl

/-- Without XKB the selection is the reference. -/
theorem select_eq_core {m : Keymap} (off : m.usesXkb = false) (code : UInt8)
    (state : UInt16) (down isRepeat : Bool) :
    m.select code state down isRepeat = m.selectCore code state down isRepeat := by
  have off : m.xkb = false := off
  by_cases inside : (m.first ≤ code && code ≤ m.last) = true
  · have at_ : ∀ i, m.symbolAt code i = if i < m.width then
        m.syms[(code.toNat - m.first.toNat) * m.width + i]?.getD 0 else 0 := by
      intro i; simp only [symbolAt, inside, Bool.true_and, decide_eq_true_eq]
    simp only [select, selectPair, selectCore, coreColumn, keypadLocked, off, at_]
    rfl
  · simp only [select, selectPair, selectCore, inside, guard, Bool.false_eq_true, ite_false]
    rfl

/-- The symbol of a selection, from the pair that is read. -/
theorem select_symbol {m : Keymap} (on : m.usesXkb = true) (code : UInt8)
    (state : UInt16) (down isRepeat : Bool)
    (present : m.hasPair code (m.xkbColumn code state) = true)
    (plain : m.keypadLocked state (m.symbolAt code (m.xkbColumn code state + 1)) = false) :
    (m.select code state down isRepeat).map Prod.fst =
      let low := m.symbolAt code (m.xkbColumn code state)
      let high := m.symbolAt code (m.xkbColumn code state + 1)
      let k := if (m.modifiers state).shift && high != 0 then high else low
      if k = 0 ∨ k = 0xffffff then none else some k := by
  have on : m.xkb = true := on
  have inside : (m.first ≤ code && code ≤ m.last) = true := by
    cases h : (m.first ≤ code && code ≤ m.last) with
    | true => rfl
    | false => simp [hasPair, symbolAt, h] at present
  simp only [select, selectPair, on, inside, plain, ite_true, Bool.false_eq_true, ite_false]
  generalize (if ((m.modifiers state).shift &&
      m.symbolAt code (m.xkbColumn code state + 1) != 0) = true then
    m.symbolAt code (m.xkbColumn code state + 1)
    else m.symbolAt code (m.xkbColumn code state)) = k
  by_cases zero : k = 0 <;> by_cases void : k = 0xffffff <;> simp [guard, zero, void]

/-- Two states with the same modifiers that read the same pair give the same event. -/
theorem select_congr {m : Keymap} (on : m.usesXkb = true) (code : UInt8)
    {state other : UInt16} (mods : m.modifiers state = m.modifiers other)
    (column : m.xkbColumn code state = m.xkbColumn code other) (down isRepeat : Bool) :
    m.select code state down isRepeat = m.select code other down isRepeat := by
  have on : m.xkb = true := on
  simp only [select, selectPair, keypadLocked, on, mods, column, ite_true]

/-- Releasing AltGr does not change the layout. -/
theorem layout_withoutThirdLevel (m : Keymap) (state : UInt16) :
    layout (m.withoutThirdLevel state) = layout state := by
  unfold layout withoutThirdLevel level3Bits
  have shifted : ∀ s b : BitVec 16,
      ((s &&& ~~~(b &&& 0xf8#16)) >>> 13) &&& 3#16 = (s >>> 13) &&& 3#16 := by
    intro s b
    apply BitVec.eq_of_getLsbD_eq
    intro i small
    match i with
    | 0 => simp
    | 1 => simp
    | i + 2 =>
      have none : (3#16).getLsbD (i + 2) = false := by
        have : ∀ j : Fin 14, (3#16).getLsbD (j.val + 2) = false := by decide
        exact this ⟨i, by omega⟩
      simp only [BitVec.getLsbD_and, none, Bool.and_false]
  exact UInt16.toBitVec_inj.mp (shifted state.toBitVec m.level3Mask.toBitVec)

/-- After AltGr is released no third level is asked for. -/
theorem thirdLevel_withoutThirdLevel (m : Keymap) (state : UInt16) :
    m.thirdLevel (m.withoutThirdLevel state) = false := by
  unfold thirdLevel withoutThirdLevel active
  generalize m.level3Bits = b
  have : state &&& ~~~b &&& b = 0 := by
    apply UInt16.toBitVec_inj.mp
    ext i hi
    simp
  simp [this]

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
