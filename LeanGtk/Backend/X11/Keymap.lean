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

With XKB there are two sources. The core table (`create`) answers one layout exactly and a second one
in part, because it does not say whose third level a column holds. The answer to `XkbGetMap` (`ofXkb`)
has the symbols of every key by layout and level. `symbolAt` reads either in the same order of columns
(`columnOf`), so `select` is one function for both. The types of the keys are not read: the level comes
from Shift and AltGr alone, and a fifth level is never reached.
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

/-- The symbols of the server's keys with precomputed modifier masks. -/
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
  /-- The symbols by layout and level. The matrix `syms` is then empty. -/
  private byLayout : Option XkbMap.SymMap
  private withXkb : byLayout.isSome = true → xkb = true

namespace Keymap

private structure Masks where
  alt : UInt16 := 0
  metaMask : UInt16 := 0
  num : UInt16 := 0
  mode : UInt16 := 0
  level3 : UInt16 := 0
  caps : Bool := false
  shiftLock : Bool := false

/-- What the modifier rows mean. A key has the symbols `symbol code i` for `i < levels code`. Mod1–5
containing both Alt and Meta are treated as Alt (common on Xorg). -/
private def masks (first last perModifier : UInt8) (codes : ByteArray) (levels : UInt8 → Nat)
    (symbol : UInt8 → Nat → Option UInt32) : Option Masks := do
  guard (codes.size == 8 * perModifier.toNat)
  let mut m : Masks := {}
  for row in [:8] do
    let mask : UInt16 := 1 <<< row.toUInt16
    for col in [:perModifier.toNat] do
      let code ← codes[row * perModifier.toNat + col]?
      if code == 0 then continue
      guard (first ≤ code && code ≤ last)
      for level in [:levels code] do
        let k ← symbol code level
        if row == 1 then
          m := {m with caps := m.caps || k == 0xffe5,shiftLock := m.shiftLock || k == 0xffe6}
        else if row ≥ 3 then
          match k with
          | 0xffe9 | 0xffea => m := {m with alt := m.alt ||| mask}
          | 0xffe7 | 0xffe8 | 0xffeb | 0xffec => m := {m with metaMask := m.metaMask ||| mask}
          | 0xff7f => m := {m with num := m.num ||| mask}
          | 0xff7e => m := {m with mode := m.mode ||| mask}
          | 0xfe03 => m := {m with level3 := m.level3 ||| mask}
          | _ => pure ()
  return {m with metaMask := m.metaMask &&& (~~~m.alt),shiftLock := m.shiftLock && !m.caps}

/-- Validate both mapping shapes and all modifier references before indexing.
Set `xkb` only on a connection that turned the XKB extension on: the state of its
events then holds the layout in bits 13 and 14. -/
def create (first last perKeycode : UInt8) (syms : Array UInt32)
    (perModifier : UInt8) (codes : ByteArray) (xkb : Bool := false) : Option Keymap := do
  let width := perKeycode.toNat
  guard (first ≥ 8 && first ≤ last && width > 0)
  guard (syms.size == (last.toNat + 1 - first.toNat) * width)
  let m ← masks first last perModifier codes (fun _ => width)
    fun code level => syms[(code.toNat - first.toNat) * width + level]?
  return ⟨first, last, width, syms, m.alt, m.metaMask, m.num, m.mode, m.level3, xkb, m.caps,
    m.shiftLock, none, nofun⟩

/-- A table from the answer to `XkbGetMap` and the modifier table, for a connection that turned XKB
on. Every key then has its symbols by layout and level. The answer must hold exactly the keycodes of
the setup. The table shares the answer and does not copy it. -/
def ofXkb (first last : UInt8) (map : XkbMap.SymMap) (mods : Wire.ReplyData) : Option Keymap :=
  match mods with
  | .modifierMapping perModifier codes => do
    guard (map.covers first last)
    let m ← masks first last perModifier codes
      (fun code => ((map.key? code).map (·.syms.size)).getD 0)
      fun code i => (map.key? code).bind (·.syms[i]?)
    return ⟨first, last, 0, #[], m.alt, m.metaMask, m.num, m.mode, m.level3, true, m.caps,
      m.shiftLock, some map, fun _ => rfl⟩
  | _ => none

/-- Bytes of the symbols, as in the answer of the server that holds them. -/
def bytes (m : Keymap) : Nat := 4 * m.syms.size + (m.byLayout.map (·.wireSize)).getD 0

/-- Use the setup keycode range and corresponding full mapping replies. -/
def ofReplies (first last : UInt8) (keys mods : Wire.ReplyData) (xkb : Bool := false) :
    Option Keymap :=
  match keys, mods with
  | .keyboardMapping w syms, .modifierMapping n codes => create first last w syms n codes xkb
  | _, _ => none

/-- The core table holds the symbols of its answer. -/
theorem ofReplies_bytes {first last : UInt8} {keys mods : Wire.ReplyData} {xkb : Bool} {m : Keymap}
    (ok : ofReplies first last keys mods xkb = some m) : m.bytes ≤ (Wire.Reply.mk 0 keys).size := by
  unfold ofReplies at ok
  split at ok
  case h_2 => cases ok
  simp only [create,bind,Option.bind,pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; simp [bytes,Wire.Reply.size])

/-- The table by layout holds the symbols of its answer. -/
theorem ofXkb_bytes {first last : UInt8} {map : XkbMap.SymMap} {mods : Wire.ReplyData} {m : Keymap}
    (ok : ofXkb first last map mods = some m) : m.bytes = map.wireSize := by
  unfold ofXkb at ok
  split at ok
  case h_2 => cases ok
  simp only [bind,Option.bind,pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; simp [bytes])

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

/-- Whether the table has the symbols by layout and level, from `ofXkb`. -/
def isExact (m : Keymap) : Bool := m.byLayout.isSome

/-- The column of a layout and a level, both 0 to 3, in the order of the core table for two layouts:
levels 0 and 1 of the first layout, then of the second, then levels 2 and 3 of the first and of the
second. The third and the fourth layout follow in the same way from column 8. -/
def columnOf (g level : Nat) : Nat := 8*(g/2) + 2*(g%2) + 4*(level/2) + level%2

/-- The symbol in one column of a key. It is 0 (NoSymbol) outside the table, and for a layout or a
level that the key lacks. A table by layout has 16 columns (`columnOf`). A layout that the key lacks
is found there as the server says (`XkbMap.Key.layout?`). -/
def symbolAt (m : Keymap) (code : UInt8) (column : Nat) : UInt32 :=
  if m.first ≤ code && code ≤ m.last then
    match m.byLayout with
    | some map =>
      if column < 16 then
        (map.symbol code (2*(column/8) + column/2%2) (2*(column/4%2) + column%2)).getD 0
      else 0
    | none =>
      if column < m.width then
        m.syms[(code.toNat - m.first.toNat) * m.width + column]?.getD 0
      else 0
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

/-- The first column of the third level in a core table: 6 for the second layout, else 4. A third
or fourth layout reads as the first, because the core table does not say where
its columns are. -/
def thirdColumn (state : UInt16) : Nat := if layout state == 1 then 6 else 4

/-- The first column of the third level of the state's layout, for either source. -/
def thirdPair (m : Keymap) (state : UInt16) : Nat :=
  if m.isExact then columnOf (layout state).toNat 2 else thirdColumn state

/-- The first column of the pair that a key reads with XKB on. An empty pair of
the third level reads as without AltGr. In a core table an empty pair of the second layout reads
the first layout. A table by layout needs no such rule. -/
def xkbColumn (m : Keymap) (code : UInt8) (state : UInt16) : Nat :=
  if m.thirdLevel state && m.hasPair code (m.thirdPair state) then m.thirdPair state
  else if m.isExact then columnOf (layout state).toNat 0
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

/-- A table from the core mapping has no symbols by layout. -/
theorem create_exact {first last perKeycode perModifier : UInt8} {syms : Array UInt32}
    {codes : ByteArray} {xkb : Bool} {m : Keymap}
    (made : create first last perKeycode syms perModifier codes xkb = some m) :
    m.isExact = false := by
  unfold create at made
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at made
  obtain ⟨_, _, _, _, _, _, made⟩ := made
  cases made
  rfl

/-- What a table from `ofXkb` is: it is read with XKB and by layout, the answer has all keycodes of the
setup, and each column holds the symbol that the answer has for its layout and level. -/
theorem ofXkb_ok {first last : UInt8} {map : XkbMap.SymMap} {mods : Wire.ReplyData} {m : Keymap}
    (made : ofXkb first last map mods = some m) :
    m.usesXkb = true ∧ m.isExact = true ∧ map.covers first last = true ∧
      ∀ code g level, g < 4 → level < 4 →
        m.symbolAt code (columnOf g level) = (map.symbol code g level).getD 0 := by
  unfold ofXkb at made
  split at made
  case h_2 => cases made
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at made
  obtain ⟨_, covers, _, _, made⟩ := made
  have covers : map.covers first last = true := by
    cases h : map.covers first last with
    | true => rfl
    | false => simp [guard, h] at covers
  cases made
  refine ⟨rfl, rfl, covers, fun code g level hg hl => ?_⟩
  have small : columnOf g level < 16 := by unfold columnOf; omega
  have group : 2*(columnOf g level/8) + columnOf g level/2%2 = g := by unfold columnOf; omega
  have low : 2*(columnOf g level/4%2) + columnOf g level%2 = level := by unfold columnOf; omega
  have inside := map.covers_key covers code
  simp only [symbolAt, small, group, low, ↓reduceIte]
  split
  · rfl
  · rename_i out
    rw [Bool.not_eq_true] at out
    rw [out] at inside
    have none : map.key? code = none := Option.isSome_eq_false_iff.mp inside |> Option.isNone_iff_eq_none.mp
    simp [XkbMap.SymMap.symbol, none]

/-- The flag of `create` is the one the table keeps. -/
theorem create_usesXkb {first last perKeycode perModifier : UInt8} {syms : Array UInt32}
    {codes : ByteArray} {xkb : Bool} {m : Keymap}
    (made : create first last perKeycode syms perModifier codes xkb = some m) :
    m.usesXkb = xkb := by
  unfold create at made
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at made
  obtain ⟨_, _, _, _, _, _, made⟩ := made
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
      have core : m.byLayout = none := by
        cases h : m.byLayout with
        | none => rfl
        | some map => rw [m.withXkb (by rw [h]; rfl)] at off; cases off
      intro i; simp only [symbolAt, inside, core, ↓reduceIte]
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

/-- The symbol of a selection with XKB, in every case. Under Num Lock a keypad key reads the other level
of its pair. Outside the keycodes of the table both symbols are 0, so there is no event. -/
theorem select_pair {m : Keymap} (on : m.usesXkb = true) (code : UInt8) (state : UInt16)
    (down isRepeat : Bool) :
    (m.select code state down isRepeat).map Prod.fst =
      let low := m.symbolAt code (m.xkbColumn code state)
      let high := m.symbolAt code (m.xkbColumn code state + 1)
      let shift := (m.modifiers state).shift != m.keypadLocked state high
      let k := if shift = true ∧ high ≠ 0 then high else low
      if k = 0 ∨ k = 0xffffff then none else some k := by
  have on : m.xkb = true := on
  simp only [select, selectPair, on, ite_true]
  cases inside : (m.first ≤ code && code ≤ m.last) with
  | false =>
    have zero : ∀ c, m.symbolAt code c = 0 := by simp [symbolAt, inside]
    simp [guard, zero]
  | true =>
    have flip : (if m.keypadLocked state (m.symbolAt code (m.xkbColumn code state + 1)) = true
        then !(m.modifiers state).shift else (m.modifiers state).shift) =
        ((m.modifiers state).shift !=
          m.keypadLocked state (m.symbolAt code (m.xkbColumn code state + 1))) := by
      cases m.keypadLocked state (m.symbolAt code (m.xkbColumn code state + 1)) <;>
        cases (m.modifiers state).shift <;> rfl
    simp only [flip, Bool.and_eq_true, bne_iff_ne]
    split
    · generalize m.symbolAt code (m.xkbColumn code state + 1) = k
      by_cases zero : k = 0 <;> by_cases void : k = 0xffffff <;> simp [guard, zero, void]
    · generalize m.symbolAt code (m.xkbColumn code state) = k
      by_cases zero : k = 0 <;> by_cases void : k = 0xffffff <;> simp [guard, zero, void]

/-- The columns that a table by layout reads: those of the state's layout, at level 2 with AltGr if the
key has a symbol at level 2 or 3 there, else at level 0. -/
theorem exact_column {m : Keymap} (exact : m.isExact = true) (code : UInt8) (state : UInt16) :
    let g := (layout state).toNat
    m.xkbColumn code state = columnOf g (if m.thirdLevel state = true ∧
      (m.symbolAt code (columnOf g 2) ≠ 0 ∨ m.symbolAt code (columnOf g 3) ≠ 0) then 2 else 0) := by
  have next : columnOf (layout state).toNat 2 + 1 = columnOf (layout state).toNat 3 := by
    unfold columnOf; omega
  simp only [xkbColumn, thirdPair, exact, hasPair, next, ↓reduceIte, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne]
  split <;> rfl

/-- The layout of a state is one of four. -/
theorem layout_lt (state : UInt16) : (layout state).toNat < 4 := by
  unfold layout
  have := Nat.and_le_right (n := (state >>> 13).toNat) (m := 3)
  simp only [UInt16.toNat_and, UInt16.reduceToNat] at *
  omega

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
