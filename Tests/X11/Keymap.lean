import LeanGtk.Backend.X11.Keymap
import Tests.Kit.Suite

/-!
# X11 keyboard maps (Plan.md §4.10 B-6)

Synthetic maps, and the tables that Xvfb sends for real layouts
(docs/requests-plan-2.md §4.2, measured with `scripts/xkb-probe.py`).
-/

namespace Tests.X11.Keymap
open LeanGtk LeanGtk.X11

private def symbols : Array UInt32 :=
  #[0x41,0,0,0, 0x31,0x21,0x7e1,0, 0xff9c,0xffb1,0,0,
    0xffe5,0,0,0, 0xffe9,0xffe7,0,0, 0xff7f,0,0,0, 0xffeb,0,0,0,
    0xfe03,0,0,0, 0x20,0,0,0, 0,0,0,0, 0xffffff,0,0,0]

private def codes : ByteArray := ⟨#[0,11,0,12,13,0,14,15]⟩

/-- One key of a measured table, padded to the width of its layout. The modifier
table is the measured one in short: Shift on row 0 and `ISO_Level3_Shift` on
row 7 (Mod5). Key 8 is Shift, key 9 is AltGr and key 10 is the key under test. -/
private def layoutKey (width : UInt8) (row : List UInt32) (xkb : Bool) : Option Keymap :=
  let pad := fun (r : List UInt32) => r ++ List.replicate (width.toNat - r.length) 0
  Keymap.create 8 10 width (pad [0xffe1] ++ pad [0xfe03] ++ pad row).toArray 1
    ⟨#[8,0,0,0,0,0,0,9]⟩ xkb

/-- The text of the key in each state, or `none` for a state without text. -/
private def texts (width : UInt8) (row : List UInt32) (xkb : Bool) (states : List UInt16) :
    Option (List (Option String)) :=
  (layoutKey width row xkb).map fun m =>
    states.map fun state => (m.translate 10 state true).bind Keymap.text?

/-- The states of the second table of §4.2: the first layout with Q, AltGr+Q and
Shift+AltGr+Q, then the same in the second layout. -/
private def xkbStates : List UInt16 := [0x00, 0x80, 0x81, 0x2000, 0x2080, 0x2081]

/-- The same six presses as a client without XKB sees them. -/
private def coreStates : List UInt16 := [0x00, 0x80, 0x81, 0x80, 0x80, 0x81]

private structure Row where
  name : String
  width : UInt8
  syms : List UInt32
  /-- Expected with XKB on, for `xkbStates`. -/
  xkb : List String
  /-- Expected without XKB, for `coreStates`. -/
  core : List String

/-- The first table of §4.2. A layout that is alone has no second one; the server
never sends its state, and the key then reads the copy in columns 2 and 3. -/
private def measured : List Row := [
  ⟨"us, key Q", 7, [0x71,0x51,0x71,0x51],
    ["q","q","Q","q","q","Q"], ["q","q","Q","q","q","Q"]⟩,
  ⟨"de, key Q", 7, [0x71,0x51,0x71,0x51,0x40,0x7d9,0x40],
    ["q","@","Ω","q","@","@"], ["q","q","Q","q","q","Q"]⟩,
  ⟨"de,ru, key Q", 10, [0x71,0x51,0x6ca,0x6ea,0x40,0x7d9],
    ["q","@","Ω","й","й","Й"], ["q","й","Й","й","й","Й"]⟩,
  ⟨"de,fr, key Q", 10, [0x71,0x51,0x61,0x41,0x40,0x7d9,0xe6,0xc6],
    ["q","@","Ω","a","æ","Æ"], ["q","a","A","a","a","A"]⟩,
  ⟨"de,fr, key 2", 10, [0x32,0x22,0xe9,0x32,0xb2,0xac3,0x7e,0xac3],
    ["2","²","⅛","é","~","⅛"], ["2","é","2","é","é","2"]⟩,
  ⟨"us,de, key Q (core table, WRONG ON PURPOSE: it does not say whose third level it holds, so \
AltGr+Q is @ in the first layout and q in the second; the table by layout below is right)",
    10, [0x71,0x51,0x71,0x51,0x40,0x7d9],
    ["q","@","Ω","q","q","Q"], ["q","q","Q","q","q","Q"]⟩,
  ⟨"us,de, key 2 (core table, WRONG ON PURPOSE for the same reason: AltGr+2 is ² in the \
second layout only)", 10, [0x32,0x40,0x32,0x22,0xb2,0xac3],
    ["2","²","⅛","2","2","\""], ["2","2","\"","2","2","\""]⟩,
  ⟨"us,de,ru, key Q (core table, WRONG ON PURPOSE: columns 6 and 7 are the third layout here, so \
AltGr+Q in the second layout is й, not @)",
    15, [0x71,0x51,0x71,0x51,0x40,0x7d9,0x6ca,0x6ea],
    ["q","@","Ω","q","й","Й"], ["q","q","Q","q","q","Q"]⟩]

/-- A table from `XkbGetMap` for the same three keys. Every layout of the key has `width` levels. -/
private def exactKey (key : XkbMap.Key) : Option Keymap :=
  Keymap.ofXkb 8 10 ⟨8,#[⟨1,1,#[0xffe1]⟩,⟨1,1,#[0xfe03]⟩,key]⟩
    (.modifierMapping 1 ⟨#[8,0,0,0,0,0,0,9]⟩)

private def exactTexts (key : XkbMap.Key) (states : List UInt16) : Option (List (Option String)) :=
  (exactKey key).map fun m => states.map fun state => (m.translate 10 state true).bind Keymap.text?

private def fourLevels (layouts : List (Array UInt32)) : XkbMap.Key :=
  ⟨layouts.length.toUInt8,4,layouts.toArray.flatten⟩

/-- Every wrong row above, right, and the rows that the core table has right too. The states are the
six of `xkbStates`, then the third layout with Q, Shift+Q, AltGr+Q. -/
private def byLayout : List (String × List (Array UInt32) × List String) :=
  let us : Array UInt32 := #[0x71,0x51,0,0]
  let de : Array UInt32 := #[0x71,0x51,0x40,0x7d9]
  let ru : Array UInt32 := #[0x6ca,0x6ea,0,0]
  [("us,de, key Q", [us,de], ["q","q","Q","q","@","Ω","q","Q","q"]),
   ("us,de, key 2", [#[0x32,0x40,0,0],#[0x32,0x22,0xb2,0xac3]],
     ["2","2","@","2","²","⅛","2","@","2"]),
   ("us,de,ru, key Q", [us,de,ru], ["q","q","Q","q","@","Ω","й","Й","й"]),
   ("de, key Q", [de], ["q","@","Ω","q","@","Ω","q","Q","@"]),
   ("de,ru, key Q", [de,ru], ["q","@","Ω","й","й","Й","q","Q","@"]),
   ("de,fr, key 2", [#[0x32,0x22,0xb2,0xac3],#[0xe9,0x32,0x7e,0xac3]],
     ["2","²","⅛","é","~","⅛","2","\"","²"])]

private def runExact : IO Nat := do
  let mut n := 0
  for (name,layouts,expected) in byLayout do
    n := n + (← expect s!"by layout: {name}"
      (exactTexts (fourLevels layouts) (xkbStates ++ [0x4000,0x4001,0x4080]) ==
        some (expected.map some)))
  let q : Array UInt32 := #[0x71,0x51,0x40,0x7d9]
  n := n + (← expect "by layout: four layouts of four levels, each at its place" (Id.run do
    let key := fourLevels ((List.range 4).map fun g => (Array.range 4).map fun l => (0x61 + 4*g + l).toUInt32)
    let some m := exactKey key | return false
    return m.isExact && m.usesXkb && (List.range 4).all fun g => (List.range 4).all fun l =>
      let state := (0x2000*g + 0x80*(l/2) + l%2).toUInt16
      (m.select 10 state true).map Prod.fst == some (0x61 + 4*g + l).toUInt32))
  n := n + (← expect "by layout: a missing layout follows the rule of the key"
    (exactTexts ⟨0x42,4,q ++ #[0x6ca,0x6ea,0,0]⟩ [0x4000,0x6000] == some [some "й",some "й"] &&
     exactTexts ⟨0x82,4,q ++ #[0x6ca,0x6ea,0,0]⟩ [0x4080,0x6000] == some [some "@",some "q"]))
  n := n + (← expect "by layout: missing levels, NoSymbol and VoidSymbol"
    (exactTexts ⟨1,1,#[0x20]⟩ [0,1,0x80,0x81] == some (List.replicate 4 (some " ")) &&
     exactTexts ⟨1,3,#[0x71,0x51,0x40]⟩ [0x80,0x81] == some [some "@",some "@"] &&
     exactTexts ⟨1,4,#[0x71,0x51,0,0x7d9]⟩ [0x80,0x81] == some [none,some "Ω"] &&
     exactTexts ⟨1,4,#[0x71,0x51,0xffffff,0]⟩ [0,0x80] == some [some "q",none] &&
     exactTexts ⟨2,2,#[0x71,0x51,0,0]⟩ [0x2000,0x2080] == some [none,none] &&
     exactTexts ⟨0,0,#[]⟩ [0,0x80] == some [none,none]))
  n := n + (← expect "by layout: a fifth level is never reached"
    (exactTexts ⟨1,5,q ++ #[0x7a]⟩ xkbStates ==
      some (["q","@","Ω","q","@","Ω"].map some)))
  let locks : List UInt32 := [0xff7f,0xfe03,0xffe5]
  let modifiers := Wire.ReplyData.modifierMapping 1 ⟨#[0,10,0,0,8,0,0,9]⟩
  let single := locks.toArray.map fun k => (⟨1,1,#[k]⟩ : XkbMap.Key)
  let locked := Keymap.ofXkb 8 12 ⟨8,single ++ #[⟨1,2,#[0xff9c,0xffb1]⟩,⟨1,4,#[0x71,0x51,0xe6,0xc6]⟩]⟩
    modifiers
  let text := fun code state => locked.bind fun m => (m.translate code state true).bind Keymap.text?
  n := n + (← expect "by layout: Num Lock and Caps Lock choose as in a core table"
    (text 11 0x10 == some "1" && (text 11 0x11).isNone && (text 11 0).isNone &&
     text 11 0x01 == some "1" && text 12 0x82 == some "Æ" && text 12 0x02 == some "Q" &&
     text 12 0x80 == some "æ"))
  let core := Keymap.create 8 12 1 (locks ++ [0,0]).toArray 1 ⟨#[0,10,0,0,8,0,0,9]⟩ true
  n := n + (← expect "by layout: the modifiers are those of the core table"
    ((List.range 256).all fun s => (locked.map (·.modifiers s.toUInt16)).isSome &&
      locked.map (·.modifiers s.toUInt16) == core.map (·.modifiers s.toUInt16)))
  n := n + (← expect "by layout: every keycode of the setup is needed"
    ((Keymap.ofXkb 8 11 ⟨8,single⟩ modifiers).isNone && (Keymap.ofXkb 8 9 ⟨8,single⟩ modifiers).isNone &&
     (Keymap.ofXkb 7 10 ⟨8,single⟩ modifiers).isNone && (Keymap.ofXkb 8 10 ⟨8,single⟩ modifiers).isSome &&
     (Keymap.ofXkb 8 10 ⟨8,single⟩ (.modifierMapping 1 ⟨#[0,0,0,0,0,0,0,11]⟩)).isNone &&
     (Keymap.ofXkb 8 10 ⟨8,single⟩ (.modifierMapping 2 ⟨#[0]⟩)).isNone &&
     (Keymap.ofXkb 8 10 ⟨8,single⟩ (.atom 1)).isNone))
  return n

private def runLayouts : IO Nat := do
  let mut n := 0
  for row in measured do
    n := n + (← expect s!"XKB on: {row.name}"
      (texts row.width row.syms true xkbStates == some (row.xkb.map some)))
    n := n + (← expect s!"XKB off: {row.name}"
      (texts row.width row.syms false coreStates == some (row.core.map some)))
  -- The key E of `de` is not in the measured table; its symbols are those of xkb-data.
  let euro : List UInt32 := [0x65,0x45,0x65,0x45,0x20ac,0x20ac,0x20ac]
  n := n + (← expect "de, key E: AltGr gives the euro sign with XKB only"
    (texts 7 euro true [0x00,0x80] == some [some "e",some "€"] &&
     texts 7 euro false [0x00,0x80] == some [some "e",some "e"]))
  n := n + (← expect "in a core table a third and a fourth layout read as the first"
    (texts 15 [0x71,0x51,0x71,0x51,0x40,0x7d9,0x6ca,0x6ea] true [0x4000,0x6000,0x4080] ==
      some [some "q",some "q",some "@"]))
  n := n + (← expect "an empty pair of the second layout reads the first"
    (texts 10 [0x71,0x51] true [0x2000,0x2001,0x2080] == some [some "q",some "Q",some "q"]))
  n := n + (← expect "a third level outside the width reads as without AltGr"
    (texts 4 [0x71,0x51,0x6ca,0x6ea] true [0x80,0x81,0x2080] ==
      some [some "q",some "Q",some "й"] &&
     texts 1 [0x71] true [0x80,0x81,0x2080] == some [some "q",some "Q",some "q"]))
  n := n + (← expect "third level with only one symbol"
    (texts 6 [0x71,0x51,0,0,0x40,0] true [0x80,0x81] == some [some "@",some "@"] &&
     texts 6 [0x71,0x51,0,0,0,0x7d9] true [0x80,0x81] == some [none,some "Ω"]))
  -- Keys 8 to 11: Mode_switch (Mod3), AltGr (Mod5), the key, and AltGr again, on the row of Shift.
  let both := fun xkb => Keymap.create 8 11 6
    #[0xff7e,0,0,0,0,0, 0,0xfe03,0,0,0,0, 0x71,0x51,0x6ca,0x6ea,0x40,0x7d9, 0xfe03,0,0,0,0,0]
    1 ⟨#[11,0,0,0,0,8,0,9]⟩ xkb
  let selected := fun xkb state => (both xkb).bind fun m => (m.select 10 state true).map Prod.fst
  n := n + (← expect "without XKB, Mode_switch and AltGr act together"
    (selected false 0x20 == some 0x6ca && selected false 0x80 == some 0x6ca &&
     selected false 0xa1 == some 0x6ea && selected false 0x2000 == some 0x71))
  n := n + (← expect "with XKB, Mode_switch is not read and AltGr counts in any column"
    (selected true 0x20 == some 0x71 && selected true 0x80 == some 0x40 &&
     selected true 0x2020 == some 0x6ca))
  n := n + (← expect "AltGr counts on the rows Mod1 to Mod5 only"
    (selected true 0x01 == some 0x51 && selected false 0x01 == some 0x51))
  -- Num Lock (Mod2) and Caps Lock choose inside the pair of the third level.
  let locks := Keymap.create 8 12 6
    #[0xff7f,0,0,0,0,0, 0xfe03,0,0,0,0,0, 0xffe5,0,0,0,0,0, 0,0,0,0,0xff9c,0xffb1,
      0x71,0x51,0,0,0xe6,0xc6] 1 ⟨#[0,10,0,0,8,0,0,9]⟩ true
  let locked := fun code state => locks.bind fun m => (m.translate code state true).bind Keymap.text?
  n := n + (← expect "Num Lock and Caps Lock inside the third level"
    (locked 11 0x90 == some "1" && (locked 11 0x91).isNone && locked 12 0x82 == some "Æ" &&
     locked 12 0x80 == some "æ"))
  let differ := measured.any fun row => match layoutKey row.width row.syms false with
    | none => true
    | some m => (List.range 0x10000).any fun s =>
      m.select 10 s.toUInt16 true != m.selectCore 10 s.toUInt16 true
  n := n + (← expect "without XKB every state reads as the reference" (!differ))
  return n

/-- Exercise full mapping replies, malformed shapes, groups, locks and printable text. -/
def suite : Suite where
  name := "x11.keymap"
  run := do
    let layouts := (← runLayouts) + (← runExact)
    let some m := Keymap.ofReplies 8 18 (.keyboardMapping 4 symbols) (.modifierMapping 1 codes)
      | return ← expect "valid mapping rejected" false
    let logical := fun c s => (m.translate c s true).map KeyEvent.logical
    let text := fun c s => (m.translate c s true).bind Keymap.text?
    let selected := fun c state => (m.select c state true).map Prod.fst
    let mut n := layouts
    n := n + (← expect "preserve server symbol before folding aliases and case"
      (selected 8 0 == some 0x41 && text 8 0 == some "a" &&
       selected 9 1 == some 0x21 && selected 9 129 == some 0x7e1 &&
       selected 10 16 == some 0xffb1 && selected 10 17 == some 0xff9c &&
       (selected 17 0).isNone && (selected 18 0).isNone))
    let some sides := Keymap.create 8 9 1 #[0xffe1,0xffe2] 0 {}
      | return n + (← expect "Shift map" false)
    n := n + (← expect "left and right Shift survive local aliasing" (
      (sides.select 8 1 true).map (fun (k,e) => (k,e.logical)) == some (0xffe1,.shift) &&
      (sides.select 9 1 false).map (fun (k,e) => (k,e.logical)) == some (0xffe2,.shift)))
    n := n + (← expect "case and group fallback" (text 8 0 == some "a" &&
      text 8 1 == some "A" && text 8 2 == some "A" && text 8 3 == some "A" &&
      text 8 128 == some "a" && text 9 2 == some "1" && text 9 3 == some "!"))
    n := n + (← expect "alternate group" (text 9 128 == some "α" && text 9 129 == some "Α"))
    n := n + (← expect "keypad locks" (logical 10 0 == some .end && text 10 16 == some "1" &&
      logical 10 17 == some .end && text 10 1 == some "1"))
    n := n + (← expect "missing and void" ((logical 7 0).isNone && (logical 19 0).isNone &&
      (logical 17 0).isNone && (logical 18 0).isNone))
    n := n + (← expect "modifiers" (m.modifiers 0xff08 == {alt := true} &&
      m.modifiers 0x57 == {shift := true, control := true, «meta» := true, numLock := true, capsLock := true}))
    n := n + (← expect "text" (text 16 0 == some " " && (text 8 4).isNone &&
      (text 8 8).isNone && (text 8 64).isNone && ((m.translate 8 0 false).bind Keymap.text?).isNone))
    n := n + (← expect "transition" (m.translate 8 0 true true ==
      some {physical := 8, logical := .character 'a', down := true, «repeat» := true}))
    n := n + (← expect "legacy and Unicode" (Keysym.unicode? 0x06d1 == some 'я' &&
      Keysym.unicode? 0x0101f308 == some '🌈' && (Keysym.unicode? 0x0100d800).isNone &&
      (Keysym.unicode? 0x01110000).isNone && Keysym.logical 0xffe0 == .function 35 &&
      Keysym.logical 0xff51 == .left && Keysym.logical 0xfe20 == .tab &&
      Keysym.logical 0x123456 == .other 0x123456))
    n := n + (← expect "invalid maps" ((Keymap.create 7 17 4 symbols 1 codes).isNone &&
      (Keymap.create 8 18 3 symbols 1 codes).isNone && (Keymap.create 8 18 4 symbols 2 codes).isNone &&
      (Keymap.create 8 18 4 symbols 1 ⟨#[0,0,0,0,0,0,0,19]⟩).isNone &&
      (Keymap.create 8 8 0 #[] 0 {}).isNone))
    let some lock := Keymap.create 8 9 2 #[0xffe6,0,0x31,0x21] 1 ⟨#[0,8,0,0,0,0,0,0]⟩
      | return n + (← expect "shift lock map" false)
    return n + (← expect "shift lock" ((lock.translate 9 2 true).bind Keymap.text? == some "!"))

end Tests.X11.Keymap
