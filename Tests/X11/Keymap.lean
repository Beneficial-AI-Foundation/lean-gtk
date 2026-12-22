import LeanGtk.Backend.X11.Keymap
import Tests.Kit.Suite

/-! # Synthetic X11 keyboard maps (Plan.md §4.10 B-6) -/

namespace Tests.X11.Keymap
open LeanGtk LeanGtk.X11

private def symbols : Array UInt32 :=
  #[0x41,0,0,0, 0x31,0x21,0x7e1,0, 0xff9c,0xffb1,0,0,
    0xffe5,0,0,0, 0xffe9,0xffe7,0,0, 0xff7f,0,0,0, 0xffeb,0,0,0,
    0xfe03,0,0,0, 0x20,0,0,0, 0,0,0,0, 0xffffff,0,0,0]

private def codes : ByteArray := ⟨#[0,11,0,12,13,0,14,15]⟩

/-- Exercise full mapping replies, malformed shapes, groups, locks and printable text. -/
def suite : Suite where
  name := "x11.keymap"
  run := do
    let some m := Keymap.ofReplies 8 18 (.keyboardMapping 4 symbols) (.modifierMapping 1 codes)
      | return ← expect "valid mapping rejected" false
    let logical := fun c s => (m.translate c s true).map KeyEvent.logical
    let text := fun c s => (m.translate c s true).bind Keymap.text?
    let selected := fun c state => (m.select c state true).map Prod.fst
    let mut n := 0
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
