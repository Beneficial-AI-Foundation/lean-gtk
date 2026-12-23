import LeanGtk.Core.Intern
import LeanGtk.Backend.DBus.Wire.Value
import LeanGtk.Backend.X11.Atoms
import LeanGtk.Text.Attributed
import Tests.Kit.Suite

/-! # Interning real string, atom and style values (Plan.md §8.4 P-2) -/

namespace Tests.Core.Intern
open LeanGtk LeanGtk.Intern

-- Force all constructor tags and all floating-point bit patterns to collide.
local instance : Hashable DBus.Wire.Atom := ⟨fun _ => 0⟩

-- A coarse hash deliberately omits weight, color and link metadata.
local instance : Hashable Attributed.Style := ⟨fun s => hash (s.underline,s.strike)⟩

private def roundtrip {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (xs distinct : Array α) (slots : Array Nat) : Bool :=
  let b := pack xs
  b.slots == slots && b.table.values == distinct && b.decode == xs &&
    (Array.finRange b.slots.size).all fun i =>
      let sym := b.symbol i
      b.table.lookup sym.value == some sym && xs[i.val]? == some sym.value

private def strings : Bool := Id.run do
  let first := (Table.empty String).intern "é"
  let second := first.next.intern "é"
  let third := second.next.intern (String.ofList ['é'])
  let kept := third.keep (second.keep first.symbol)
  return !first.hit && !second.hit && third.hit && third.symbol == kept &&
    third.keep second.symbol != kept && kept.value == "é" &&
    (third.next.lookup "É").isNone &&
    roundtrip (#[] : Array String) #[] #[] &&
    roundtrip #["", "日本語", "", "é", "é", "日本語"] #["","日本語","é","é"] #[0,1,0,2,3,1]

private def xNames : Bool := Id.run do
  let utf8 := "UTF8_STRING".toUTF8
  let raw := ByteArray.mk #[255,0,128]
  let atoms : X11.Atoms.Cache .default :=
    { entries := [(utf8,73),(raw,192)], entryBound := by decide, bytesBound := by decide }
  let b := pack #[raw,utf8,raw]
  return b.slots == #[0,1,0] &&
    b.decode.map atoms.lookup == #[some 192,some 73,some 192]

private def dbus : Bool :=
  let a : DBus.Wire.Atom := .double 0
  let b : DBus.Wire.Atom := .double 0x8000000000000000
  let c : DBus.Wire.Atom := .string "/settings"
  let d : DBus.Wire.Atom := .objectPath "/settings"
  roundtrip #[a,b,c,d,c,b,a] #[a,b,c,d] #[0,1,2,3,2,1,0]

private def styles : Bool := Id.run do
  let .ok link := Attributed.Link.parse .default "#settings" | return false
  let a : Attributed.Style := { underline := true }
  let b := {a with font := { weight := .bold }}
  let c := {b with color := some (.ofRgb 2 5 7)}
  let d := {c with link := some link}
  return roundtrip #[a,b,c,d,c,a,d] #[a,b,c,d] #[0,1,2,3,2,0,3]

/-- Distinguish values by full equality, regardless of hash collisions. -/
def suite : Suite where
  name := "core.intern"
  run := do
    let mut fails ← expect "Unicode spelling, missing keys and stable symbols" strings
    fails := fails + (← expect "raw X11 atom names retain server identifiers" xNames)
    fails := fails + (← expect "D-Bus atom types and signed zero under collisions" dbus)
    fails := fails + (← expect "attributed font, color and link differences" styles)
    return fails

end Tests.Core.Intern
