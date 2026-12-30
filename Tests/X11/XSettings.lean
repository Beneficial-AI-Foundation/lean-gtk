import LeanGtk.Backend.X11.XSettings
import LeanGtk.Core.Bytes.Writer
import Tests.Kit.Suite
import Tests.X11.XSettingsCaller

/-! # XSETTINGS byte order, padding and preferences (Plan.md §4.9–10) -/

namespace Tests.X11.XSettings
open LeanGtk LeanGtk.Bytes LeanGtk.X11.XSettings

private def property (be : Bool) (rows : List (String × LeanGtk.X11.XSettings.Value)) : ByteArray := Id.run do
  let word := if be then Writer.u32be else Writer.u32le
  let half := if be then Writer.u16be else Writer.u16le
  let mut w := ((Writer.empty 256).u8 (if be then 1 else 0)).zeros 3
  w := word (word w 0x12345678) rows.length.toUInt32
  for (name,v) in rows do
    let tag := match v with | .integer _ => 0 | .string _ => 1 | .color .. => 2
    w := half ((w.u8 tag).u8 255) name.utf8ByteSize.toUInt16
    w := word ((w.append name.toUTF8).align 4) 0xfffffffe
    match v with
    | .integer i => w := word w i.toUInt32
    | .string b => w := ((word w b.size.toUInt32).append b).align 4
    | .color r g b a => w := half (half (half (half w r) g) b) a
  return w.bytes

private def rows : List (String × LeanGtk.X11.XSettings.Value) :=
  [("Net/ThemeName",.string "HighContrastInverse".toUTF8),("Gtk/EnableAnimations",.integer 0),
   ("Xft/DPI",.integer 245760),("Gdk/WindowScalingFactor",.integer 2),
   ("_Extra/Color1",.color 1 256 3 65535),("Opaque",.string ⟨#[255]⟩),("Signed",.integer (-2))]

private def valid (be : Bool) : Bool := Id.run do
  let b := property be rows
  let .ok s := decode .default b | return false
  let .ok p := s.preferences | return false
  if s.serial != 0x12345678 || p != ⟨some true,some true,some true,some (5/4)⟩ then return false
  for (name,v) in rows do
    if s.entries[name]? != some ⟨0xfffffffe,v⟩ then return false
  let .ok t := decode .default (property be (("Gdk/UnscaledDPI",.integer 147456)::rows))
    | return false
  let .ok q := t.preferences | return false
  return q.textScale == some (3/2)

private def invalid : Bool := Id.run do
  let b := property false rows
  for n in [:b.size] do
    if (decode .default (b.extract 0 n)).isOk then return false
  for name in ["","/","a/","9","a/9","a//b","a-b","é"] do
    if (decode .default (property false [(name,.integer 1)])).isOk then return false
  let duplicate := property true (rows ++ rows)
  let .ok invalidFlag := decode .default (property true [("Gtk/EnableAnimations",.integer 2)])
    | return false
  let .ok invalidTheme := decode .default (property true [("Net/ThemeName",.string ⟨#[255]⟩)])
    | return false
  return !invalidFlag.preferences.isOk && !invalidTheme.preferences.isOk &&
    !(decode .default duplicate).isOk && !(decode .default (b.push 0)).isOk &&
    !(decode .default (ByteArray.mk #[2] ++ b.extract 1 b.size)).isOk &&
    !(decode {Limits.default with displayReply := b.size - 1} b).isOk &&
    !(decode {Limits.default with eventQueue := 6} b).isOk &&
    !(decode {Limits.default with paragraphBytes := 2} b).isOk

/-- Both manager byte orders, opaque values, validation and all prefixes. -/
def suite : Suite where
  name := "x11.xsettings"
  run := do
    let a ← expect "little and big endian settings" (valid false && valid true)
    let b ← expect "malformed or oversized settings" invalid
    -- The properties written by hand from the specification, and the client between two owner queries.
    let c ← Tests.X11.XSettingsReader.suite.run
    let d ← Tests.X11.XSettingsCaller.suite.run
    return a+b+c+d

end Tests.X11.XSettings
