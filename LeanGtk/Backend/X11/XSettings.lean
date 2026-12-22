import LeanGtk.Core.Bytes.Reader
import Std.Data.TreeMap.Basic

/-! # XSETTINGS property and preference snapshot (Plan.md §3.4, §4.9–10)

[Format](https://specifications.freedesktop.org/xsettings/latest/), §4.
The owner supplies the byte order independently of the X11 connection.
Consume a complete format-8 property before replacing the previous snapshot.
Retain opaque STRING8 values until a known setting requires UTF-8.
-/

namespace LeanGtk.X11.XSettings
open Bytes

/-- All three wire types. Color components retain their full 16-bit precision. -/
inductive Value where
  | integer (i : Int32)
  | string (data : ByteArray)
  | color (red green blue alpha : UInt16)
  deriving DecidableEq

/-- The per-name change serial may wrap independently of the property read. -/
structure Entry where
  changed : UInt32
  value : Value
  deriving DecidableEq

/-- All entries from one manager property, indexed by exact ASCII name. -/
structure Snapshot where
  serial : UInt32
  entries : Std.TreeMap String Entry

/-- Absent fields allow the desktop integration to apply a fallback. -/
structure Preferences where
  dark : Option Bool := none
  highContrast : Option Bool := none
  reduceMotion : Option Bool := none
  textScale : Option Rat := none
  deriving DecidableEq, Repr

private def nameOK (s : String) : Bool := Id.run do
  let mut first := true
  for c in s do
    if c == '/' then
      if first then return false
      first := true
    else
      if !(c.isAlpha || c == '_' || (!first && c.isDigit)) then return false
      first := false
  return !first

private def bad (pos : Nat) (reason : String) := Error.malformed "XSETTINGS" pos reason

/-- Decode integer, string and color records with four-byte padding. Count,
aggregate wire length and individual strings are checked before allocation. -/
def decode (lim : Limits) (b : ByteArray) : Result Snapshot := do
  lim.check .displayReply b.size
  let (order,r) ← (Reader.ofBytes b "XSETTINGS").u8
  if order > 1 then throw (bad 0 "byte order")
  let word := if order == 0 then Reader.u32le else Reader.u32be
  let half := if order == 0 then Reader.u16le else Reader.u16be
  let (_,r) ← r.skip 3
  let (serial,r) ← word r
  let (count,r) ← word r
  lim.check .eventQueue count.toNat
  if count.toNat > r.remaining / 16 then throw (bad 8 "impossible record count")
  let mut r := r
  let mut entries : Std.TreeMap String Entry := ∅
  for _ in [:count.toNat] do
    let start := r.pos
    let (tag,next) ← r.u8
    let (_,next) ← next.skip 1
    let (length,next) ← half next
    lim.check .paragraphBytes length.toNat
    let (bytes,next) ← next.bytesN length.toNat
    let some name := String.fromUTF8? bytes | throw (bad (start+4) "name encoding")
    if !nameOK name || entries.contains name then throw (bad (start+4) "invalid or duplicate name")
    let (_,next) ← next.align 4
    let (changed,next) ← word next
    let (value,after) ← (show Result (Value × Reader) from do
      match tag with
      | 0 =>
        let (i,last) ← word next
        return (.integer i.toInt32,last)
      | 1 =>
        let (size,next) ← word next
        lim.check .paragraphBytes size.toNat
        let (data,next) ← next.bytesN size.toNat
        let (_,last) ← next.align 4
        return (.string data,last)
      | 2 =>
        let (red,a) ← half next
        let (green,b) ← half a
        let (blue,c) ← half b
        let (alpha,last) ← half c
        return (.color red green blue alpha,last)
      | _ => throw (bad start "unknown value type"))
    r := after
    entries := entries.insert name ⟨changed,value⟩
  if !r.atEnd then throw (bad r.pos "trailing data")
  return ⟨serial,entries⟩

private def integer (s : Snapshot) (name : String) : Result (Option Int) := do
  let some e := s.entries[name]? | return none
  let .integer n := e.value | throw (.protocol "XSETTINGS" ("expected integer " ++ name))
  return some n.toInt

-- GNOME reports DPI in 1024ths. Avoid applying the window scale twice.
private def textScale (s : Snapshot) : Result (Option Rat) := do
  let unscaled ← integer s "Gdk/UnscaledDPI"
  let chosen ← if unscaled.isSome then pure unscaled else integer s "Xft/DPI"
  let some dpi := chosen | return none
  if dpi == -1 then return none
  let window ← if unscaled.isSome then pure none else integer s "Gdk/WindowScalingFactor"
  let factor := window.getD 1
  if dpi ≤ 0 || factor ≤ 0 then throw (.protocol "XSETTINGS" "invalid DPI or scale")
  return some ((dpi : Rat) / (96 * 1024 * (factor : Rat)))

/-- GTK theme names are hints. Recognize the conventional dark/light suffixes
and HighContrast variants. Gtk/ColorScheme is a legacy palette. -/
def Snapshot.preferences (s : Snapshot) : Result Preferences := do
  let motion ← integer s "Gtk/EnableAnimations"
  if motion.any (fun v => v != 0 && v != 1) then throw (.protocol "XSETTINGS" "animation flag")
  let base : Preferences := {
    textScale := ← textScale s,reduceMotion := motion.map (· == 0)}
  let some e := s.entries["Net/ThemeName"]? | return base
  let .string b := e.value | throw (.protocol "XSETTINGS" "expected theme string")
  let some name := String.fromUTF8? b | throw (.protocol "XSETTINGS" "theme encoding")
  if name.contains '\x00' then throw (.protocol "XSETTINGS" "NUL in theme")
  let t := name.toLower
  let high := t == "highcontrast" || t == "highcontrastinverse" || t == "highcontrast-dark"
  let dark := if t.endsWith "-dark" || t == "highcontrastinverse" then some true
    else if t.endsWith "-light" || t == "highcontrast" || t == "adwaita" then some false else none
  return {base with dark,highContrast := if high then some true else none}

end LeanGtk.X11.XSettings
