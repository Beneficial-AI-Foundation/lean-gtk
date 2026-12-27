import LeanGtk.Backend.Mac.Event
import LeanGtk.Core.Bytes.Writer
import Tests.Kit.Suite

/-! # AppKit C layout and rejection cases (Plan.md §4.10 B-1, B-6) -/

namespace Tests.Mac.Event
open LeanGtk LeanGtk.Mac

-- Twelve little-endian words, then the 80-byte inline array, matching
-- offsetof assertions in Tests/Backend/AppKit.c.
private def record (tag : UInt32) (code flags rep : UInt32 := 0)
    (x y dx dy : Int32 := 0) (scale precise : UInt32 := 0)
    (text : ByteArray := .empty) : ByteArray :=
  let w := (Bytes.Writer.empty 128).u32le tag |>.u32le code |>.u32le flags |>.u32le rep
  let w := w.i32le x |>.i32le y |>.i32le dx |>.i32le dy
  let w := w.u32le scale |>.u32le precise |>.u32le text.size.toUInt32 |>.u32le 0
  ((w.append text).zeros (80 - text.size)).bytes

private def geometry : Bool := Id.run do
  let b := record 1 (x := 640*64) (y := 480*64) (scale := 128)
  let .ok e := Event.decode .default b | return false
  let some scale := e.scale | return false
  let .window (.resized s) := e.raw | return false
  return b.size == 128 && scale.factor == 2 && s.w.units == 40960 && s.h.units == 30720 &&
    !(Event.decode {Limits.default with side := 1279} b).isOk

private def mouse : Bool := Id.run do
  let .ok e := Event.decode .default (record 11 1 0x20000 (x := -45) (y := 77)) | return false
  let .pointer p := e.raw | return false
  let .ok f := Event.decode .default (record 13 (dx := 7) (dy := -8) (precise := 1)) | return false
  let .scroll s := f.raw | return false
  return p.action == .down 3 && p.position.x.units == -45 && p.position.y.units == 77 &&
    p.modifiers.shift && s.precise && s.delta.x.units == -7 && s.delta.y.units == 8

private def keys : Bool := Id.run do
  let a := record 14 14 0 1 (text := "é".toUTF8)
  let .ok e := Event.decode .default a | return false
  let [.key k,.text (.commit "é")] := e.events | return false
  let .ok modifier := Event.decode .default (record 16 55 0x100000) | return false
  let .key cmd := modifier.raw | return false
  let .ok shortcut := Event.decode .default (record 14 0 0x100000 (text := "a".toUTF8))
    | return false
  let .ok up := Event.decode .default (record 15 14 (text := "é".toUTF8)) | return false
  return k.logical == .character 'é' && k.repeat && k.down && cmd.logical == .meta &&
    cmd.down && cmd.modifiers.meta && shortcut.events.length == 1 && up.events.length == 1 &&
    !(Event.decode {Limits.default with paragraphBytes := 1} a).isOk

private def corrupt (b : ByteArray) (offset : Nat) (value : UInt8) : ByteArray :=
  if h : offset < b.size then b.set offset value h else b

/-- The number of the editor, which only a press has, at the last of the twelve words. -/
private def numbered : Bool := Id.run do
  let press := record 14 (text := "a".toUTF8)
  let .ok e := Event.decode .default (corrupt (corrupt press 44 7) 47 1) | return false
  let .ok plain := Event.decode .default press | return false
  let refused := fun (tag code flags : UInt32) => !(Event.decode .default (corrupt (record tag code flags) 44 1)).isOk
  return e.editor == 0x01000007 && e.label == "a" && e.raw == plain.raw && plain.editor == 0 &&
    refused 15 0 0 && refused 16 55 0x100000 && refused 11 0 0 && refused 4 0 0

private def invalid : Bool := Id.run do
  let b := record 2
  for n in [0:128] do
    if (Event.decode .default (b.extract 0 n)).isOk then return false
  for bad in [b.push 0,record 0,record 17,record 23,record 1,record 1 (x := -1) (scale := 64),
      record 2 1,record 11 255,record 13 (precise := 2),record 15 1 0 1,record 16 0,
      record 14 (text := ⟨#[0xff]⟩),corrupt b 44 1,corrupt b 127 1,corrupt (record 14) 40 81] do
    if (Event.decode .default bad).isOk then return false
  return !(Event.decode {Limits.default with displayReply := 127} b).isOk

/-- Native values, field offsets, padding, truncation and caller budgets. -/
def suite : Suite where
  name := "mac.event"
  run := do
    let a ← expect "AppKit geometry and scale" geometry
    let b ← expect "AppKit pointer and scroll" mouse
    let c ← expect "AppKit keys, flags and text" keys
    let d ← expect "AppKit malformed records" invalid
    let e ← expect "AppKit keys with the number of an editor" numbered
    return a+b+c+d+e

end Tests.Mac.Event
