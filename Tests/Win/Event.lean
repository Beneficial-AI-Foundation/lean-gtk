import LeanGtk.Backend.Win.Event
import LeanGtk.Core.Bytes.Writer
import Tests.Kit.Suite

/-! # Win32 records: layout, keys, text and refusals (Plan.md §4.10 B-1, B-6; docs/windows.md) -/

namespace Tests.Win.Event
open LeanGtk LeanGtk.Win

/-- A record at the offsets of docs/windows.md. -/
def record (tag : UInt32) (code flags rep : UInt32 := 0) (x y dx dy : Int32 := 0)
    (dpi lines virtual : UInt32 := 0) (text : List UInt16 := [])
    (stamp : Option UInt32 := none) : ByteArray :=
  let w := (Bytes.Writer.empty 136).u32le tag |>.u32le code |>.u32le flags |>.u32le rep
  let w := w.i32le x |>.i32le y |>.i32le dx |>.i32le dy
  let w := w.u32le dpi |>.u32le lines |>.u32le virtual |>.u32le (2 * text.length).toUInt32
  let bytes : List UInt8 := text.flatMap fun (u : UInt16) => [u.toUInt8, (u >>> 8).toUInt8]
  let w := (w.append bytes.toByteArray).zeros (80 - bytes.length)
  (w.u32le (stamp.getD 0) |>.u32le (if stamp.isSome then 1 else 0)).bytes

private def run (bs : List ByteArray) : Option (List RawEvent × State × Nat) :=
  bs.foldlM (fun (es, s, n) b => match Event.decode .default s b with
    | .ok o => some (es ++ o.events, o.state, n + o.dropped)
    | .error _ => none) ([], {}, 0)

private def units (s : String) : List UInt16 := Utf16.encode s.toList

private def typed (es : List RawEvent) : String :=
  es.foldl (fun s e => match e with | .text (.commit t) => s ++ t | _ => s) ""

private def keysOf (es : List RawEvent) : List KeyEvent :=
  es.filterMap fun e => match e with | .key k => some k | _ => none

private def geometry : Bool := Id.run do
  let some ([.window (.resized a), .window (.resized b), .pointer p], s, 0) := run
    [record 1 (x := 640) (y := 480) (dpi := 96), record 1 (x := 640) (y := 480) (dpi := 144),
     record 10 (x := -3) (y := 30)] | return false
  return a.w.units == 640*64 && a.h.units == 480*64 && b.w.units == 27307 && b.h.units == 320*64 &&
    s.scale.factor == 3/2 && p.position.x.units == -128 && p.position.y.units == 20*64

private def pointer : Bool := Id.run do
  let some ([.pointer l, .pointer r, .pointer m, .pointer f], _, _) := run
    [record 11 0 1, record 12 1, record 11 2, record 11 4] | return false
  return l.action == .down 1 && l.modifiers.shift && r.action == .up 3 && m.action == .down 2 &&
    f.action == .down 5

private def wheel : Bool := Id.run do
  let some ([_, .scroll up, .scroll fine, .scroll page, .scroll side], _, _) := run
    [record 1 (x := 640) (y := 480) (dpi := 96), record 13 (dy := 120) (lines := 3),
     record 13 (dy := -30) (lines := 3), record 13 (dy := -120) (lines := 0xffffffff),
     record 13 (dx := 120) (lines := 3)] | return false
  return up.delta == ⟨⟨0⟩, ⟨-48*64⟩⟩ && !up.precise && fine.delta == ⟨⟨0⟩, ⟨12*64⟩⟩ &&
    fine.precise && page.delta == ⟨⟨0⟩, ⟨480*64⟩⟩ && side.delta == ⟨⟨48*64⟩, ⟨0⟩⟩

private def keys : Bool := Id.run do
  -- é with a repeat, its release, the right arrow, F12, Control+A with its control character.
  let some (es, _, 0) := run
    [record 14 0x1A 0 1 (virtual := 0xDB) (text := units "é"), record 15 0x1A (virtual := 0xDB),
     record 14 0x14D (virtual := 0x27), record 14 0x58 (virtual := 0x7B),
     record 14 0x1E 4 (virtual := 0x41) (text := [1]),
     record 14 0x1C (virtual := 0x0D) (text := [13]), record 14 0x39 (virtual := 0x20) (text := [32]),
     record 14 0x21 16 (virtual := 0x46) (text := units "f")] | return false
  let ks := keysOf es
  return typed es == "é " && ks.map (·.logical) == [.character 'é', .other 0xDB, .right,
      .function 12, .character 'a', .enter, .space, .character 'f'] &&
    ks.map (·.physical) == [0x1A, 0x1A, 0x14D, 0x58, 0x1E, 0x1C, 0x39, 0x21] &&
    ks.map (·.down) == [true, false, true, true, true, true, true, true] &&
    (ks[0]?.any (·.repeat)) && (ks[4]?.any (·.modifiers.control)) && (ks[7]?.any (·.modifiers.alt))

private def altGr : Bool := Id.run do
  -- AltGr+Q types @ on a German layout. Without text it stays Control and Alt.
  let some (es, _, _) := run [record 14 0x10 36 (virtual := 0x51) (text := units "@"),
    record 14 0x10 36 (virtual := 0x51)] | return false
  let [a, b] := keysOf es | return false
  return typed es == "@" && !a.modifiers.control && !a.modifiers.alt && b.modifiers.control &&
    b.modifiers.alt && b.logical == .character 'q'

private def halves : Bool := Id.run do
  let press (us : List UInt16) := record 14 (virtual := 0xE7) (text := us)
  let up := record 15 (virtual := 0xE7)
  -- As measured: 😀 comes as two presses, each with a release.
  let some (es, s, 0) := run [press [0xD83D], up, press [0xDE00], up] | return false
  let some (fs, t, 2) := run [press [0xDE00], press [0xD83D], press (units "x")] | return false
  let some (gs, u, 2) := run [press [0xD83D], record 3, press [0xDE00]] | return false
  return typed es == "😀" && s.high.isNone && typed fs == "x" && t.high.isNone &&
    typed gs == "" && u.high.isNone

private def corrupt (b : ByteArray) (offset : Nat) (value : UInt8) : ByteArray :=
  if h : offset < b.size then b.set offset value h else b

private def invalid : Bool := Id.run do
  let ok (lim : Limits) (b : ByteArray) := (Event.decode lim {} b).isOk
  let b := record 2
  -- The second one has a time. Its first 128 bytes are a whole record of the layout before the time.
  for whole in [b, record 11 (x := 9) (stamp := some 7)] do
    if !ok .default whole then return false
    for n in [0:136] do
      if ok .default (whole.extract 0 n) then return false
  for bad in [b.push 0, record 0, record 16, record 2 1, record 2 (flags := 1), record 11 5,
      record 14 512, record 10 (flags := 1024), record 15 1 0 1, record 14 1 0 2,
      record 2 (x := 1), record 14 (y := 1), record 10 (dx := 1), record 10 (dpi := 96),
      record 10 (lines := 3), record 10 (virtual := 1), record 14 (virtual := 256),
      record 15 (text := units "a"), record 1 (x := 5) (y := 5),
      record 1 (x := -1) (y := 5) (dpi := 96), corrupt (record 14) 44 81,
      corrupt (record 14) 44 1, corrupt (record 14) 127 1,
      corrupt (record 14 (text := units "a")) 50 1] do
    if ok .default bad then return false
  let geometry := record 1 (x := 640) (y := 480) (dpi := 96)
  let letter := record 14 (text := units "é")
  return ok .default b && ok .default geometry && ok .default letter &&
    !ok {Limits.default with displayReply := 135} b && ok {Limits.default with displayReply := 136} b &&
    !ok {Limits.default with side := 639} geometry && ok {Limits.default with side := 640} geometry &&
    !ok {Limits.default with side := 640} (record 1 (x := 640) (y := 480) (dpi := 48)) &&
    !ok {Limits.default with paragraphBytes := 1} letter

private def text16 : Bool := Id.run do
  let cs := [0, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF].map Char.ofNat
  let us := Utf16.encode cs
  for n in [0:us.length + 1] do
    if Utf16.feed (Utf16.feed {} (us.take n)) (us.drop n) != {text := String.ofList cs} then
      return false
  return us.length == 12 && Utf16.unitsLE ⟨#[0x3D, 0xD8, 0, 0xDE, 7]⟩ == [0xD83D, 0xDE00]

/-- The time of the message stands beside the event and not in it. Every tag that has none refuses one. -/
private def times : Bool := Id.run do
  for tag in [8, 9, 10, 11, 12, 13] do
    for stamp in [none, some 0, some 1, some 0x01020304, some 0xffffffff] do
      let b := record tag (x := 4) (y := 5) (stamp := stamp)
      if Event.stamp? b != stamp then return false
      let (.ok out, .ok plain) := (Event.decode .default {} b, Event.decode .default {} (record tag (x := 4) (y := 5)))
        | return false
      if out.events != plain.events || out.events.any fun e =>
          match e with | .pointer p => p.gestureTimeMs.isSome | _ => false then return false
    -- A time without the mark, and a mark that is neither yes nor no.
    for (offset, value) in [(128, 1), (131, 1), (132, 2), (135, 1)] do
      if (Event.decode .default {} (corrupt (record tag) offset value)).isOk then return false
  for (tag, dpi) in [(1, 96), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (14, 0), (15, 0)] do
    if !(Event.decode .default {} (record tag (dpi := dpi))).isOk then return false
    for stamp in [0, 7] do
      if (Event.decode .default {} (record tag (dpi := dpi) (stamp := some stamp))).isOk then return false
  return true

/-- Offsets, conversions, keys, halves of characters and refusals. -/
def suite : Suite where
  name := "win.event"
  run := do
    let mut n := 0
    for (what, ok) in [("geometry and scale", geometry), ("buttons", pointer), ("wheel", wheel),
        ("keys and text", keys), ("AltGr", altGr), ("halves of characters", halves),
        ("damaged records", invalid), ("times", times), ("UTF-16 at every cut", text16)] do
      n := n + (← expect s!"Win32 {what}" ok)
    return n

end Tests.Win.Event
