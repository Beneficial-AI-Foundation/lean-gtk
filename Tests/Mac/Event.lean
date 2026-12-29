import LeanGtk.Backend.Mac.Files
import LeanGtk.Event.Validate
import LeanGtk.Core.Bytes.Writer
import Tests.Kit.Suite

/-! # AppKit C layout and rejection cases (Plan.md §4.10 B-1, B-6) -/

namespace Tests.Mac.Event
open LeanGtk LeanGtk.Mac

-- Twelve little-endian words, then the 80-byte inline array, matching
-- offsetof assertions in Tests/Backend/AppKit.c. The last two words are the size of the text and the number of an
-- editor. In a record about the pointer they are whether it has a time, 1 or 2, and the time.
private def record (tag : UInt32) (code flags rep : UInt32 := 0)
    (x y dx dy : Int32 := 0) (scale precise : UInt32 := 0)
    (text : ByteArray := .empty) (stamp : Option UInt32 := none) : ByteArray :=
  let w := (Bytes.Writer.empty 128).u32le tag |>.u32le code |>.u32le flags |>.u32le rep
  let w := w.i32le x |>.i32le y |>.i32le dx |>.i32le dy
  let w := w.u32le scale |>.u32le precise
  let w := if 8 ≤ tag && tag ≤ 13 then w.u32le (if stamp.isSome then 1 else 2) |>.u32le (stamp.getD 0)
    else w.u32le text.size.toUInt32 |>.u32le 0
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

/-- The time of a record is beside its event, which stays the same. What says neither that there is a time nor
that there is none is refused, so also every record of the pointer from a shim without times. -/
private def times : Bool := Id.run do
  for tag in [8,9,10,11,12,13] do
    for stamp in [none,some 0,some 1,some 0x01020304,some 0xffffffff] do
      let b := record tag (x := 4) (y := 5) (stamp := stamp)
      if Event.stamp? b != stamp then return false
      let (.ok e,.ok plain) := (Event.decode .default b,Event.decode .default (record tag (x := 4) (y := 5)))
        | return false
      if e.raw != plain.raw || e.editor != 0 || (match e.raw with | .pointer p => p.gestureTimeMs.isSome | _ => false) then
        return false
      for n in [0:128] do
        if (Event.decode .default (b.extract 0 n)).isOk then return false
    -- The old layout, marks that are neither yes nor no, and a time without the mark.
    for (offset,value) in [(40,0),(40,3),(41,1),(43,1),(44,1),(47,1)] do
      let bad := corrupt (record tag) offset value
      if (Event.decode .default bad).isOk || (Event.stamp? bad).isSome then return false
  -- In other records the first word is the size of a text, also if it is 1.
  let key := record 14 (text := "a".toUTF8)
  return (Event.decode .default key).isOk && (Event.stamp? key).isNone && (Event.stamp? (record 2)).isNone &&
    !(Event.decode .default (corrupt (record 2) 40 1)).isOk && !(Event.decode .default (corrupt (record 2) 40 2)).isOk

/-! ## A pinch -/

private def pinch (code : UInt32) (x y change : Int32 := 0) : ByteArray := record 22 code (x := x) (y := y) (dx := change)

/-- What the runtime gets for a record, or `none` if it is refused. -/
private def pinched (b : ByteArray) (lim : Limits := .default) : Option (List RawEvent) :=
  match Service.decode lim b with
  | .ok (.magnify r) => some (r.events lim)
  | _ => none

private def heard (code : UInt32) : Option (List (MagnifyPhase × Int)) := do
  (← pinched (pinch code 1 2 7)).mapM fun
    | .magnify m => some (m.phase,m.change)
    | _ => none

private def pinchFields : Bool :=
  pinched (pinch 4 (-45) 77 (-6554)) == some [.magnify ⟨.changed,⟨⟨-45⟩,⟨77⟩⟩,-6554⟩] &&
    (match Magnify.decode .default (pinch 0x12345678 1 (-2) 3) with
      | .ok r => r == ⟨0x12345678,1,-2,3⟩
      | .error _ => false) &&
    -- The limits of the runtime: at least half, at most twice, and places within the largest side.
    pinched (pinch 4 0 0 Int32.minValue) == some [.magnify ⟨.changed,⟨0,0⟩,-32768⟩] &&
    pinched (pinch 4 0 0 Int32.maxValue) == some [.magnify ⟨.changed,⟨0,0⟩,65536⟩] &&
    pinched (pinch 4 Int32.maxValue Int32.minValue) ({Limits.default with side := 100}) ==
      some [.magnify ⟨.changed,⟨⟨6400⟩,⟨-6400⟩⟩,0⟩]

/-- Every phase of AppKit, and what it does not send as far as we know. -/
private def pinchPhases : Bool :=
  [(1,[(.began,7)]),(2,[(.changed,7)]),(4,[(.changed,7)]),(8,[(.ended,7)]),(16,[(.cancelled,0)]),(32,[]),
    (0,[(.changed,7)]),(64,[(.changed,7)]),(1 ||| 4,[(.began,7)]),(1 ||| 8,[(.began,7),(.ended,0)]),
    (1 ||| 16,[(.began,7),(.cancelled,0)]),(8 ||| 16,[(.cancelled,0)]),(4 ||| 8,[(.ended,7)]),
    (32 ||| 1,[(.began,7)]),(32 ||| 4,[(.changed,7)]),(0xffffffff,[(.began,7),(.cancelled,0)])].all
    fun ((code : UInt32),(want : List (MagnifyPhase × Int))) => heard code == some want

private def pinchRefused : Bool := Id.run do
  let b := pinch 4 1 2 3
  for n in [0:128] do
    if (Service.decode .default (b.extract 0 n)).isOk then return false
  for i in [0:128] do
    -- The tag, the phase, the place and the change may have any value, but nothing else.
    let field := (4 ≤ i && i < 8) || (16 ≤ i && i < 28)
    let c := corrupt b i 0xa5
    if (pinched c).isSome != field then return false
    if i ≥ 4 && !field && !Service.optional c then return false
  return !(Service.decode .default (b.push 0)).isOk && (pinched b {Limits.default with displayReply := 127}).isNone &&
    (pinched b {Limits.default with displayReply := 128}).isSome && !(Event.decode .default b).isOk

/-- Other records are what they were, and a pinch is nothing else. -/
private def pinchAlone : Bool :=
  let b := pinch 1 1 2 3
  let others := [record 2,record 11 1 (x := 5),record 13 (dx := 7) (precise := 1),record 14 (text := "a".toUTF8)]
  others.all (fun o => (pinched o).isNone && match Service.decode .default o,Event.decode .default o with
    | .ok (.event e),.ok f => e.raw == f.raw
    | _,_ => false) &&
    (match Files.notice? .default b with | .ok none => true | _ => false) && !Ime.isText b && !Service.isAction b

/-- AppKit's changes in a row, and the scale that a program reaches by them. -/
private def pinchScale : Bool :=
  let events := [pinch 1,pinch 4 0 0 32768,pinch 4 0 0 (-16384),pinch 8].flatMap fun b => (pinched b).getD []
  let factors := events.filterMap fun | .magnify m => some m.factor | _ => none
  factors.length == 4 && factors.foldl (· * ·) 1 == (3/2 : Rat) * (3/4)

/-- One cancellation for each open gesture, whatever cut it. -/
private def pinchCut : Bool :=
  let cuts : List (List RawEvent) := [[.window (.focus false)],[.window .unmapped],[.window .closed],
    (pinched (pinch 16 64 128)).getD []]
  cuts.all fun cut =>
    let run := fun (codes : List UInt32) =>
      (Validator.run .default {} (codes.flatMap (fun c => (pinched (pinch c 64 128)).getD []) ++ cut ++
        (pinched (pinch 4)).getD [] ++ (pinched (pinch 8)).getD [])).events.filterMap fun e => match e.raw with
          | .magnify m => some (m.phase,m.position)
          | _ => none
    let place : Point := ⟨1,2⟩
    run [1,4] == [(.began,place),(.changed,place),(.cancelled,place)] && run [32,4,8] == []

/-- Native values, field offsets, padding, truncation and caller budgets. -/
def suite : Suite where
  name := "mac.event"
  run := do
    let a ← expect "AppKit geometry and scale" geometry
    let b ← expect "AppKit pointer and scroll" mouse
    let c ← expect "AppKit keys, flags and text" keys
    let d ← expect "AppKit malformed records" invalid
    let e ← expect "AppKit keys with the number of an editor" numbered
    let f ← expect "AppKit pinch: fields and limits" pinchFields
    let g ← expect "AppKit pinch: phases" pinchPhases
    let h ← expect "AppKit pinch: malformed records" pinchRefused
    let i ← expect "AppKit pinch: other records" pinchAlone
    let j ← expect "AppKit pinch: changes multiply" pinchScale
    let k ← expect "AppKit pinch: a gesture that is cut" pinchCut
    let l ← expect "AppKit pointer: times" times
    return a+b+c+d+e+f+g+h+i+j+k+l

end Tests.Mac.Event
