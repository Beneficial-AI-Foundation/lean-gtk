import LeanGtk.Backend.Headless
import LeanGtk.Backend.X11.Backend
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Cross-backend frame conformance (Plan.md §3.4, §4.10 B-9)

Each adapter runs the same program and script. Compare every publication in
opaque RGBA, including repeated exposures and turns without a frame. For X11
the observed image comes from replaying the actual PutImage packets against
a simulated 24-bit display. No display server or platform font lookup is used.
-/

namespace Tests.Backend.Conformance
open LeanGtk

/-- Small packets force a 32×32 frame to span several transport writes. -/
def lim := {Limits.default with eventQueue := 128,displayReply := 2048}

/-- A visible click and a one-shot timer change the counter independently. -/
def program : Program Nat Nat Nat Nat where
  init := (0,[.after 50000000 2])
  scene n := Window "Test" (Button (toString n) 1)
  update m n := (n+m,[])

/-- Gesture samples carry wrapping milliseconds. Host time is in nanoseconds. -/
inductive Action where
  | button (down : Bool) (ms : UInt8)
  | clock (now : Instant)
  | expose

/-- A complete click, samples on either side of a timer deadline and a redraw. -/
def script : List Action :=
  [.button true 10,.button false 20,.clock 49000000,.clock 50000000,.expose]

/-- Every publication and every delivered message for one script action. -/
structure Sample where
  frames : Array ByteArray := #[]
  messages : List Nat := []
  deriving BEq

/-- Adapter for a scale-one 32×32 opaque white window without control motion. -/
structure Adapter (S : Type) where
  start : LayoutFonts lim → Option (S × Sample)
  send : S → Action → Option (S × Sample)

/-- Run the script, preserving boundaries between inputs, including launch. -/
def replay {S : Type} (adapter : Adapter S) (fonts : LayoutFonts lim) :
    Option (Array Sample) := do
  let (first,initial) ← adapter.start fonts
  let mut trace := #[initial]
  let mut state := first
  for action in script do
    let (next,sample) ← adapter.send state action
    trace := trace.push sample
    state := next
  return trace

private abbrev H := Headless.Machine Nat Nat Nat lim

private def observe (m : H) : Option (H × Sample) := do
  guard (m.steps.all fun s => s.output.errors.isEmpty &&
    s.output.published == s.surface.isSome && s.surface.all fun f => f.w == 32 && f.h == 32)
  return (m,⟨m.steps.filterMap fun s => s.surface.map (·.bytes),
    m.steps.toList.flatMap fun s => s.output.processed⟩)

/-- Reference display with the same raster dimensions and input times. -/
def headless : Adapter H where
  start fonts := do
    let cfg : Runtime.Config Nat lim := {
      context := {fonts,constraints := .tight ⟨32,32⟩}
      target := {w := 32,h := 32,background := .ofRgb 255 255 255}}
    observe (← (Headless.start program cfg).toOption)
  send m action := do
    let event : HostInput Nat Nat := match action with
      | .button down ms => .native (.pointer {
          action := if down then .down 1 else .up 1
          position := ⟨16,16⟩,gestureTimeMs := some ms.toUInt32})
      | .clock now => .clock now
      | .expose => .native (.window .expose)
    observe (← (Headless.send program m event).toOption)

open LeanGtk.X11

-- Packed TrueColor with two keycodes, as in Tests.X11.Session.
private def packet : ByteArray :=
  ⟨#[1,0,11,0,0,0,29,0,
     7,0,0,0, 0,0,32,0, 255,255,31,0, 0,0,0,0,
     3,0,255,255, 1,1,0,1, 32,32,8,9, 0,0,0,0,
     88,89,90,0,
     24,32,32,0,0,0,0,0,
     42,0,0,0, 44,0,0,0, 255,255,255,0, 0,0,0,0, 0,0,0,0,
     0,4,0,3, 16,1,204,0, 1,0,1,0, 53,0,0,0, 0,1,24,1,
     24,0,1,0,0,0,0,0,
     53,0,0,0, 4,8,0,1, 0,0,255,0, 0,255,0,0, 255,0,0,0, 0,0,0,0]⟩

private def frame (bytes : Array UInt8) : ByteArray := ⟨bytes ++ Array.replicate (32-bytes.size) 0⟩

-- Seven InternAtoms, absent BIG extension, absent resource property,
-- two void creates, then keys and modifiers.
private def handshake : ByteArray := Id.run do
  let mut bytes := packet
  for n in [1:8] do
    bytes := bytes ++ frame #[1,0,n.toUInt8,0,0,0,0,0,100+n.toUInt8]
  return bytes ++ frame #[1,0,8] ++ frame #[1,0,9] ++ frame #[1,2,12,0,4] ++
    (Wire.Values.ofList 0 [97,65,98,66]).words ++ frame #[1,0,13]

-- This display accepts only 32-bpp BGRX tiles for its sole mapped drawable.
-- Check placement before copying so that clipping cannot hide a bad upload.
private def blit (screen : ByteArray) (bytes : ByteArray) : Option ByteArray := do
  let .putImage 2 0x200000 _ w h x y 0 24 pixels ←
    (Wire.GraphicsRequest.decode lim {standard := 65535} bytes).toOption | none
  guard (x.toInt ≥ 0 && y.toInt ≥ 0 && x.toInt + w.toNat ≤ 32 && y.toInt + h.toNat ≤ 32)
  let mut dst := screen
  for j in [:h.toNat] do
    for i in [:w.toNat] do
      let src := 4 * (j*w.toNat+i)
      let offset := 4 * ((y.toInt.toNat+j)*32+x.toInt.toNat+i)
      let colour := Rgba.ofRgb (Buf.rd pixels (src+2)) (Buf.rd pixels (src+1)) (Buf.rd pixels src)
      dst := Buf.wr4 dst offset colour
  return dst

private abbrev X := X11.Backend.State Nat Nat Nat Nat lim

private structure Display where
  backend : X
  screen : ByteArray := ⟨Array.replicate (4*32*32) 0⟩
  serial : Nat := 0

-- The frozen transition consumes one fragment, then pumps while requested.
-- This script has at most one publication per input. Require every such
-- publication to finish its upload before we advance the script.
private def turn (d : Display) (input : HostInput Nat Nat) : Option (Display × Sample) := do
  let api : LeanGtk.Backend.Interface X Nat Nat Nat := X11.Backend.interface
  let mut d := d
  let mut input := input
  let mut published := 0
  let mut sample : Sample := {}
  let mut pending := false
  for _ in [:lim.eventQueue] do
    let (state,o) ← (api.step d.backend input).toOption
    guard (o.display.size ≤ lim.displayReply && o.readLimit ≤ lim.displayReply &&
      (!o.more || (o.readLimit == 0 && o.wakeAt.isNone)) && o.exit.isNone)
    d := {d with backend := state}
    for out in o.outputs do
      guard (out.errors.isEmpty && out.present.isEmpty && out.display.isEmpty &&
        out.retry.isEmpty && out.retryCommands.isEmpty)
      if out.published then published := published + 1
      sample := {sample with messages := sample.messages ++ out.processed}
    let mut i := 0
    for _ in [:o.display.size / 4] do
      if i == o.display.size then break
      let hdr ← (Wire.Request.readHeader (o.display.extract i (i+8))).toOption
      let stop := i + 4*hdr.length.units
      guard (i < stop && stop ≤ o.display.size)
      if hdr.opcode == 72 then
        let screen ← blit d.screen (o.display.extract i stop)
        d := {d with screen}
        pending := true
      d := {d with serial := d.serial+1}
      i := stop
    guard (i == o.display.size && o.uploaded ≤ 1)
    if o.uploaded == 1 then
      guard pending
      sample := {sample with frames := sample.frames.push d.screen}
      pending := false
    if !o.more then
      guard (!pending && published == sample.frames.size && published ≤ 1)
      return (d,sample)
    input := .pump
  none

private def x11 : Adapter Display where
  start fonts := do
    let cfg : X11.Backend.Config Nat lim := {
      startup := {title := "Test",size := ⟨32,32⟩},fonts,controlMotion := false,quantum := 3}
    let (backend,hello) ← (X11.Backend.start program cfg).toOption
    guard (hello.display[0]? == some 108 && hello.readLimit ≥ handshake.size)
    turn {backend} (.display handshake)
  send d action := do
    guard (d.serial < 256)
    let seq := d.serial.toUInt8
    let event : HostInput Nat Nat := match action with
      | .button down ms =>
        .display (frame #[if down then 4 else 5,1,seq,0,ms,0,0,0,
          42,0,0,0, 0,0,32,0, 0,0,0,0, 16,0,16,0, 16,0,16,0, 0,0,1,0])
      | .clock now => .clock now
      | .expose => .display (frame #[12,0,seq,0,0,0,32,0,0,0,0,0,32,0,32,0])
    turn d event

private def meaningful (trace : Array Sample) : Bool := Id.run do
  let #[a,b,c,d,e,f] := trace | return false
  let #[initial,held,clicked,timed,exposed] := trace.flatMap (·.frames) | return false
  return [a,b,c,d,e,f].map (·.frames.size) == [1,1,1,0,1,1] &&
    [a,b,c,d,e,f].map (·.messages) == [[],[],[1],[],[2],[]] &&
    initial != held && held != clicked && clicked != timed && timed == exposed

/-- Require a nontrivial reference before comparing every input and frame. -/
def suite : Suite where
  name := "backend.conformance"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "conformance font" false
    let fonts := LayoutFonts.single face
    let some expected := replay headless fonts | return ← expect "headless trace" false
    let a ← expect "headless press, click, timer and exposure" (meaningful expected)
    let some actual := replay x11 fonts | return a + (← expect "X11 display transcript" false)
    let b ← expect "B-9 X11 uploads match headless RGBA and messages" (actual == expected)
    return a+b

end Tests.Backend.Conformance
