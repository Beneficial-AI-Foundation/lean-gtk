import LeanGtk.Backend.Headless
import LeanGtk.Backend.Mac.Backend
import LeanGtk.Backend.X11.Backend
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Cross-backend frame conformance (Plan.md §3.4, §4.10 B-9)

Each adapter runs the same program and script. Compare every publication in
opaque RGBA, including repeated exposures and turns without a frame. For X11
the observed image comes from replaying the actual PutImage packets against
a simulated 24-bit display. The AppKit adapter sends flat ABI records and
checks every complete buffer handed to the native presentation function.
No display server or platform font lookup is used.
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

private abbrev M := Mac.Backend.State Nat Nat Nat Nat lim
private abbrev MO := LeanGtk.Backend.Output Nat Nat

-- The shim returns a 48-byte header followed by a zero-padded UTF-8 field.
-- Positions are signed 1/64 points and the primary AppKit button is zero.
private def nativeRecord (tag : UInt32) (x y : Int32 := 0) (scale : UInt32 := 0)
    (label : String := "") : ByteArray :=
  let w := (Bytes.Writer.empty 128).u32le tag |>.zeros 12 |>.i32le x |>.i32le y
  let w := w.zeros 8 |>.u32le scale |>.u32le 0 |>.u32le label.utf8ByteSize.toUInt32 |>.u32le 0
  ((w.append label.toUTF8).zeros (80 - label.utf8ByteSize)).bytes

private def macStart (fonts : LayoutFonts lim) (now : Instant := 0) : Result (M × MO) :=
  Mac.Backend.start program {fonts,controlMotion := false} (nativeRecord 1 2048 2048 64) .ordinary now

-- Consume the actual present operations. Reading Runtime.front here would
-- miss accidental publication of partial damage or stale layer contents.
private def macDrain (first : M × MO) : Option (M × Sample) := do
  let api : LeanGtk.Backend.Interface M Nat Nat Nat := Mac.Backend.interface
  let mut result := first
  let mut sample : Sample := {}
  for _ in [:lim.eventQueue] do
    let (s,o) := result
    guard (o.display.isEmpty && o.exit.isNone && o.outputs.size == 1)
    let some out := o.outputs[0]? | none
    guard (out.errors.isEmpty && out.display.isEmpty && out.retry.isEmpty &&
      out.retryCommands.isEmpty && out.exit.isNone && out.wakeAt.isNone &&
      out.present.size == o.uploaded && o.uploaded == (if out.published then 1 else 0))
    for op in out.present do
      guard (op.format == .rgba && op.rect == ⟨0,0,32,32⟩ && op.bytes.size == 4096)
      sample := {sample with frames := sample.frames.push op.bytes}
    sample := {sample with messages := sample.messages ++ out.processed}
    if !o.more then
      guard (o.readLimit == 128)
      return (s,sample)
    guard (o.readLimit == 0 && o.wakeAt.isNone)
    result ← (api.step s .pump).toOption
  none

private def mac : Adapter M where
  start fonts := do macDrain (← (macStart fonts).toOption)
  send s action := do
    let api : LeanGtk.Backend.Interface M Nat Nat Nat := Mac.Backend.interface
    -- The ABI has no gesture timestamp. Supply the corresponding
    -- monotone host sample before each native mouse record.
    let (s,before) ← match action with
      | .button _ ms => do macDrain (← (api.step s (.clock (ms.toNat * 1000000))).toOption)
      | _ => some (s,({} : Sample))
    let input : HostInput Nat Nat := match action with
      | .button down _ => .display (nativeRecord (if down then 11 else 12) 1024 1024)
      | .clock now => .clock now
      | .expose => .display (nativeRecord 7)
    let (next,after) ← macDrain (← (api.step s input).toOption)
    return (next,⟨before.frames ++ after.frames,before.messages ++ after.messages⟩)

private def macLifecycle (fonts : LayoutFonts lim) : Bool := Id.run do
  let api : LeanGtk.Backend.Interface M Nat Nat Nat := Mac.Backend.interface
  let .ok (s,initial) := macStart fonts 7000 | return false
  if initial.wakeAt != some 50007000 || initial.more || initial.readLimit != 128 then return false
  if (api.step s (.display ((nativeRecord 7).push 0))).isOk ||
      (api.step s (.native (.window .expose))).isOk || (api.step s (.scale .one)).isOk ||
      (api.step s (.retry [])).isOk ||
      (Mac.Backend.start program {fonts} (nativeRecord 7)).isOk then return false
  let .ok (s,key) := api.step s (.display (nativeRecord 14 (label := "a"))) | return false
  if !key.more || key.readLimit != 0 || key.wakeAt.isSome ||
      (api.step s (.clock 42)).isOk then return false
  let some first := key.outputs[0]? | return false
  let [⟨.key k,false⟩] := first.events | return false
  let .ok (s,text) := api.step s .pump | return false
  let some second := text.outputs[0]? | return false
  let [⟨.text (.commit "a"),false⟩] := second.events | return false
  if !k.down || text.more || text.readLimit != 128 then return false
  let .ok (s,resize) := api.step s (.display (nativeRecord 1 2560 2048 128)) | return false
  let some out := resize.outputs[0]? | return false
  let #[op] := out.present | return false
  if resize.more || resize.uploaded != 1 || op.rect != ⟨0,0,80,64⟩ ||
      op.bytes.size != 80*64*4 || !out.errors.isEmpty || s.runtime.cfg.context.scale.factor != 2 then
    return false
  let .ok (s,closed) := api.step s (.display (nativeRecord 4)) | return false
  return closed.exit == some 0 && !closed.more && closed.readLimit == 0 &&
    closed.wakeAt.isNone && s.runtime.closed && !(api.step s .pump).isOk

private def macScale (fonts : LayoutFonts lim) : Bool := Id.run do
  let .ok (s,_) := macStart fonts | return false
  let .ok (held,_) := Mac.Backend.step s (.display (nativeRecord 11 1024 1024)) | return false
  if held.runtime.host.route.grab.isNone then return false
  let .ok (moved,out) := Mac.Backend.step held (.display (nativeRecord 1 2048 2048 128))
    | return false
  let .ok (released,_) := Mac.Backend.step moved (.display (nativeRecord 12 1024 1024))
    | return false
  let .ok (fresh,_) := Mac.Backend.start program {fonts,controlMotion := false}
      (nativeRecord 1 2048 2048 128) | return false
  let some root := moved.runtime.host.route.root | return false
  return root.box.size == ⟨32,32⟩ && out.uploaded == 1 &&
    moved.runtime.host.route.grab.isNone && moved.runtime.host.route.pointer == some ⟨16,16⟩ &&
    moved.runtime.host.route.activation.issued == held.runtime.host.route.activation.issued &&
    released.runtime.model == 0 && fresh.runtime.cfg.target.w == 64

private def macShutdown (fonts : LayoutFonts lim) : Bool := Id.run do
  let p : Program Nat Nat Nat Nat := {
    init := (0,[.task ⟨fun _ => 3⟩])
    update := fun msg n => (n+msg,[])
    scene := fun n => Window (toString n) (.emit {
      kind := .button,handlers := {onAppear := some 1,onDisappear := some 4}})}
  let .ok (s,init) := Mac.Backend.start p {fonts} (nativeRecord 1 2048 2048 64)
    | return false
  let some first := init.outputs[0]? | return false
  let .ok (s,_) := Mac.Backend.step s .pump | return false
  let .ok (s,closing) := Mac.Backend.step s (.native (.window .disconnected)) | return false
  let some out := closing.outputs[0]? | return false
  let .ok (s,last) := Mac.Backend.step s .pump | return false
  return init.more && first.tasks.size == 1 && closing.more && closing.exit.isNone &&
    out.cancelTasks == [0] && last.exit == some 0 && s.runtime.model == 5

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
    let c ← expect "AppKit geometry, text, wake, shutdown and invalid input" (macLifecycle fonts)
    let d ← expect "B-9 AppKit present buffers match headless RGBA and messages"
      (replay mac fonts == some expected)
    let e ← expect "AppKit scale cancels grabs and preserves logical pointer" (macScale fonts)
    let f ← expect "AppKit drains lifecycle and task cancellation before exit" (macShutdown fonts)
    return a+b+c+d+e+f

end Tests.Backend.Conformance
