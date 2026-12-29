import LeanGtk.Backend.Wayland.Backend
import LeanGtk.Backend.Headless
import LeanGtk.Backend.Mac.Backend
import LeanGtk.Backend.Win.Backend
import LeanGtk.Backend.X11.Backend
import LeanGtk.View.Primitives
import Tests.Kit.Suite
import Tests.Win.Event

/-! # Cross-backend frame conformance (Plan.md §3.4, §4.10 B-9)

Each adapter runs the same program and script. Compare every publication in
opaque RGBA, including repeated exposures and turns without a frame. For X11
the observed image comes from replaying the actual PutImage packets against
a simulated 24-bit display. The AppKit adapter sends flat ABI records and
checks every complete buffer handed to the native presentation function.
The Win32 adapter does the same with records of its shim; that its loop then sends rows that rebuild
the whole buffer is proved (`win_rows_rebuild`).
The Wayland adapter keeps the shared mapping between frames, checks the whole
attached ARGB slot after partial writes, the damage and the commit packets.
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
  -- A record about the pointer has no text there, but says that it has no time.
  let size := if 8 ≤ tag && tag ≤ 13 then 2 else label.utf8ByteSize.toUInt32
  let w := w.zeros 8 |>.u32le scale |>.u32le 0 |>.u32le size |>.u32le 0
  ((w.append label.toUTF8).zeros (80 - label.utf8ByteSize)).bytes

private def macStart (fonts : LayoutFonts lim) (now : Instant := 0) : Result (M × MO) :=
  Mac.Backend.start program {fonts,controlMotion := false} (nativeRecord 1 2048 2048 64) .ordinary now

-- Consume the actual present operations. Reading Runtime.front here would
-- miss accidental publication of partial damage or stale layer contents.
private def drainFrames {S : Type} (api : LeanGtk.Backend.Interface S Nat Nat Nat) (first : S × MO)
    (side : Nat := 32) (record : Nat := 128) :
    Option (S × Sample) := do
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
      guard (op.format == .rgba && op.rect == ⟨0,0,side,side⟩ && op.bytes.size == 4*side*side)
      sample := {sample with frames := sample.frames.push op.bytes}
    sample := {sample with messages := sample.messages ++ out.processed}
    if !o.more then
      guard (o.readLimit == record)
      return (s,sample)
    guard (o.readLimit == 0 && o.wakeAt.isNone)
    result ← (api.step s .pump).toOption
  none

-- Neither driver passes on a time of the display, so a clock sample goes before each mouse record.
private def native {S : Type} (api : LeanGtk.Backend.Interface S Nat Nat Nat)
    (first : LayoutFonts lim → Result (S × MO)) (button : Bool → ByteArray) (expose : ByteArray)
    (record : Nat := 128) : Adapter S where
  start fonts := do drainFrames api (← (first fonts).toOption) (record := record)
  send s action := do
    let (s,before) ← match action with
      | .button _ ms => do drainFrames api (← (api.step s (.clock (ms.toNat * 1000000))).toOption) (record := record)
      | _ => some (s,({} : Sample))
    let input : HostInput Nat Nat := match action with
      | .button down _ => .display (button down)
      | .clock now => .clock now
      | .expose => .display expose
    let (next,after) ← drainFrames api (← (api.step s input).toOption) (record := record)
    return (next,⟨before.frames ++ after.frames,before.messages ++ after.messages⟩)

private def mac : Adapter M :=
  native Mac.Backend.interface macStart
    (fun down => nativeRecord (if down then 11 else 12) 1024 1024) (nativeRecord 7)

private abbrev WinState := Win.Backend.State Nat Nat Nat Nat lim

private def winStart (fonts : LayoutFonts lim) (dpi : UInt32 := 96) (side : Int32 := 32) :
    Result (WinState × MO) :=
  Win.Backend.start program {fonts,controlMotion := false}
    (Tests.Win.Event.record 1 (x := side) (y := side) (dpi := dpi))

private def win : Adapter WinState :=
  native Win.Backend.interface winStart
    (fun down => Tests.Win.Event.record (if down then 11 else 12) (x := 16) (y := 16))
    (Tests.Win.Event.record 7) 136

/-- A monitor of 144 dpi: the press is given up, the pointer keeps its logical place, and the picture
is the one of a program that started there. -/
private def winScale (fonts : LayoutFonts lim) : Option Unit := do
  let api : LeanGtk.Backend.Interface WinState Nat Nat Nat := Win.Backend.interface
  let click := fun (tag : UInt32) (at_ : Int32) => HostInput.display (Tests.Win.Event.record tag (x := at_) (y := at_))
  let (s,_) ← (winStart fonts).toOption
  let (held,_) ← (api.step s (click 11 16)).toOption
  guard held.runtime.host.route.grab.isSome
  let (moved,out) ← (api.step held (.display
    (Tests.Win.Event.record 1 (x := 48) (y := 48) (dpi := 144)))).toOption
  let (released,_) ← (api.step moved (click 12 24)).toOption
  -- There, a press that ends outside and the way back: the same focus and hover, no message.
  let mut there := (← (winStart fonts 144 48).toOption).1
  for (tag,at_) in [(11,24),(10,-20),(12,-20),(8,24)] do
    there := (← drainFrames api (← (api.step there (click tag at_)).toOption) 48 136).1
  guard (out.uploaded == 1 && moved.runtime.cfg.context.scale.factor == 3/2 &&
    moved.runtime.host.route.grab.isNone && moved.runtime.host.route.pointer == some ⟨16,16⟩ &&
    released.runtime.model == 0 && there.runtime.model == 0)
  let picture := fun (s : WinState) => s.runtime.front.map (·.surface.bytes)
  guard (picture moved != none && picture moved == picture there)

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

namespace Wl
open LeanGtk.Wayland.Wire

private abbrev O := LeanGtk.Backend.Output Nat Nat

-- The client next to the compositor's view: the current mapping's bytes and
-- the server bytes of the last committed frame.
private structure W extends Wayland.Backend.State Nat Nat Nat Nat lim where
  mapping : ByteArray := {}
  committed : ByteArray := {}
  copied : Nat := 0

private def step (s : W) (input : HostInput Nat Nat) : Result (W × O) := do
  let api : LeanGtk.Backend.Interface (Wayland.Backend.State Nat Nat Nat Nat lim) Nat Nat Nat :=
    LeanGtk.Wayland.Backend.interface
  let (t,o) ← api.step s.toState input
  return ({s with toState := t},o)

private def packet (s : Schema) (args : List Arg) :=
  (Arguments.encode lim .little s args).toOption

private def word (id n : UInt32) : Option ByteArray := packet ⟨id,0,[.uint]⟩ [.uint n]

-- Simulate the compositor reading the actual ARGB mapping, which keeps its
-- bytes between frames. Writes go to one idle slot. Compare the whole slot
-- that the wire sequence attaches, and require damage for all changed pixels.
private def observe (s : W) (o : O) : Option (W × Array ByteArray) := do
  let mut mapping := s.mapping
  let mut written := #[]
  for op in s.session.operations do
    match op with
    | .allocate pool size offset =>
      let .done f _ ← (Frame.scan lim .little o.display offset).toOption | none
      let [.newId id,.fd 0,.int len] ← (Arguments.unpack lim .little
        ⟨6,0,[.newId,.fd,.int]⟩ f).toOption | none
      guard (id == pool.id && len.toInt == size)
      mapping := ⟨Array.replicate size 0⟩
    | .write pool offset pixels =>
      guard ((← s.session.pool).handle == pool && !pixels.isEmpty &&
        offset + pixels.size ≤ mapping.size)
      mapping := pixels.copySlice 0 mapping offset pixels.size
      written := written.push (offset,offset+pixels.size)
    | .dispose _ => pure ()
    | .receive _ => none
  if o.uploaded == 0 then
    guard written.isEmpty
    return ({s with mapping},#[])
  let p ← s.session.pool
  let callback ← (← s.session.presentation).pending
  let n := p.width*p.height*4
  guard (o.uploaded == 1 && mapping.size == p.size && o.display.size ≥ 64)
  let tail := o.display.extract (o.display.size-64) o.display.size
  let attach := fun (b : Wayland.Shm.Buffer) =>
    packet ⟨8,1,[.object true,.int,.int]⟩ [.object b.handle.id,.int 0,.int 0]
  let second := some (tail.extract 0 20) == attach p.second
  let slot := if second then p.second else p.first
  guard (slot.busy && some (tail.extract 0 20) == attach slot)
  let [.int x,.int y,.int w,.int h] ← (Arguments.decode lim .little
    ⟨8,9,[.int,.int,.int,.int]⟩ (tail.extract 20 44)).toOption | none
  guard (some (tail.extract 44 56) == packet ⟨8,3,[.newId]⟩ [.newId callback.id] &&
    some (tail.extract 56 64) == packet ⟨8,6,[]⟩ [])
  guard (x ≥ 0 && y ≥ 0 && w > 0 && h > 0 && x.toInt+w.toInt ≤ p.width && y.toInt+h.toInt ≤ p.height)
  let base := if second then n else 0
  guard (written.all fun (a,b) => base ≤ a && b ≤ base+n)
  let frame := mapping.extract base (base+n)
  if s.committed.size == n then
    for i in [:p.width*p.height] do
      let px : Int := i % p.width
      let py : Int := i / p.width
      if px < x.toInt || px ≥ x.toInt+w.toInt || py < y.toInt || py ≥ y.toInt+h.toInt then
        guard (frame.extract (4*i) (4*i+4) == s.committed.extract (4*i) (4*i+4))
  else guard (x == 0 && y == 0 && w.toInt == p.width && h.toInt == p.height)
  return ({s with
    mapping,committed := frame,copied := written.foldl (fun n (a,b) => n+(b-a)) 0},#[PixelFormat.bgra.fromServerRow frame])

private def drain (first : W × O) : Option (W × Sample) := do
  let mut result := first
  let mut sample : Sample := {}
  for _ in [:lim.eventQueue] do
    let (s,o) := result
    guard (o.exit.isNone && o.display.size ≤ lim.displayReply && o.readLimit ≤ lim.displayReply)
    for out in o.outputs do
      guard (out.errors.isEmpty && out.display.isEmpty && out.present.isEmpty &&
        out.retry.isEmpty && out.retryCommands.isEmpty && out.wakeAt.isNone && out.exit.isNone)
      sample := {sample with messages := sample.messages ++ out.processed}
    let (s,frames) ← observe s o
    sample := {sample with frames := sample.frames ++ frames}
    if !o.more then return (s,sample)
    guard (o.readLimit == 0 && o.wakeAt.isNone)
    result ← (step s .pump).toOption
  none

private def send (s : W) (input : HostInput Nat Nat) := do
  drain (← (step s input).toOption)

private def launch (fonts : LayoutFonts lim) (scaled := false) (program := program) :
    Option (W × Sample) := do
  let (s,o) ← (Wayland.Backend.start program {
    fonts,title := "Test",width := 32,height := 32,controlMotion := false}).toOption
  let s : W := {toState := s}
  guard (o.display.size == 24 && o.readLimit == lim.displayReply)
  let mut bytes := ByteArray.empty
  for (n,name) in [(41,"wl_compositor"),(42,"xdg_wm_base"),(43,"wl_shm"),(44,"wl_seat"),
      (45,"wp_viewporter"),(46,"wp_fractional_scale_manager_v1")] do
    if !scaled && n ≥ 45 then continue
    bytes := bytes ++ (← packet ⟨2,0,[.uint,.string false,.uint]⟩ [.uint n,.string (some name),.uint 6])
  bytes := bytes ++ (← word 3 100)
  let (s,_) ← send s (.display (bytes.extract 0 5))
  let (s,b) ← send s (.display (bytes.extract 5 bytes.size))
  guard (b.frames.isEmpty && s.runtime.isNone)
  let hello := (← word 6 0) ++ (← word 7 3) ++ (← word 9 27)
  send s (.display hello)

private def button (id : UInt32) (down : Bool) (ms : UInt8) : Option ByteArray := do
  let enter ← packet ⟨id,0,[.uint,.object false,.fixed,.fixed]⟩
    [.uint 1,.object 8,.fixed 4096,.fixed 4096]
  let press ← packet ⟨id,3,[.uint,.uint,.uint,.uint]⟩
    [.uint 2,.uint ms.toUInt32,.uint 0x110,.uint (if down then 1 else 0)]
  return (if down then enter else ByteArray.empty) ++ press ++ (← packet ⟨id,5,[]⟩ [])

private def ack (s : W) : Option ByteArray := do
  let p ← s.session.pool
  let h ← (← s.session.presentation).pending
  let slot := if p.first.busy then p.first else p.second
  return (← packet ⟨slot.handle.id,0,[]⟩ []) ++ (← word h.id 888) ++
    (← packet ⟨1,1,[.uint]⟩ [.uint h.id])

private def adapter : Adapter W where
  start fonts := launch fonts
  send s action := do
    let mut ready := s
    if (← s.session.presentation).pending.isSome then
      let (t,sample) ← send s (.display (← ack s))
      guard (sample == {})
      ready := t
    let input ← match action with
      | .button down ms => do pure (HostInput.display (← button 11 down ms))
      | .clock now => pure (.clock now)
      | .expose => pure (.native (.window .expose))
    send ready input

private def pacing (fonts : LayoutFonts lim) : Option Unit := do
  let (s,a) ← launch fonts true
  let (t,b) ← send s (.display (← button 15 true 10))
  let (u,c) ← send t (.display (← word 14 180))
  guard (a.frames.size == 1 && b == {} && c == {} &&
    (← u.runtime).cfg.context.scale.factor == 3/2)
  let (v,d) ← send u (.display (← ack u))
  -- The pressed image at the old scale was replaced before the compositor asked for it.
  guard (d.frames.size == 1 && d.frames[0]?.map (·.size) == some (48*48*4) &&
    (← v.session.presentation).preferred == 180 && (← v.session.pool).width == 48 &&
    (← v.runtime).host.route.grab.isNone)
  let (w,e) ← send v (.display (← ack v))
  guard (e == {} && w.session.waiting.isNone)
  let (x,o) ← (step w (.display (← packet ⟨10,1,[]⟩ []))).toOption
  guard (o.exit == some 0 && !o.more && o.readLimit == 0 && !(step x .pump).isOk)

-- A callback permits a new frame, never a write into the previous slot.
-- Resizing while both slots are owned keeps the old mapping until its
-- second release, independent of which order the compositor chooses.
private def releases (fonts : LayoutFonts lim) : Option Unit := do
  let (s,_) ← launch fonts true
  let done := fun (s : W) => do word (← (← s.session.presentation).pending).id 1
  let (s,_) ← send s (.display (← done s))
  let (s,a) ← send s (.native (.window .expose))
  let old ← s.session.pool
  guard (a.frames.size == 1 && old.first.busy && old.second.busy)
  let (s,_) ← send s (.display (← done s))
  let (s,b) ← send s (.display (← word 14 180))
  guard (b.frames.size == 1 && (← s.session.draining).handle == old.handle)
  let release := fun id => packet ⟨id,0,[]⟩ []
  let (s,_) ← send s (.display (← release old.second.handle.id))
  guard (s.session.operations.isEmpty && s.session.draining.isSome)
  let (s,_) ← send s (.display (← release old.first.handle.id))
  let #[.dispose h] := s.session.operations | none
  guard (h == old.handle && s.session.draining.isNone &&
    (s.session.client.registry.resolve h).isNone)

-- An exposed frame has no changes but damages everything. The timer changes
-- one line of text, so fewer rows than the whole window reach the mapping.
private def partialCopies (fonts : LayoutFonts lim) : Option Unit := do
  let (s,_) ← launch fonts (program := {program with scene := fun n => Window "Test" (Text (toString n))})
  let (s,_) ← send s (.display (← ack s))
  let (s,a) ← send s (.native (.window .expose))
  let (s,_) ← send s (.display (← ack s))
  let (t,b) ← send s (.clock 50000000)
  guard (a.frames.size == 1 && s.copied == 4096 && b.frames.size == 1 && 0 < t.copied && t.copied < 4096)

-- A window that nobody sees: no frame callback for `count` ticks of a program that
-- draws at each of them. Nothing may go out, one image waits, and the next wake-up is
-- always one whole tick away. The caller asks for the image afterwards.
private def hidden (fonts : LayoutFonts lim) (count : Nat) : Option W := do
  let tick := 16000000
  let (s,first) ← launch fonts true {program with
    init := (0,[])
    scene := fun n => Window "Test" (Text (toString n))
    subscriptions := fun _ => [.every tick 1]}
  guard (first.frames.size == 1)
  let mut s := s
  for i in [1:count+1] do
    let (next,o) ← (step s (.clock (tick*i))).toOption
    guard (o.display.isEmpty && o.uploaded == 0 && !o.more && o.exit.isNone &&
      o.wakeAt == some (tick*(i+1)) && next.session.operations.isEmpty)
    let q ← next.session.waiting
    guard (q.image.bytes.size == 4096 && (← next.runtime).model == i)
    s := next
  return s

-- The next frame shows the newest image. `observe` compares every pixel outside of its
-- damage with the image that was sent last, so the damage of the replaced ones must be there.
private def backlog (fonts : LayoutFonts lim) : Option Unit := do
  for count in [1,2,11,5000] do
    let s ← hidden fonts count
    let front ← (← s.runtime).front
    let area := (← s.session.waiting).area
    let (t,o) ← send s (.display (← ack s))
    guard (o.frames == #[front.surface.bytes] && t.session.waiting.isNone)
    guard (area != front.surface.bounds)
    let (_,o) ← send t (.display (← ack t))
    guard o.frames.isEmpty

private def dot (s : Surface) (x y : Nat) : Option Surface :=
  Surface.ofBytes? s.w s.h (Id.run do
    let mut b := s.bytes
    for c in [:4] do b := Buf.wr b (4*(y*s.w+x)+c) (if c == 3 then 255 else 40)
    return b)

-- Three images, each with one more dot and only that dot as damage. The first two are
-- never sent. The last one must damage and write all three dots, and not much more.
private def merged (fonts : LayoutFonts lim) : Option Unit := do
  let (s,_) ← launch fonts true
  let (s,_) ← send s (.display (← ack s))
  let (s,_) ← send s (.native (.window .expose))
  let mut session := s.session
  let mut image := (← (← s.runtime).front).surface
  for (x,y) in [(3,4),(20,9),(11,17)] do
    image ← dot image x y
    session ← (session.enqueue session.geometry image (some ⟨x,y,x+1,y+1⟩)).toOption
    session ← session.flush.toOption
    guard (session.waiting.map (·.image.bytes) == some image.bytes)
  guard (session.waiting.map (·.area) == some ⟨3,4,21,18⟩)
  let (t,o) ← send {s with session} (.display (← ack s))
  guard (o.frames == #[image.bytes] && t.session.waiting.isNone && t.copied < 4096)

-- Sizes, scales and the end of the window while an image waits.
private def replaced (fonts : LayoutFonts lim) : Option Unit := do
  let s ← hidden fonts 3
  let size := fun (n : UInt32) (serial : UInt32) => do
    return (← packet ⟨10,0,[.int,.int,.array]⟩ [.int n.toInt32,.int n.toInt32,.array {}]) ++ (← word 9 serial)
  let mut t := s
  for (n,serial) in [((40 : UInt32),(28 : UInt32)),(24,29),(32,30),(20,31)] do
    let (u,o) ← send t (.display (← size n serial))
    let q ← u.session.waiting
    guard (o.frames.isEmpty && u.session.operations.isEmpty && q.damage.isNone &&
      q.geometry.width == n.toNat && q.image.w == n.toNat)
    t := u
  let (v,o) ← send t (.display (← word 14 180))
  guard (o.frames.isEmpty && (← v.session.waiting).image.w == 30)
  let (u,o) ← send v (.display (← ack v))
  guard (o.frames == #[(← (← v.runtime).front).surface.bytes] && (← u.session.pool).width == 30)
  let (x,o) ← (step v (.display (← packet ⟨10,1,[]⟩ []))).toOption
  guard (o.exit == some 0 && !o.more && o.uploaded == 0 && x.session.waiting.isNone)

private def cancellation (fonts : LayoutFonts lim) : Option Unit := do
  let (s,_) ← launch fonts
  guard (!(step s (.native (.pointer ⟨.down 1,⟨16,16⟩,{},none⟩))).isOk)
  let (s,_) ← send s (.display (← button 11 true 10))
  let held ← s.runtime
  guard held.host.route.grab.isSome
  let (s,o) ← (step s (.display (← word 7 2))).toOption
  let #[out] := o.outputs | none
  let [⟨.pointer p,true⟩,⟨.pointer q,true⟩] := out.events | none
  let rt ← s.runtime
  guard (p.action == .up 1 && q.action == .leave && out.processed.isEmpty &&
    rt.model == 0 && rt.host.route.grab.isNone &&
    rt.host.route.activation.issued == held.host.route.activation.issued)

private def keyboard (fonts : LayoutFonts lim) : Option Unit := do
  let (s,_) ← launch fonts
  let map := "xkb_keymap { xkb_keycodes { <AC01>=38; }; xkb_symbols { key <AC01> {[a,A]}; }; };".toUTF8.push 0
  let header ← packet ⟨12,0,[.uint,.fd,.uint]⟩ [.uint 1,.fd 0,.uint map.size.toUInt32]
  let enter ← packet ⟨12,1,[.uint,.object false,.array]⟩ [.uint 2,.object 8,.array {}]
  let key ← packet ⟨12,3,[.uint,.uint,.uint,.uint]⟩ [.uint 3,.uint 4,.uint 30,.uint 1]
  let (s,o) ← (step s (.display (header ++ enter ++ key))).toOption
  guard (!o.more && o.readLimit == 0 && s.keymapBytes == some map.size &&
    !(Wayland.Backend.keymap s.toState {}).isOk && !(step s .pump).isOk)
  let (_,lost) ← (step s (.native (.window .disconnected))).toOption
  guard (lost.exit == some 0 && lost.display.isEmpty)
  let (t,o) ← (Wayland.Backend.keymap s.toState map).toOption
  let s : W := {s with toState := t}
  guard (o.more && !(step s (.clock 5)).isOk)
  let (s,o) ← (step s .pump).toOption
  guard o.more
  let (s,o) ← (step s .pump).toOption
  let [⟨.key k,false⟩] := (← o.outputs[0]?).events | none
  guard (o.more && k.logical == .character 'a')
  let (_,o) ← (step s .pump).toOption
  guard (!o.more && (← o.outputs[0]?).events == [⟨.text (.commit "a"),false⟩])

end Wl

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
    let g ← expect "B-9 Wayland shared-memory frames match headless RGBA and messages"
      (replay Wl.adapter fonts == some expected)
    let h ← expect "Wayland deferred scale, callback pacing and close" (Wl.pacing fonts).isSome
    let i ← expect "Wayland device loss cancels without activation" (Wl.cancellation fonts).isSome
    let j ← expect "Wayland keymap fd and buffered input continuations" (Wl.keyboard fonts).isSome
    let k ← expect "Wayland resize retains both busy slots until release" (Wl.releases fonts).isSome
    let l ← expect "Wayland copies only damaged rows" (Wl.partialCopies fonts).isSome
    let m ← expect "Wayland hidden window: 5000 images without a callback, one waits"
      (Wl.backlog fonts).isSome
    let n ← expect "Wayland resize, scale and close while an image waits" (Wl.replaced fonts).isSome
    let o ← expect "Wayland replaced images leave their damage" (Wl.merged fonts).isSome
    let p ← expect "B-9 Win32 frames match headless RGBA and messages"
      (replay win fonts == some expected)
    let q ← expect "Win32 at 144 dpi cancels grabs and draws as if started there" (winScale fonts).isSome
    return a+b+c+d+e+f+g+h+i+j+k+l+m+n+o+p+q

end Tests.Backend.Conformance
