import LeanGtk.Backend.X11.Backend
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Byte-to-runtime X11 transcripts (Plan.md §3.3, §4.10) -/

namespace Tests.X11.Backend
open LeanGtk LeanGtk.X11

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

private def lim := {Limits.default with eventQueue := 8, msgsPerFrame := 1, displayReply := 2048}
private abbrev S := X11.Backend.State Nat Nat Nat Nat lim
private abbrev Fonts := LayoutFonts lim

private def config (fonts : Fonts) : X11.Backend.Config Nat lim :=
  {startup := {title := "Test",size := ⟨32,32⟩},fonts,quantum := 3,host.interval := 20}

private def program : Program Nat Nat Nat Nat where
  init := (0,[])
  scene _ := Window "Test" (Button "X" 1)
  update m n := (n+m,[.app m])
  subscriptions _ := (List.range 10).map fun i => .rawKeys (fun _ => i+1)

private def frame (bytes : Array UInt8) : ByteArray := ⟨bytes ++ Array.replicate (32-bytes.size) 0⟩

-- Seven InternAtoms, absent BIG extension, absent resource property,
-- two void creates, then keys and modifiers.
private def handshake : ByteArray := Id.run do
  let mut bytes := packet
  for n in [1:8] do
    bytes := bytes ++ frame #[1,0,n.toUInt8,0,0,0,0,0,100+n.toUInt8]
  return bytes ++ frame #[1,0,8] ++ frame #[1,0,9] ++ frame #[1,2,12,0,4] ++
    (Wire.Values.ofList 0 [97,65,98,66]).words ++ frame #[1,0,13]

private structure Round where
  state : S
  wire : ByteArray := {}
  outputs : Array (HostOutput Nat Nat) := #[]
  wake : Option Instant := none
  exit : Option UInt32 := none

private def send (s : S) (input : HostInput Nat Nat) : Option Round := do
  let mut round : Round := {state := s}
  let mut event := input
  for _ in [:100] do
    let (next,o) ← (X11.Backend.step round.state event).toOption
    guard (o.display.size ≤ lim.displayReply && o.outputs.size ≤ 3)
    guard (o.outputs.all fun x => x.retry.isEmpty && x.retryCommands.isEmpty &&
      x.present.isEmpty && x.display.isEmpty && x.errors.isEmpty)
    round := ⟨next,round.wire ++ o.display,round.outputs ++ o.outputs,o.wakeAt,o.exit⟩
    if !o.more then return round
    guard (o.readLimit == 0)
    event := .pump
  none

private def openWindow (fonts : Fonts) (p := program) : Option Round := do
  let (initial,hello) ← (X11.Backend.start p (config fonts) (now := 1000)).toOption
  guard (hello.display[0]? == some 108 && hello.readLimit == 2048)
  let prefixRead ← send initial (.display (handshake.extract 0 5))
  guard (prefixRead.state.buffered == 5 && prefixRead.wire.isEmpty)
  let first ← send prefixRead.state (.display (handshake.extract 5 handshake.size))
  let rt ← first.state.runtime
  let front ← rt.front
  let wire ← first.state.session
  guard (front.surface.w == 32 && front.surface.h == 32 && rt.cfg.target.format == .bgrx &&
    first.outputs.size == 1 && first.outputs.all (·.published) && first.wire[0]? == some 16)
  -- The first PutImage fills the seventh slot. Request 21 must be a
  -- synchronization barrier with two retained chunks behind it.
  guard (wire.client.seq.locked && wire.pending == 2 && first.wire[first.wire.size - 4]? == some 43)
  let rest ← send first.state (.display (frame #[1,0,21]))
  guard (rest.wire[0]? == some 72 && rest.wire.size == 2*24 + 4*32*17)
  return rest

private def inputAndEffects (fonts : Fonts) : Bool := Id.run do
  let some ready := openWindow fonts | return false
  let some idle := send ready.state .pump | return false
  if !idle.outputs.isEmpty || !idle.wire.isEmpty || idle.wake.isSome then return false
  let key := frame #[2,8,23,0,0,0,0,0,42,0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
  let some a := send idle.state (.display (key.extract 0 11)) | return false
  if a.state.buffered != 11 || !a.outputs.isEmpty then return false
  let some b := send a.state (.display (key.extract 11 32)) | return false
  let some rt := b.state.runtime | return false
  let some c := send b.state (.acknowledge 0) | return false
  let some d := send c.state (.acknowledge 1) | return false
  let effects := (b.outputs ++ c.outputs ++ d.outputs).flatMap (·.effects)
  let events := b.outputs.flatMap (·.events.toArray)
  if events.size != 2 then return false
  let some e := events[0]? | return false
  let some f := events[1]? | return false
  let .key _ := e.raw | return false
  if e.synthetic || f.synthetic || f.raw != .text (.commit "a") then return false
  return rt.model == 55 && effects == ((List.range 10).map fun i => (i,i+1)).toArray &&
    !(X11.Backend.step b.state (.native (.window .expose))).isOk &&
    !(X11.Backend.step b.state (.display ⟨Array.replicate 2049 0⟩)).isOk

private def clock (fonts : Fonts) : Bool := Id.run do
  let p := {program with init := (0,[.after 7 3]),subscriptions := fun _ => [.frames (fun _ => 4)]}
  let some ready := openWindow fonts p | return false
  let some early := send ready.state (.clock 1006) | return false
  let some timer := send early.state (.clock 1007) | return false
  let some tick := send timer.state (.clock 1020) | return false
  let some bye := send tick.state (.native (.window .disconnected)) | return false
  return ready.wake == some 1007 && early.wake == some 1007 &&
    timer.wake == some 1020 && timer.state.runtime.map (·.model) == some 3 &&
    tick.state.runtime.map (·.model) == some 7 && tick.wake == some 1040 &&
    bye.exit == some 0 && bye.wire.isEmpty && bye.state.runtime.any (·.closed)

private def shutdown (fonts : Fonts) : Bool := Id.run do
  let some ready := openWindow fonts | return false
  let close := frame #[161,32,23,0,0,0,32,0,101,0,0,0,102]
  let some closing := send ready.state (.display close) | return false
  let some done := send closing.state (.display (frame #[1,0,26])) | return false
  return closing.exit.isNone && closing.wire[0]? == some 60 &&
    closing.wire[8]? == some 4 && closing.wire[16]? == some 43 &&
    done.exit == some 0 && done.state.session.any (·.client.closed)

/-- Drive the real protocol, application updates and presentation without a socket. -/
def suite : Suite where
  name := "x11.backend"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "backend font" false
    let fonts := LayoutFonts.single face
    let a ← expect "fragments, barrier, native dispatch and effect backpressure" (inputAndEffects fonts)
    let b ← expect "runtime clock, frame pacing and EOF" (clock fonts)
    let c ← expect "WM close waits for final reply" (shutdown fonts)
    return a+b+c

end Tests.X11.Backend
