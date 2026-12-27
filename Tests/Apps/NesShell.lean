import LeanGtk.App.NesShell
import LeanGtk.App.Runtime
import LeanGtk.Backend.Mac.Backend
import LeanGtk.Test.Audio
import Tests.Kit.Suite

/-! # Headless Lantern Bay emulator shell (Plan.md §1.4 R-NES-1–5/7, §5.8, §5.10)

The sound checks give the requests of the shell to the silent recording device of
`LeanGtk.Test.Audio`. They need no sound server. -/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace Tests.Apps.NesShell
open LeanGtk LeanGtk.NesShell

private def timing : Bool := Id.run do
  let mut clock : GameLoop.Clock := {}
  for i in [:1001] do
    let b := advance clock ⟨tickTime i,0⟩
    if b.steps != (if i == 0 then 0 else 1) || b.dropped != 0 then return false
    clock := b.clock
  let early := advance clock ⟨tickTime 1001 - 1,0⟩
  let late := advance early.clock ⟨tickTime 1012,0⟩
  let old := advance late.clock ⟨tickTime 900,0⟩
  return early.steps == 0 && late.steps == 4 && late.dropped == 8 &&
    old.clock == late.clock && old.steps == 0 && tickTime 150247 == 2500000000000

private def key (code : UInt32) (down : Bool) : KeyEvent :=
  {physical := code,logical := .character 'q',down}

private def controls : Bool := Id.run do
  let send := update {}
  let (m,_) := send (.frame ⟨0,0⟩) (initial {})
  let (m,_) := send (.key (key 65 true)) m
  let (m,_) := send (.key (key 65 true)) m
  if !m.core.signal || !(m.lastEdge.any (·.repeat)) then return false
  let (m,_) := send (.key (key 65 false)) m
  if m.keys.pressed 65 || !(m.lastEdge.any fun e => !e.down && !e.repeat) then return false
  let (m,_) := send (.key (key 38 true)) m
  let (m,[.app (.pcm samples)]) := send (.frame ⟨tickTime 10,0⟩) m | return false
  if m.core.x != 92 || m.core.tick != 4 || m.dropped != 6 ||
      samples.size != 2*soundFrames 4 ||
      Audio.SampleFormat.s16le.decodeAt samples 0 != 2500 ||
      Audio.SampleFormat.s16le.decodeAt samples 50 != sampleAt true 50 then return false
  let (m,_) := send (.window (.focus false)) m
  let (m,_) := send (.frame ⟨tickTime 11,0⟩) m
  return !m.keys.pressed 38 && m.core.x == 92 && m.core.tick == 5 && m.error.isNone

private def replay (fonts : LayoutFonts .default) : Bool := Id.run do
  let p := program {}
  let cfg : Runtime.Config Msg .default := {
    context := {fonts,constraints := .tight ⟨256,240⟩}
    host.interval := tickTime 1
    target := {w := 256,h := 240}}
  let (s,start) := Runtime.startOwned p cfg (initial {x := 86})
  let some first := s.front | return false
  if !start.published || !start.errors.isEmpty || s.title != "Lantern Bay" ||
      s.model.frame.size != 256*240 || palette.size != 64 ||
      s.model.frame.foldl (fun bad i => bad || i ≥ 64) false then return false
  let .ok image := (PixelBuffer.indexed s.model.frame palette 256 240).decode | return false
  if image.bytes != first.surface.bytes then return false
  let (s,_) := Runtime.step p s (.clock (tickTime 1))
  let (s,k) := Runtime.step p s (.native (.key (key 40 true)))
  if !k.errors.isEmpty || !s.model.keys.pressed 40 then return false
  let (s,out) := Runtime.step p s (.clock (2*tickTime 1))
  let some second := s.front | return false
  let #[(id,fx)] := out.effects | return false
  if !out.published || !out.errors.isEmpty || first.surface.bytes == second.surface.bytes ||
      s.model.core.x != 88 || consume fx != 2*soundFrames 1 then return false
  let (s,reply) := Runtime.step p s (.acknowledge id)
  if !reply.errors.isEmpty || !s.host.commands.effects.isEmpty then return false
  let (s,last) := Runtime.step p s (.native (.window .closeRequested))
  return s.closed && last.exit == some 0 && last.errors.isEmpty

private def files (fonts : LayoutFonts .default) : Bool := Id.run do
  let p := program {}
  let cfg : Runtime.Config Msg .default := {
    context := {fonts,constraints := .tight ⟨256,240⟩}
    target := {w := 256,h := 240}}
  let (s,_) := Runtime.startOwned p cfg (initial {})
  let input := fun (s : Runtime.State Model Msg .default) code logical down =>
    Runtime.step p s (.native (.key {physical := code,logical,down}))
  let (s,out) := input s 68 (.function 2) true
  let some dialog := s.model.dialog | return false
  if !out.errors.isEmpty || !out.records.any (fun r => match r.request with
      | .privileged act (.openDialog request) =>
        request == dialog.ticket.dialog && request.mode == .openFile &&
          s.host.route.activation.accepts .default act
      | _ => false) then return false
  let (s,_) := input s 68 (.function 2) false
  let (s,_) := input s 36 .enter true
  if s.model.opened.isSome || s.title != "Lantern Bay - Selected" then return false
  let (s,_) := input s 36 .enter false
  let (s,_) := input s 36 .enter true
  if s.model.opened.map (·.path) != some "/Samples/Signal.lantern" ||
      s.title != "Lantern Bay - Signal" || !s.model.core.signal then return false
  let .ok payload := FileDrop.decode .default "file:///tmp/a%20b\r\nfile:///tmp/c\r\n".toUTF8
    | return false
  let some onDrop := (p.scene s.model).content.one.handlers.onFileDrop | return false
  let some root := s.tree | return false
  let (m,_) := p.update (onDrop ⟨root.id,⟨1,1⟩,payload.files⟩) s.model
  return m.opened.isNone && m.drops.map (·.path) == #["/tmp/a b","/tmp/c"] &&
    m.core.x == 44 && title m == "Lantern Bay - Dropped 2"

-- Same flat geometry record the shared AppKit bridge supplies on launch.
private def mac (fonts : LayoutFonts .default) : Bool := Id.run do
  let w := (Bytes.Writer.empty 128).u32le 1 |>.zeros 12 |>.i32le 16384 |>.i32le 15360
  let bytes := (w.zeros 8 |>.u32le 64 |>.zeros 92).bytes
  let .ok (s,out) := Mac.Backend.start (program {}) {fonts} bytes | return false
  let some front := s.runtime.front | return false
  let .ok image := (PixelBuffer.indexed s.runtime.model.frame palette 256 240).decode | return false
  return out.uploaded == 1 && front.surface.bytes == image.bytes

-- The timing measurement is a separate compiled run of --toolkit-3x.
private def scaleThree : Bool := Id.run do
  let .ok img := (PixelBuffer.indexed (framebuffer {}) palette 256 240).decode | return false
  let d := PixelView.draw img .integerNearest .transparent ⟨0,0,768,720⟩
  for (x,y) in [(0,0),(177,159),(595,448),(628,511),(767,719)] do
    if ⟦d⟧ (x,y) .transparent != img.get (x/3) (y/3) then return false
  return true

/-! ## Sound -/

private abbrev Ask := Nat × Audio.Request

/-- Send one message at the time `t` and keep the sound requests it causes. -/
private def send (t : Nat) (msg : Msg) (s : Model × Array Ask) : Model × Array Ask :=
  let (m,cmds) := update {} msg s.1
  (m,s.2 ++ ((Audio.requests Fx.request? cmds).map (t,·)).toArray)

/-- The shell after its initial commands. -/
private def opened : Model × Array Ask :=
  let (m,cmds) := (program {}).init
  (m,((Audio.requests Fx.request? cmds).map (0,·)).toArray)

/-- Frame callbacks at the ticks `from`, `from + by`, … . The device's clock runs `slow`
times slower than the clock of the frames. -/
private def frames (start count by_ : Nat) (s : Model × Array Ask) (slow : Nat := 1) :
    Model × Array Ask :=
  count.fold (fun i _ s =>
    let t := tickTime (start + i*by_)
    send (t/slow) (.frame ⟨t,0⟩) s) s

private def heard (asks : Array Ask) (stop : Option Nat := none) :
    Option (Test.Audio.Outcome .default) :=
  (Test.Audio.run asks.toList {stop}).toOption

/-- What the shell should sound like from the first tick on, for `lamp` telling the lamp of
each tick. -/
private def expected (ticks : Nat) (lamp : Nat → Bool) : ByteArray :=
  (Audio.Pcm.ofSamples speaker.spec ((List.range ticks).flatMap fun k =>
    (List.range (soundFrames (k+1) - soundFrames k)).map fun i =>
      sampleAt (lamp k) (soundFrames k + i)) (Nat.mod_one _)).bytes

private def bytesOf (o : Test.Audio.Outcome .default) : ByteArray :=
  match o.pcm speaker.id with
  | .ok p => p.bytes
  | .error _ => .empty

/-- The leading bytes. The recording may end in silence that fills the last step. -/
private def startsWith (whole part : ByteArray) : Bool :=
  whole.size ≥ part.size && whole.extract 0 part.size == part

/-- One callback for each tick, or one for two: the display must not change the sound. -/
private def cadence : Bool := Id.run do
  let lamp := fun k => 30 ≤ k
  let play := fun by_ =>
    let s := frames 0 (30/by_+1) by_ opened
    let s := send (tickTime 30) (.key (key 65 true)) s
    (frames (30+by_) (30/by_) by_ s).2
  let some one := heard (play 1) | return false
  let some two := heard (play 2) | return false
  let want := expected 60 lamp
  let status := one.status speaker.id
  -- 150247 ticks are 2500 seconds exactly.
  return soundFrames 150247 == 2500*44100 && want.size == 2*soundFrames 60 &&
    startsWith (bytesOf one) want && startsWith (bytesOf two) want &&
    status.accepted == soundFrames 60 && status.delivered == status.accepted &&
    status.dropped == 0 && one.log.isEmpty && two.log.isEmpty

/-- A session through the real runtime with a device that answers, then the same inputs
without any device: the answers are part of the inputs. -/
private def recorded (fonts : LayoutFonts .default) : Bool := Id.run do
  let p := program {}
  let cfg : Runtime.Config Msg .default := {
    context := {fonts,constraints := .tight ⟨256,240⟩}
    host.interval := tickTime 1
    target := {w := 256,h := 240}}
  let script : List (Nat × HostInput Msg Audio.Status) :=
    (List.range 24).flatMap fun i =>
      let t := tickTime (i+1)
      let keys := if i == 5 then [key 65 true] else if i == 9 then [key 40 true]
        else if i == 14 then [{key 58 true with logical := .character 'm'}]
        else if i == 19 then [{key 58 false with logical := .character 'm'},key 58 true] else []
      keys.map (fun k => (t,.native (.key k))) ++ [(t,.clock t)]
  -- Live: every request goes to the device at once, and its answer is the next input.
  let mut (s,out) := Runtime.start p cfg
  let mut device : Test.Audio.Outcome .default := {rig := .start .default none (some 1000000)}
  let mut asks : Array Ask := #[]
  let mut inputs : Array (Nat × HostInput Msg Audio.Status) := #[]
  let mut todo := script
  let mut now := 0
  let mut replies : Array (HostInput Msg Audio.Status) := #[]
  for _ in [:200] do
    if !out.errors.isEmpty then return false
    for (id,fx) in out.effects do
      let some q := fx.request? | return false
      asks := asks.push (now,q)
      let before := device.heard.length
      device := device.ask now q
      let answer := if device.heard.length == before then none else device.heard.head?
      replies := replies.push (match answer with
        | some (_,_,status) => .effectDone id status
        | none => .acknowledge id)
    let input ← if let some reply := replies[0]? then
        replies := replies.extract 1 replies.size
        pure reply
      else match todo with
        | [] => break
        | (t,input) :: rest =>
          let .ok d := Test.Audio.reach {} device t | return false
          device := d
          now := t
          todo := rest
          pure input
    inputs := inputs.push (now,input)
    let next := Runtime.step p s input out.retryCommands
    s := next.1
    out := next.2
  if !todo.isEmpty || s.model.sound.isNone || s.model.muted then return false
  -- Replay: no device takes part, the requests are the same, and so is the sound.
  let mut (r,again) := Runtime.start p cfg
  let mut same : Array Ask := again.effects.filterMap fun (_,fx) => fx.request?.map (0,·)
  for (t,input) in inputs do
    let next := Runtime.step p r input again.retryCommands
    r := next.1
    again := next.2
    same := same ++ again.effects.filterMap fun (_,fx) => fx.request?.map (t,·)
  let some one := heard asks | return false
  let some two := heard same | return false
  return same == asks && r.model.sound == s.model.sound && r.model.core == s.model.core &&
    (bytesOf one).size ≥ 2*soundFrames s.model.core.tick && bytesOf one == bytesOf two

/-- Half a minute at the right speed loses nothing. With a device four times too slow the
queue stays at its cap of 250 ms and the loss is counted. -/
private def bounded : Bool := Id.run do
  let cap := 44100/4
  let watch := fun (asks : Array Ask) => asks.flatMap fun (t,q) =>
    #[(t,q),(t,.query speaker.id)]
  let (m,asks) := frames 0 452 4 opened
  let some good := heard (watch asks) | return false
  let calm := good.answers.all fun (_,_,s) => s.queued ≤ soundFrames 4 + 734 && s.dropped == 0
  let (_,asks) := frames 0 120 4 opened (slow := 4)
  let some late := heard (watch asks) | return false
  let last := late.status speaker.id
  return m.core.tick == 451*4 && calm && good.log.isEmpty &&
    late.answers.all (fun (_,_,s) => s.queued ≤ cap &&
      s.accepted == s.delivered + s.queued + s.dropped) &&
    last.dropped > 0 && last.accepted == soundFrames (119*4) && late.log.isEmpty

/-- Mute is silence without a gap in time, and a second press brings the tune back. -/
private def muting : Bool := Id.run do
  let m := {key 58 true with logical := .character 'm'}
  let s := frames 0 11 1 opened
  let s := send (tickTime 10) (.key m) s
  if !s.1.muted || title s.1 != "Lantern Bay - Muted" then return false
  -- A held key repeats, and must not toggle again.
  let s := send (tickTime 10) (.key m) s
  if !s.1.muted then return false
  let s := send (tickTime 10) (.key {m with down := false}) (frames 11 10 1 s)
  let s := send (tickTime 20) (.key m) s
  let s := frames 21 10 1 s
  let some o := heard s.2 | return false
  let got := bytesOf o
  let want := expected 30 fun _ => false
  -- The gain applies to what the device has not taken yet, so leave a tick at each border.
  let zero := got.extract (2*soundFrames 11) (2*soundFrames 19)
  return !s.1.muted && title s.1 == "Lantern Bay" &&
    startsWith got (want.extract 0 (2*soundFrames 9)) &&
    zero.size == 2*(soundFrames 19 - soundFrames 11) && zero.foldl (fun b x => b && x == 0) true &&
    got.extract (2*soundFrames 21) (2*soundFrames 30) ==
      want.extract (2*soundFrames 21) (2*soundFrames 30)

/-- The chooser pauses the stream, a new session drops the old sound, and quitting stops. -/
private def controlsSound : Bool := Id.run do
  let requests := fun (cmds : List (Cmd Msg Fx)) => Audio.requests Fx.request? cmds
  let key := fun code logical => ({physical := code,logical,down := true} : KeyEvent)
  let f2 : Event := ⟨.key (key 68 (.function 2)),false⟩
  let (_,some token) := Activation.State.initial.observe f2 | return false
  let (m,cmds) := update {} (.gesture f2 token) (frames 0 6 1 opened).1
  if !m.dialog.isSome || requests cmds != [.pause 0 true] then return false
  -- Nothing is written while it is open.
  let (m,cmds) := update {} (.frame ⟨tickTime 9,0⟩) m
  if !cmds.isEmpty then return false
  let (back,cmds) := update {} (.key (key 9 .escape)) m
  if back.dialog.isSome || requests cmds != [.pause 0 false] then return false
  let (m,cmds) := update {} (.key (key 36 .enter)) m
  if !m.dialog.isSome || !cmds.isEmpty then return false
  let (m,cmds) := update {} (.key (key 36 .enter)) {m with muted := true}
  if m.opened.isNone || !m.muted || requests cmds != [.flush 0,.pause 0 false] then return false
  let .ok payload := FileDrop.decode .default "file:///tmp/a\r\n".toUTF8 | return false
  let (m,cmds) := update {} (.dropped payload.files) back
  if m.core.tick != 0 || requests cmds != [.flush 0] then return false
  let ends := fun (r : Model × List (Cmd Msg Fx)) => match r.2 with
    | [.app (.audio (.stop 0 false)),.quit] => true
    | _ => false
  return ends (update {} (.key (key 9 .escape)) back) &&
    ends (update {} (.window .closeRequested) back)

/-- Check the rational cadence, key edges, bounded catch-up, retained pixels,
audio command delivery and clean shutdown. -/
def suite : Suite where
  name := "apps.nesShell"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "mock shell font" false
    let a ← expect "R-NES-2 60.0988 Hz boundaries, cap and stale clock" timing
    let b ← expect "R-NES-3 held physical keys, repeat, tap, focus loss and PCM" controls
    let c ← expect "R-NES-1/4/5/7 owned frame, title, effects, acknowledgement and quit"
      (replay (.single face))
    let d ← expect "R-NES-5 activated chooser, grant provenance and file drop" (files (.single face))
    let e ← expect "R-NES-6 shared AppKit bridge initial upload" (mac (.single face))
    let f ← expect "R-NES-8 3× workload pixel mapping" scaleThree
    let g ← expect "§5.10 the sound of a session does not depend on the display" cadence
    let h ← expect "§5.10 a recorded session replays without a device, byte for byte"
      (recorded (.single face))
    let i ← expect "§5.10 the sound queue stays bounded and accounts for every frame" bounded
    let j ← expect "§5.10 mute and back" muting
    let k ← expect "§5.10 chooser, new session and quit act on the stream" controlsSound
    return a+b+c+d+e+f+g+h+i+j+k

end Tests.Apps.NesShell
