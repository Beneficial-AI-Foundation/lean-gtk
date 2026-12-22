import LeanGtk.App.SoundBoard
import LeanGtk.Backend.Headless
import LeanGtk.Test.Audio
import Tests.Apps.Counter

/-! # The sound board without a device (Plan.md §5.10, §4.15 M-5, M-10)

`Desk` plays a script of messages against the silent recording device of `LeanGtk.Test.Audio`:
time passes in display frames, a frame callback comes only while the program subscribes to
frames, every request goes to the device at once and its answer is the next message. The
second half drives the real window with the mouse, the keyboard and assistive technology. -/

namespace Tests.Apps.SoundBoard
open LeanGtk LeanGtk.SoundBoard

/-! ## Sound -/

/-- The board, the recording device and what passed between them. -/
private structure Desk where
  model : Model
  device : Test.Audio.Outcome limits := {rig := .start limits none (some 16777216)}
  asks : Array Audio.Request := #[]
  frames : Nat := 0
  worst : Nat := 0

/-- One message, then the answers it leads to. -/
private def Desk.tell (d : Desk) (msg : Msg) : Desk := Id.run do
  let mut d := d
  let mut todo := [msg]
  for _ in [:20] do
    let msg :: rest := todo | return d
    let (model,cmds) := update msg d.model
    todo := rest
    d := {d with model}
    for q in Audio.requests Fx.request? cmds do
      let before := d.device.heard.length
      let device := d.device.ask d.device.time q
      if device.heard.length != before then
        if let some (_,id,st) := device.heard.head? then todo := todo ++ [.sound id st]
      d := {d with
        device,asks := d.asks.push q,worst := max d.worst (device.status q.id).queued}
  return d

/-- A display of 60 Hz, faster than the board asks for. -/
private def refresh : Nat := 16666667

private def wantsFrames (m : Model) : Bool :=
  (subscriptions m).any fun | .frames _ => true | _ => false

/-- Let `n` display frames pass. The device's clock runs `num / den` times as fast as the
display's. -/
private def Desk.wait (d : Desk) (n : Nat) (num : Nat := 1) (den : Nat := 1) : Desk :=
  n.fold (fun _ _ d =>
    match Test.Audio.reach {} d.device (d.device.time + refresh * num / den) with
    | .error _ => d
    | .ok device =>
      let d := {d with device}
      if wantsFrames d.model then
        {d with frames := d.frames+1}.tell (.frame ⟨d.device.time,refresh⟩)
      else d) d

private def Desk.press (d : Desk) (p : Pad) : Desk := d.tell (.press p)

private def Desk.bytes (d : Desk) (id : Nat := 0) : ByteArray :=
  match d.device.pcm id with
  | .ok p => p.bytes
  | .error _ => .empty

private def Desk.written (d : Desk) : Nat := (d.model.stream.map (·.written)).getD 0

private def sample (b : ByteArray) (i : Nat) : Int := Audio.SampleFormat.s16le.decodeAt b i

/-- No frames wanted, no open stream, and a device that needs no clock. -/
private def Desk.asleep (d : Desk) : Bool :=
  !wantsFrames d.model && d.model.stream.isNone && d.model.playing.isEmpty &&
    !d.device.session.needsClock

/-- What the ear should get: the clips from the given frames on, added up and saturated, and
then the gain, rounded down. Written without the pool. -/
private def expected (m : Model) (total gain : Nat) (parts : List (Pad × Nat)) : ByteArray :=
  let clips := parts.filterMap fun (p,at_) => (m.sounds[p.ctorIdx]?).map fun s => (s.clip.pcm,at_)
  (List.range total).foldl (fun out i =>
    let sum := clips.foldl (fun sum (c,at_) =>
      if at_ ≤ i then sum + sample c.bytes (i-at_) else sum) (0 : Int)
    let x := (max (-32768) (min 32767 sum)) * gain / 65536
    let u := (x % 65536).toNat
    (out.push u.toUInt8).push (u / 256).toUInt8) (ByteArray.emptyWithCapacity (2*total))

/-- The status line once the window has caught up. -/
private def Desk.says (d : Desk) : String := status {d.model with shown := d.model.toShown}

private def startsWith (whole part : ByteArray) : Bool :=
  whole.size ≥ part.size && whole.extract 0 part.size == part

private def quietFrom (b : ByteArray) (i : Nat) : Bool :=
  (b.extract (2*i) b.size).foldl (fun ok x => ok && x == 0) true

/-- The sum of the samples, weighted by place, in a small range: pins the synthesis. -/
private def digest (s : Sound) : Nat :=
  (s.clip.pcm.bytes.foldl (fun h x => (h * 257 + x.toNat) % 1000003) 7)

/-- The clips have their lengths, are loud enough, never near the end of the range, end at
rest, and are the same on every platform. -/
private def sounds (m : Model) : Bool :=
  m.sounds.size == 8 && (Pad.all.zip m.sounds).all fun (p,s) =>
    let top := s.outline.foldl max 0
    let last := sample s.clip.pcm.bytes (p.frames-1)
    s.clip.frames == p.frames && sample s.clip.pcm.bytes 0 == 0 && last.natAbs ≤ 200 &&
      4000 ≤ top && top ≤ 16000

private def digests : List Nat :=
  [331396,188254,734861,391470,607965,306469,281259,279319]

/-- Three sounds at three times, byte for byte. -/
private def session (m : Model) : Bool := Id.run do
  let d := (({model := {m with volume := 100}} : Desk).press .bell).wait 20
  let a := d.written
  let heardAt := Audio.framesOfDuration spec.rate d.device.time
  let d := (d.press .kick).wait 7
  let b := d.written
  let d := (d.press .chord).wait 150
  let total := b + Pad.chord.frames
  let st := d.device.status 0
  -- A joining sound starts behind what is written: `paintAhead` frames at most.
  return heardAt < a && a ≤ heardAt + paintAhead && a < b &&
    startsWith d.bytes (expected m total 65536 [(.bell,0),(.kick,a),(.chord,b)]) &&
    quietFrom d.bytes total && d.asleep && d.worst ≤ paintAhead &&
    st.state == .closed && st.delivered == st.accepted && total ≤ st.accepted &&
    st.dropped == 0 && st.underruns == 0 && d.device.log.isEmpty

/-- After the last sound the board asks for nothing: no frame, no request. -/
private def idle (m : Model) : Bool := Id.run do
  let still := ({model := m} : Desk).wait 60
  if !still.asleep || still.frames != 0 || !still.asks.isEmpty then return false
  let d := (still.press .bell).wait 130
  if !d.asleep then return false
  let later := d.wait 600
  let [.start 0 _ _,.gain 0 52428,.write 0 _,.query 0] := d.asks.toList.take 4 | return false
  let writes := d.asks.toList.filter fun | .write 0 _ => true | _ => false
  let asks := d.asks.toList.filter fun | .query _ => false | _ => true
  return later.frames == d.frames && later.asks.size == d.asks.size && d.frames ≤ 120 &&
    asks.getLast? == some (.stop 0 true) && writes.length ≤ d.frames + 1

/-- A short sound is written in one piece. Its pad is lit until it was heard. -/
private def lit (m : Model) : Bool :=
  let d := ({model := m} : Desk).press .kick
  let shown := fun (d : Desk) => d.model.shown.playing.map (·.pad)
  let half := d.wait (Pad.kick.frames / 1600)
  let queued := (half.device.status 0).queued
  d.model.voices.count == 0 && d.asks.back? == some (.stop 0 true) && shown half == [.kick] &&
    0 < queued && shown (d.wait 60) == [] && (d.wait 60).asleep

/-- A loop runs for a minute on a device that is 1 % slow or fast: the queue neither grows nor
runs dry. -/
private def steady (m : Model) : Bool := Id.run do
  for (num,den) in [(99,100),(101,100)] do
    let d := (({model := m} : Desk).press .drone).wait 3600 num den
    let st := d.device.status 0
    if !wantsFrames d.model || d.worst > paintAhead || st.underruns != 0 || st.dropped != 0 ||
        st.queued == 0 then return false
  return true

/-- A second press ends a loop at the end of its pass, and a third brings it back. -/
private def loops (m : Model) : Bool := Id.run do
  let d := (({model := {m with volume := 100}} : Desk).press .drone).wait 31
  let off := d.press .drone
  if !(off.model.playing.all (·.ending)) || !wantsFrames off.model then return false
  let passes := (off.written + Pad.drone.frames - 1) / Pad.drone.frames
  let done := off.wait 60
  let total := passes * Pad.drone.frames
  let all := expected m total 65536 ((List.range passes).map fun k => (Pad.drone,k*Pad.drone.frames))
  -- `expected` reads silence after the end of a clip, so the passes only have to be put in a row.
  if !done.asleep || !startsWith done.bytes all || !quietFrom done.bytes total then return false
  let back := (off.press .drone).wait 60
  return back.model.playing.length == 1 && back.model.playing.all (!·.ending) &&
    wantsFrames back.model && back.asks.all fun | .start id .. => id == 0 | _ => true

/-- Eight sounds at once. The ninth takes the place of the oldest that is no loop. -/
private def full (m : Model) : Bool := Id.run do
  let d := ({model := m} : Desk).press .drone |>.press .bell
  let d := (List.range 6).foldl (fun d _ => d.press .chord) d
  if d.model.voices.count != voiceLimit || d.model.note.isSome then return false
  let d := d.press .kick
  let pads := d.model.playing.map (·.pad)
  if pads != Pad.drone :: List.replicate 6 .chord ++ [.kick] || d.model.voices.count != 8 ||
      d.says !=
        "Playing: Drone, Chord, Kick. 8 sounds at once: the oldest Bell made way." then return false
  let calm := d.press .drone
  return calm.model.note.isNone && d.device.log.isEmpty

/-- The slider scales the stream, a new stream gets the same volume, and 0 is said in words. -/
private def volume (m : Model) : Bool := Id.run do
  let d := (({model := m} : Desk).press .bell).tell (.volume 50) |>.wait 120
  -- Nothing was taken by the device before the slider moved.
  if !startsWith d.bytes (expected m Pad.bell.frames 32768 [(.bell,0)]) then return false
  let d := d.press .bell
  if !d.asks.contains (.gain 1 32768) || d.model.volume != 50 then return false
  let zero := (d.tell (.volume 0)).tell (.volume (-3))
  return zero.says == "The volume is 0. On the board: Bell." &&
    quietFrom (zero.wait 20 |>.bytes 1) 0 && (zero.tell (.volume 400)).model.volume == 100

/-- Everything ends at once, what is queued is dropped, and the next sound has a new stream. -/
private def stops (m : Model) : Bool := Id.run do
  let d := (({model := m} : Desk).press .bell |>.press .tick).wait 30
  let d := d.tell .stopAll
  let st := d.device.status 0
  if !(d.wait 1).asleep || d.asks.back? != some (.stop 0 false) || st.state != .closed ||
      st.dropped == 0 || st.accepted != st.delivered + st.dropped then return false
  let again := (d.tell .stopAll).press .bell
  return again.asks.size == d.asks.size + 3 && again.model.stream.any (·.id == 1) &&
    (again.wait 130).asleep

/-- A press is heard at once and shown once the write is confirmed. A further change waits until
the queue was filled up for the paint, and until the last change is 200 ms old. -/
private def paints (m : Model) : Bool := Id.run do
  let step := fun (m : Model) (time : Nat) => (update (.frame ⟨time * 1000000,50000000⟩) m).1
  let (a,cmds) := update (.press .drone) m
  if cmds.length != 3 || !a.shown.playing.isEmpty then return false
  -- The effects of one update go out one by one, so no paint before the write is confirmed.
  let early := step a 1000
  if !early.shown.playing.isEmpty then return false
  let answer := fun (m : Model) (accepted queued : Nat) =>
    update (.sound 0 {state := .playing,accepted,queued}) m
  let a := step (answer a paintAhead paintAhead).1 1000
  let (b,_) := update (.press .tick) a
  let hungry := step b 1300
  let (full,fill) := answer b paintAhead ahead
  let written := (full.stream.map (·.written)).getD 0
  let hopeful := step full 1300
  let full := (answer full written paintAhead).1
  return a.shown.playing.length == 1 && hungry.shown == a.shown && fill.length == 1 &&
    written == 2 * paintAhead - ahead && hopeful.shown == a.shown && (step full 1150).shown == a.shown &&
    (step full 1200).shown == b.toShown

/-- Without a server the reason is shown and the board goes on. A refused stream and `--mute`
leave the time to the frames. -/
private def silence (m : Model) : Bool := Id.run do
  let d := ({model := m} : Desk).press .bell
  let failed := d.tell (.sound 0 {state := .failed "no sound server"})
  if failed.says != "Silent: no sound server." || !(failed.wait 120).asleep then return false
  -- The reason stays after the last sound, until a stream plays.
  let after := failed.tell .stopAll
  if after.says != "Silent: no sound server." ||
      (after.tell (.sound 3 {state := .playing})).model.fault.isSome then return false
  let refused := {model := (d.tell (.sound 0 {})).model : Desk}
  if refused.model.stream.isSome || (refused.wait 60).asleep || !(refused.wait 100).asleep ||
      !(refused.wait 100).asks.isEmpty then return false
  -- An answer about an older stream changes nothing.
  if (d.tell (.sound 7 {})).model.stream != d.model.stream then return false
  let mute := ({model := {m with muted := true}} : Desk).press .kick |>.press .drone
  if mute.says != "Muted by --mute. On the board: Kick, Drone." then return false
  let mute := mute.wait 30
  if mute.model.playing.map (·.pad) != [.drone] then return false
  let mute := (mute.tell (.volume 10)).press .drone |>.wait 20
  return mute.asleep && mute.asks.isEmpty && (mute.press .hat |>.tell .stopAll).asks.isEmpty

/-! ## The window -/

private abbrev Machine := Headless.Machine Model Msg Fx .default

private abbrev Board := Program Model Msg Fx (Audio.StreamId × Audio.Status)

private def width : Nat := 486
private def height : Nat := 324

/-- The window. The checks of the controls look at no pixel, so they paint only one. -/
private def openWindow (p : Board) (fonts : LayoutFonts .default) (dark : Bool := false)
    (w : Nat := 1) (h : Nat := 1) : Result Machine :=
  Headless.start p {
    context := {fonts,constraints := .tight size,env := ({dark} : Appearance).install {}}
    target := {w,h}}

private def native (p : Board) (m : Machine) (e : RawEvent) : Result Machine := do
  let m ← Headless.send p m (.native e)
  for st in m.steps do
    if let some e := st.output.errors.head? then throw e
  return m

private def tapKey (p : Board) (m : Machine) (code : UInt32) (logical : LogicalKey)
    (modifiers : Modifiers := {}) : Result Machine := do
  native p (← native p m (.key {physical := code,logical,modifiers,down := true}))
    (.key {physical := code,logical,modifiers,down := false})

private def entry (m : Machine) (name : String) : Result A11y.Entry := do
  let some tree := m.state.accessibility | throw (.notFound "accessible tree")
  let some e := tree.entries.find? (fun e => e.name == name && e.role != .staticText)
    | throw (.notFound name)
  return e

private def click (p : Board) (m : Machine) (name : String) : Result Machine := do
  let r := (← entry m name).visibleBounds
  let position : Point := ⟨⟨(r.x0.units+r.x1.units)/2⟩,⟨(r.y0.units+r.y1.units)/2⟩⟩
  let action := fun (a : PointerAction) => (.pointer {action := a,position} : RawEvent)
  let m ← if m.state.host.route.stream.inside then native p m (action .move)
    else native p m (action .enter)
  native p (← native p m (action (.down 1))) (action (.up 1))

/-- What assistive technology does: find the control and perform an action on it. -/
private def assist (p : Board) (m : Machine) (name : String) (a : A11y.Action) : Result Machine := do
  let some root := m.state.host.route.root | throw (.notFound "layout")
  let .message msg ← A11y.perform root (← entry m name).id a m.state.accessibilityPolicy
    | throw (.unsupported "reply")
  -- The windowed host passes an admitted action on in the same way.
  Headless.send p m (.retry [⟨msg,none,none⟩])

/-- Display frames until the window has caught up. -/
private def nextFrame (p : Board) (m : Machine) : Result Machine := do
  let mut m := m
  for _ in [:20] do
    if m.state.model.shown == m.state.model.toShown then return m
    if let some s := m.state.model.stream then
      -- The session answers that everything has arrived.
      m ← Headless.send p m (.retry [⟨.sound s.id
        {state := .playing,accepted := s.written,queued := paintAhead},none,none⟩])
    m ← Headless.send p m (.clock (m.state.host.clock.now + interval))
  throw (.invalidArgument "the window is behind")

private def pads (m : Machine) : List Pad := m.state.model.playing.map (·.pad)

/-- The sound requests that one input led to. -/
private def asked (m : Machine) : List Audio.Request :=
  m.steps.toList.flatMap fun st => st.output.effects.toList.filterMap (·.2.request?)

private def need (what : String) (ok : Bool) : Result Unit :=
  unless ok do throw (.invalidArgument what)

/-- Every control has a name, a role and its state, in the order of the keys, and each way to
press a pad works. -/
private def controls (p : Board) (fonts : LayoutFonts .default) : Result Unit := do
  let m ← openWindow p fonts
  let some tree := m.state.accessibility | throw (.notFound "accessible tree")
  let order := m.state.host.route.scope.order.filterMap fun id =>
    (tree.entries.find? (·.id == id)).map (·.name)
  need s!"focus order {order}" (order == Pad.all.toList.map (·.name) ++ ["Volume"])
  let drone ← entry m "Drone"
  need "switch role" (drone.role == .switch && drone.checked == some false)
  need "other roles" ((← entry m "Kick").role == .button && (← entry m "Stop all").disabled &&
    (← entry m "Volume").value == some "80")
  let m ← click p m "Bell"
  need "mouse" (pads m == [.bell])
  -- Keys: the pad's number, a held key, a number with Control, and one without a pad.
  let m ← tapKey p m 16 (.character '7')
  let one := fun down => (.key {physical := 10,logical := .character '1',down} : RawEvent)
  let held := fun down => (.key {physical := 10,logical := .character '1',down,«repeat» := down} : RawEvent)
  let m ← native p (← native p (← native p m (one true)) (held true)) (one false)
  let m ← tapKey p m 11 (.character '2') {control := true}
  let m ← tapKey p m 18 (.character '9')
  need s!"numbers {repr (pads m)}" (pads m == [.bell,.drone,.kick])
  let m ← tapKey p m 23 .tab
  need "Tab" (← entry m "Chord").focused
  let m ← tapKey p m 65 .space
  need s!"Space {repr (pads m)}" (pads m == [.bell,.drone,.kick,.chord])
  let m ← assist p m "Tick" .activate
  let m ← assist p m "Volume" .increment
  need s!"assistive volume {m.state.model.volume}"
    (m.state.model.volume == 85 && asked m == [.gain 0 55705])
  let m ← nextFrame p m
  need "switches on" ((← entry m "Tick").checked == some true &&
    (← entry m "Drone").checked == some true)
  let m ← nextFrame p (← assist p m "Drone" .activate)
  need "switch off" ((← entry m "Drone").checked == some false)
  let quiet ← assist p m "Stop all" .activate
  let escaped ← tapKey p m 9 .escape
  need "stop all" (pads quiet == [] && pads escaped == [] && asked quiet == [.stop 0 false])
  let quiet ← nextFrame p quiet
  need "at rest" ((← entry quiet "Stop all").disabled && !wantsFrames quiet.state.model)

/-- The window at rest, with a chord over a loop, and without a server. -/
private def pictures (p : Board) (fonts : LayoutFonts .default) (dark : Bool) :
    Result (List (String × ByteArray)) := do
  let m := p.init.1
  let shot := fun (d : Desk) => do
    let m := d.model
    let m ← openWindow {p with init := ({m with shown := m.toShown},[])} fonts dark width height
    m.png
  let theme := if dark then "dark" else "light"
  let busy := ({model := m} : Desk).press .bell |>.press .chord |>.press .drone
  let rest ← shot {model := m}
  let playing ← shot busy
  let shots := [(s!"sound-board-{theme}",rest),(s!"sound-board-{theme}-playing",playing)]
  if dark then return shots
  let silent ← shot (busy.tell (.sound 0 {state := .failed "no sound server"}))
  return shots ++ [("sound-board-silent",silent)]

/-- Sound, silence, controls and pictures of the board. -/
def suite : Suite where
  name := "apps.soundBoard"
  run := do
    let .ok fonts := fonts | return ← expect "sound board fonts" false
    let .ok p := program | return ← expect "sounds within the limits" false
    let m := p.init.1
    let got := m.sounds.toList.map digest
    unless got == digests do IO.eprintln s!"  digests {got}"
    let mut n ← expect "§5.10 synthesised clips, bit for bit" (sounds m && got == digests)
    n := n + (← expect "§5.10 a scripted session, byte for byte" (session m))
    n := n + (← expect "M-10 nothing playing, nothing asked" (idle m))
    n := n + (← expect "§5.10 a loop on a slow and on a fast device" (steady m))
    n := n + (← expect "§5.10 a pad is lit until its sound was heard" (lit m))
    n := n + (← expect "§5.10 loops end at the end of a pass" (loops m))
    n := n + (← expect "§5.10 a full pool makes room" (full m))
    n := n + (← expect "§5.10 volume" (volume m))
    n := n + (← expect "§5.10 stop all" (stops m))
    n := n + (← expect "§5.10 the window changes when the queue is full" (paints m))
    n := n + (← expect "C-0 without a server, refused, and --mute" (silence m))
    match controls p fonts with
    | .ok () => pure ()
    | .error e => n := n + (← expect s!"X-4 mouse, keys and assistive technology: {e}" false)
    for dark in [false,true] do
      match pictures p fonts dark with
      | .error e => n := n + (← expect s!"pictures: {e}" false)
      | .ok shots =>
        for (name,png) in shots do n := n + (← Kit.golden ("apps" / s!"{name}.png") png)
    return n

end Tests.Apps.SoundBoard

