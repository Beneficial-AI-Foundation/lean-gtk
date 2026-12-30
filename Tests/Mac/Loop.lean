import LeanGtk.App.PdfShell
import LeanGtk.Backend.Mac.Loop
import LeanGtk.Core.Bytes.Writer
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import LeanGtk.Widgets.SecureField
import Tests.Backend.AuthElsewhere
import Tests.Kit.HeldButton
import Tests.Kit.Suite
import Tests.Mac.Backlog
import Tests.Fuzz.Common

/-! # AppKit worker transcripts without a native display (Plan.md §3.4, §4.10 B-9)

The last part has late answers: other "threads" answer at a moment of the simulated clock and call the stand-in
for `lgtk_mac_wake`. `scripts/macos-fixtures/Late.lean` does the same with a real window. -/

namespace Tests.Mac.Loop
open LeanGtk LeanGtk.Mac.Loop

private def lim := {Limits.default with msgsPerFrame := 1,paragraphBytes := 1024}
private abbrev S := State Nat Nat Nat Nat Nat lim
-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def epoch : Nat := 40000000000
@[noinline] private def timeoutNs : Nat := 10000000000

private def record (tag : UInt32) (x y : Int32 := 0) (scale : UInt32 := 0)
    (label := "") (stamp : Option UInt32 := none) : ByteArray :=
  let w := (Bytes.Writer.empty 128).u32le tag |>.zeros 12 |>.i32le x |>.i32le y
  let w := w.zeros 8 |>.u32le scale |>.u32le 0
  -- A record about the pointer says whether it has a time, and the time.
  let w := if 8 ≤ tag && tag ≤ 13 then w.u32le (if stamp.isSome then 1 else 2) |>.u32le (stamp.getD 0)
    else w.u32le label.utf8ByteSize.toUInt32 |>.u32le 0
  ((w.append label.toUTF8).zeros (80 - label.utf8ByteSize)).bytes

private def geometry := record 1 2048 2048 64
private def program : Program Nat Nat Nat Nat where
  init := (0,[.after 1500001 2])
  scene n := Window "Worker" (Text (toString n))
  update m n := (m+n,[])

private def config (fonts : LayoutFonts lim) : Config Nat lim :=
  {backend := {fonts,controlMotion := false},size := ⟨32,32⟩,checkFrames := true}

private def openState (cfg : Config Nat lim) : Option S := do
  let s : S ← (start program cfg).toOption
  let .openWindow 32 32 "Worker" next ← (s.plan (epoch-1000000)).toOption | none
  next.toOption

private def initial (cfg : Config Nat lim) : Option S := do
  let s ← openState cfg
  let .poll 10000 wake ← (s.plan (epoch-1000000)).toOption | none
  guard (!(wake none (epoch+timeoutNs)).isOk && !(wake (some (record 2)) epoch).isOk)
  let s ← (wake none epoch).toOption
  let .poll 9999 wake ← (s.plan epoch).toOption | none
  (wake (some geometry) epoch).toOption

private def submit (s : S) (t : Instant) (width height : UInt32) : Option S := do
  let .present f sent ← (s.plan t).toOption | none
  guard (f.width == width && f.height == height && f.pixels.size == width.toNat*height.toNat*4)
  let s ← (sent t).toOption
  let .readback g checked ← (s.plan t).toOption | none
  guard (f.pixels == g.pixels && !(checked .empty).isOk)
  (checked f.pixels).toOption

private def advance (s : S) (now : Instant) : Option S := do
  let .advance next ← (s.plan now).toOption | none
  next.toOption

-- Interleave a spurious wake, a key at the timer deadline, and its text
-- continuation. The timer's publication precedes delivery of the key.
private def ordering (cfg : Config Nat lim) : Option Unit := do
  let s ← submit (← initial cfg) epoch 32 32
  let .poll 2 wake ← (s.plan epoch).toOption | none
  let due := epoch+1500001
  let s ← (wake none (due-1)).toOption
  let .poll 1 wake ← (s.plan epoch).toOption | none
  guard (!(wake (some ⟨#[1]⟩) due).isOk)
  let s ← (wake (some (record 14 (label := "a"))) due).toOption
  let s ← submit s due 32 32
  let s ← advance (← advance s due) due
  let .poll 0xffffffff wake ← (s.plan due).toOption | none
  -- A bad menu record is counted, and the loop waits again. A bad appearance ends it.
  let odd ← advance (← (wake (some (record 17)) due).toOption) due
  let .poll 0xffffffff _ ← (odd.plan due).toOption | none
  guard (odd.stats.refused == 1 && odd.stats.refusal.isSome)
  let bad ← (wake (some (record 18)) due).toOption
  let .advance (.error _) ← (bad.plan due).toOption | none
  let s ← advance (← (wake (some (record 1 2560 2048 128)) due).toOption) due
  let s ← submit s due 80 64
  let .poll _ wake ← (s.plan due).toOption | none
  let s ← advance (← (wake (some (record 4)) due).toOption) due
  let .done stats ← (s.plan due).toOption | none
  guard (stats == {frames := 3,checked := 3})

private def deadlines (cfg : Config Nat lim) : Option Unit := do
  let cap : Nat := 4294967295 * 1000000
  guard (timeout 0 (some (cap-1000000)) == 0xfffffffe && timeout 0 (some (cap-999999)) == 0xffffffff &&
    timeout 0 (some cap) == 0xffffffff && timeout 0 (some (cap+1)) == 0xffffffff)
  guard (timeout 4 (some 3) == 0 && timeout 4 (some 5) == 1 &&
    timeout 0 (some (2^60)) == 0xffffffff)
  let s ← submit (← initial {cfg with stopAfter := some 1000000}) (epoch+250000) 32 32
  let .poll 1 wake ← (s.plan (epoch+1000000)).toOption | none
  let t := epoch+1250000
  let stopped ← (wake (some (record 7)) (t+1000000)).toOption
  let .done late ← (stopped.plan (t+1000000)).toOption | none
  guard (late == {frames := 1,checked := 1})
  let .done stats ← ((← advance s t).plan t).toOption | none
  guard (stats == {frames := 1,checked := 1})

private structure Trace where
  layer : ByteArray := .empty
  waits : List UInt32 := []
  actions : List String := []

private def logAction (a : String) : StateM Trace Unit :=
  modify fun s => {s with actions := s.actions ++ [a]}

private def ops : Ops (StateM Trace) Nat Nat Nat Nat where
  now := pure epoch
  openWindow _ _ _ := logAction "open"
  closeWindow := logAction "close"
  configure s := logAction s!"title {s.title} {s.least} {s.most}"
  next ms := do
    let first := (← get).waits.isEmpty
    modify fun s => {s with waits := s.waits ++ [ms]}
    return if first then some geometry else none
  present _ _ bytes := do
    logAction "frame"
    modify fun s => {s with layer := bytes}
  readback w h budget := do
    logAction "check"
    let bytes := (← get).layer
    return if budget.toNat == bytes.size && w == 32 && h == 32 then bytes else .empty
  jobs := {
    effect := fun e => do
      logAction s!"effect {e}"
      return if e == 41 then some 3 else none
    launch := fun run => do
      let n := run ()
      logAction s!"launch {n}"
      return n
    check := fun n => pure (if n == 4 then some n else none)
    cancel := fun n => logAction s!"cancel {n}" }

private def tasks : Program Nat Nat Nat Nat :=
  {program with
    init := (0,[.app 41,.task ⟨fun _ => 4⟩,.app 42,.task ⟨fun _ => 99⟩])
    onEffect := fun id n => if id == 0 then some n else none
    update := fun m n => (n+m,if m == 4 then [.app (n+m),.quit] else [])}

private def run (s : S) : StateM Trace Bool := do
  let mut s := s
  for _ in [:64] do
    match ← perform ops s with
    | .error _ => return false
    | .ok (.inl stats) =>
      cleanup ops s
      return stats == {frames := 2,checked := 2}
    | .ok (.inr next) => s := next
  return false

private def transcript (cfg : Config Nat lim) : Bool := Id.run do
  let .ok s := start tasks cfg | return false
  let (ok,trace) := (run s).run {}
  return ok && trace.waits == [10000,0,0,0] && trace.actions ==
    ["open","frame","check","effect 41","launch 4","effect 42","launch 99",
     "frame","check","effect 7","cancel 99","close"]

-- Simulate unwinding before a task completes, using the last completed
-- state. No close is issued when opening failed.
private def unwind (cfg : Config Nat lim) : Bool := Id.run do
  let .ok s := start tasks cfg | return false
  if !((cleanup ops s).run {}).2.actions.isEmpty then return false
  let mut s := s
  let mut trace := ({} : Trace)
  for _ in [:16] do
    let (.ok (.inr next),t) := (perform ops s).run trace | return false
    s := next
    trace := t
    if t.actions.getLast? == some "launch 99" then
      return ((cleanup ops s).run {}).2.actions == ["cancel 4","cancel 99","close"]
  return false

-- Inject a bad event while waiting for a task. The native wait must be
-- bounded despite the absence of any application timer. Failure still
-- leaves the handle and window available for exception-path cleanup.
private def fault (cfg : Config Nat lim) : Bool := Id.run do
  let p := {program with init := (0,[.task ⟨fun _ => 99⟩])}
  let .ok s := start p cfg | return false
  let broken := {ops with next := fun ms => do
    let msg ← ops.next ms
    return some (msg.getD (geometry.extract 0 127))}
  let mut s := s
  let mut trace := ({} : Trace)
  for _ in [:16] do
    let (turn,t) := (perform broken s).run trace
    match turn with
    | .ok (.inr next) => s := next; trace := t
    | .ok (.inl _) => return false
    | .error _ =>
      let endTrace := ((cleanup broken s).run t).2
      return endTrace.waits == [10000,2] && endTrace.actions ==
        ["open","frame","check","launch 99","cancel 99","close"]
  return false

-- A task ID is local to its originating window generation. Test the
-- shared registry with overlapping IDs as well as single-window Unit.
private def owners : Option Unit := do
  let jobs : Backend.Jobs.State Nat Nat Nat Nat {lim with eventQueue := 2} := {}
  let launch := fun o => Backend.Jobs.Command.launch (ε := Nat) o 0 ⟨fun _ => 1⟩
  let .launch _ a ← (jobs.issue (launch 1) id).toOption | none
  let jobs := a 10
  guard (!(jobs.issue (launch 1) id).isOk)
  let .launch _ b ← (jobs.issue (launch 2) id).toOption | none
  let jobs := b 20
  guard (!(jobs.issue (launch 3) id).isOk)
  let .probe _ finish := jobs.probe (ε := Nat) id | none
  let jobs := finish (some ((1,0),42))
  let .cancel 20 jobs ← (jobs.issue (ε := Nat) (.cancel 2 0) id).toOption | none
  guard (jobs.pending && !jobs.running)
  let some (.task 1 0 42,drained) := jobs.pop | none
  guard (!drained.pending)
  let .ready revoked ← (jobs.issue (ε := Nat) (.cancel 1 0) id).toOption | none
  guard (!revoked.pending)

private def callback (tag code lo : UInt32) (hi := (0 : UInt32)) : ByteArray :=
  ((Bytes.Writer.empty 128).u32le tag |>.u32le code |>.u32le lo |>.u32le hi |>.zeros 112).bytes

private def serviceCodec : Option Unit := do
  let decode := LeanGtk.Mac.Service.decode lim
  let click := callback 17 3 1 2
  let .menu 8589934593 3 (cause := .other) ← (decode click).toOption | none
  let .menu 8589934593 3 (cause := .mouse) ← (decode (click.set! 16 1)).toOption | none
  let .menu 8589934593 3 (cause := .key) ← (decode (click.set! 16 2)).toOption | none
  let .appearance a ← (decode (callback 18 5 512)).toOption | none
  guard (a == {dark := true,reduceMotion := true,textScale := 8})
  for b in [callback 17 0 1,callback 17 1 0,callback 18 8 64,callback 18 0 0,
            callback 18 0 513,callback 18 0 64 1,click.set! 127 1,
            click.set! 16 3,click.set! 16 255,callback 17 0 1 2,
            (callback 18 1 64).set! 16 1,click.extract 0 127,click.push 0] do
    guard (!(decode b).isOk)
  -- Beside the lowest byte of the cause, everything from offset 16 on is zero.
  guard ((List.range 111).all fun i => !(decode ((click.set! 16 1).set! (i+17) 1)).isOk)
  guard (!(LeanGtk.Mac.Service.decode {lim with displayReply := 127} click).isOk)

private def services : LeanGtk.Mac.Service.Config Nat Nat where
  appearance := true
  title := fun _ => "Actions"
  menu := some fun n => MenuCommands.build n [
    {group := "file",key := "run",title := "Run",message := n+1,
     shortcut := some {key := .character 'k',«meta» := true}},
    {group := "file",key := "stop",title := "Stop",message := 99,enabled := fun _ => false}]

private def serviceApp : Program Nat Nat Nat Nat :=
  {program with
    init := (0,[])
    subscriptions := fun _ => [
      .appearance (fun a => if a == {
        dark := true,highContrast := true,reduceMotion := true,
        textScale := 3/2} then 2 else 4),.appearance (fun _ => 10)]}

/-- Why a choice without a row is refused. -/
private def goneRow : Error := .notFound "row of a menu choice"

private def menuInput (cfg : Config Nat lim) : Option Unit := do
  let click := HostInput.display (μ := Nat) (ρ := Nat) (callback 17 1 1)
  let (off,_) ← (LeanGtk.Mac.Backend.start serviceApp cfg.backend geometry).toOption
  let (refused,_) ← (LeanGtk.Mac.Backend.step off click).toOption
  guard (refused.runtime.model == 0 && refused.refused == [.protocol "AppKit" "unsolicited selection"])
  guard (off.requests.isEmpty &&
    !(LeanGtk.Mac.Backend.step off (.display (callback 18 0 64))).isOk)
  let (s,_) ← (LeanGtk.Mac.Backend.start serviceApp cfg.backend geometry (services := services)).toOption
  let [.watchAppearance,.menu packet] := s.requests | none
  guard ((packet.bytes.extract 0 8) == ⟨#[76,71,77,49,1,0,0,0]⟩)
  for b in [callback 17 2 1,callback 17 99 1,callback 17 1 1 1] do
    let (ignored,_) ← (LeanGtk.Mac.Backend.step s (.display b)).toOption
    guard (ignored.runtime.model == 0 && ignored.requests.isEmpty)
    guard (ignored.refused == [goneRow])
  let (s,o) ← (LeanGtk.Mac.Backend.step s click).toOption
  guard (s.runtime.model == 1 && s.runtime.host.route.activation.issued == 0 &&
    o.outputs.all (fun out => out.events.isEmpty && out.published))
  let (s,_) ← (LeanGtk.Mac.Backend.step s click).toOption
  -- The frame of the first click changed no row, so the revision is still that of now. The message is the new one.
  guard (s.runtime.model == 3 && s.requests.isEmpty && s.refused.isEmpty)
  let (s,_) ← (LeanGtk.Mac.Backend.step s (.display (record 2))).toOption
  -- Command-K resolves the updated row, once, without companion text.
  let key := (record 14 (label := "k")).set! 4 40 |>.set! 10 16
  let (s,o) ← (LeanGtk.Mac.Backend.step s (.display key)).toOption
  guard (s.runtime.model == 7 && !o.more && s.runtime.host.route.activation.issued == 1)

/-- A record of tag 23 in which one byte is another, at every place, or that is too short or too long. -/
private def badAbouts : List ByteArray :=
  (List.range 124).map (fun i => (callback 23 0 0).set! (i+4) 1) ++
    [(callback 23 0 0).extract 0 127,(callback 23 0 0).push 0]

-- About is an ordinary message, once, without an activation. Without a message, or with anything beside
-- the tag, it is refused and the program goes on.
private def about (cfg : Config Nat lim) : Option Unit := do
  let good := callback 23 0 0
  let decode := LeanGtk.Mac.Service.decode lim
  let .about ← (decode good).toOption | none
  guard (good == LeanGtk.Mac.Service.aboutRecord && badAbouts.all fun b => !(decode b).isOk)
  guard (!(LeanGtk.Mac.Service.decode {lim with displayReply := 127} good).isOk)
  let input := HostInput.display (μ := Nat) (ρ := Nat)
  let (s,_) ← (LeanGtk.Mac.Backend.start serviceApp cfg.backend geometry (services := {about := some 5})).toOption
  guard s.requests.isEmpty
  let (t,o) ← (LeanGtk.Mac.Backend.step s (input good)).toOption
  guard (t.runtime.model == 5 && o.uploaded == 1 && !o.more && t.refused.isEmpty &&
    t.runtime.host.route.activation.issued == 0 && o.outputs.all (·.events.isEmpty))
  for b in badAbouts do
    let (t,_) ← (LeanGtk.Mac.Backend.step s (input b)).toOption
    guard (t.runtime.model == 0 && t.refused.length == 1)
  let (off,_) ← (LeanGtk.Mac.Backend.start serviceApp cfg.backend geometry (services := services)).toOption
  let (off,_) ← (LeanGtk.Mac.Backend.step off (input good)).toOption
  guard (off.runtime.model == 0 && off.refused == [.protocol "AppKit" "unsolicited About"])
  -- The reason is counted once.
  let (off,_) ← (LeanGtk.Mac.Backend.step off (input (record 2))).toOption
  guard off.refused.isEmpty

-- The token of a menu choice is that of a key at the same place, with the time of the loop. A cause that
-- is none is refused, and the program goes on.
private def menuToken (cfg : Config Nat lim) : Option Unit := do
  let services : LeanGtk.Mac.Service.Config Nat Nat := {
    menu := some fun n => MenuCommands.build n [
      {group := "file",key := "open",title := "Open",message := n+1,activated := some fun t => 100+t.serial},
      {group := "file",key := "run",title := "Run",message := n+10}]}
  let step := fun s (b : ByteArray) => (LeanGtk.Mac.Backend.step s (.display (ρ := Nat) b)).toOption
  let (s,_) ← (LeanGtk.Mac.Backend.start serviceApp cfg.backend geometry (services := services)).toOption
  let (s,_) ← (LeanGtk.Mac.Backend.step s (.clock 40)).toOption
  for cause in [1,2] do
    let (t,o) ← step s ((callback 17 1 1).set! 16 cause)
    let ledger := t.runtime.host.route.activation
    let (_,some token) := s.runtime.host.route.activation.choose .key | none
    guard (t.runtime.model == 100 && ledger.issued == 1 && t.refused.isEmpty &&
      ledger.deadline? lim token == some (40+lim.activationWindow) && o.outputs.all (·.events.isEmpty))
    -- The next one has the next number and the same revision, and no menu had the revision after it.
    let (gone,_) ← step t ((callback 17 1 2).set! 16 cause)
    guard (gone.runtime.model == 100 && gone.runtime.host.route.activation.issued == 1 && gone.refused == [goneRow])
    let (t,_) ← step t ((callback 17 1 1).set! 16 cause)
    guard (t.runtime.model == 201 && t.runtime.host.route.activation.issued == 2)
    let (t,_) ← step s ((callback 17 2 1).set! 16 cause)
    guard (t.runtime.model == 10 && t.runtime.host.route.activation.issued == 0)
  let (t,_) ← step s (callback 17 1 1)
  guard (t.runtime.model == 1 && t.runtime.host.route.activation.issued == 0)
  for b in [(callback 17 1 1).set! 16 3,(callback 17 1 1).set! 17 1,((callback 17 1 1).set! 16 1).set! 20 1,
      (callback 17 0 1).set! 16 1] do
    let (t,_) ← step s b
    guard (t.runtime.model == 0 && t.refused.length == 1 && t.runtime.host.route.activation.issued == 0)

private def appearance (cfg : Config Nat lim) : Option Unit := do
  let (s,_) ← (LeanGtk.Mac.Backend.start serviceApp cfg.backend geometry (services := services)).toOption
  let (s,o) ← (LeanGtk.Mac.Backend.step s (.display (callback 18 7 96))).toOption
  -- Two subscriptions, one update per budget. No intermediate snapshot.
  guard (s.runtime.model == 2 && o.more && s.requests.isEmpty && o.uploaded == 0 &&
    !(LeanGtk.Mac.Backend.step s (.display (callback 17 1 1))).isOk)
  let (s,o) ← (LeanGtk.Mac.Backend.step s .pump).toOption
  let env := s.runtime.cfg.context.env
  guard (s.runtime.model == 12 && o.uploaded == 1 && !o.more &&
    s.requests.isEmpty && s.runtime.animation.forceReduce &&
    s.runtime.cfg.context.scale == .one && s.runtime.host.route.activation.issued == 0 &&
    (env.read .colorScheme).toOption == some .dark && (env.read .contrast).toOption == some .increased &&
    (env.read .reduceMotion).toOption == some true && (env.read .textScale).toOption == some (3/2))
  let (s,_) ← (LeanGtk.Mac.Backend.step s (.display (callback 17 1 2))).toOption
  guard (s.runtime.model == 12 && s.refused == [goneRow])
  let (s,_) ← (LeanGtk.Mac.Backend.step s (.display (callback 17 1 1))).toOption
  guard (s.runtime.model == 25)
  let (s,_) ← (LeanGtk.Mac.Backend.step s (.display (callback 18 0 64))).toOption
  let (s,_) ← (LeanGtk.Mac.Backend.step s .pump).toOption
  let env := s.runtime.cfg.context.env
  guard (!s.runtime.animation.forceReduce && env.bindings.length == 4 &&
    (env.read .colorScheme).toOption == some .light && (env.read .contrast).toOption == some .standard &&
    (env.read .textScale).toOption == some 1)

-- Failure leaves the old frame and lookup installed, even though update
-- advanced the model. The next click must use the old row's message.
private def failedPublication (cfg : Config Nat lim) : Option Unit := do
  let p := {serviceApp with
    scene := fun n =>
      Window "Worker" (Text (if n == 1 then String.ofList (List.replicate 1025 'a') else toString n))}
  let (s,_) ← (LeanGtk.Mac.Backend.start p cfg.backend geometry (services := services)).toOption
  let (s,o) ← (LeanGtk.Mac.Backend.step s (.display (callback 17 1 1))).toOption
  guard (s.runtime.model == 1 && s.requests.isEmpty && o.uploaded == 0 &&
    o.outputs.any (fun out => !out.published && !out.errors.isEmpty))
  let (s,o) ← (LeanGtk.Mac.Backend.step s (.display (callback 17 1 1))).toOption
  guard (s.runtime.model == 2 && o.uploaded == 1 && s.requests.isEmpty)
  -- That frame was published, so the row has its new message.
  let (s,_) ← (LeanGtk.Mac.Backend.step s (.display (callback 17 1 1))).toOption
  guard (s.runtime.model == 5)

/-- Pictures that arrived, and the zoom. The message 0 is a picture and 1 zooms out
(docs/menu-choice-plan.md §10). -/
private def viewer : Program (Nat × Nat) Nat Nat Nat where
  init := ((0,8),[])
  scene m := Window "Viewer" (Text s!"{m.1} pictures, zoom {m.2}")
  update msg m := (if msg == 0 then (m.1+1,m.2) else (m.1,m.2-1),[])

-- The program of issue #54: a frame between a choice and its reading.
private def lateChoice (cfg : Config Nat lim) : Option Unit := do
  let services : LeanGtk.Mac.Service.Config (Nat × Nat) Nat := {
    menu := some fun m => MenuCommands.build m [{group := "view",key := "out",title := "Zoom out",message := 1}]}
  let (s,_) ← (LeanGtk.Mac.Backend.start viewer cfg.backend geometry (services := services)).toOption
  let (c,_) ← (LeanGtk.Mac.Backend.step s (.display (callback 17 1 1))).toOption
  guard (s.requests.length == 1 && c.runtime.model == (0,7) && c.refused.isEmpty)
  let (t,o) ← (s.deliver 0).toOption
  guard (t.runtime.model == (1,8) && o.uploaded == 1 && t.requests.isEmpty)
  let (u,_) ← (LeanGtk.Mac.Backend.step t (.display (callback 17 1 1))).toOption
  guard (u.runtime.model == (1,7) && u.refused.isEmpty)

/-- The message is the next model. Two rows depend on it. -/
private def rowsApp : Program Nat Nat Nat Nat := {program with init := (0,[]),update := fun m _ => (m,[])}

private def rowsServices : LeanGtk.Mac.Service.Config Nat Nat where
  menu := some fun n => MenuCommands.build n [
    {group := "edit",key := "undo",title := "Undo",message := 50,enabled := fun n => n == 1},
    {group := "view",key := "out",title := if n == 2 then "Zoom in" else "Zoom out",message := 100+n,
     enabled := fun n => n != 3},
    {group := "file",key := "open",title := "Open",message := 200+n,activated := some fun t => 300+t.serial}]

-- A choice of the first menu, whose row Zoom out has the tag 2, once a frame has changed some row.
private def changedRows (cfg : Config Nat lim) : Option Unit := do
  let step := fun s (b : ByteArray) => (LeanGtk.Mac.Backend.step s (.display (ρ := Nat) b)).toOption
  let (s,_) ← (LeanGtk.Mac.Backend.start rowsApp cfg.backend geometry (services := rowsServices)).toOption
  let (s,_) ← (LeanGtk.Mac.Backend.step s (.clock 40)).toOption
  -- Another row changes its flag: the shim gets the menu, and the choice arrives with the message of now.
  let (t,_) ← (s.deliver 1).toOption
  let [.menu packet] := t.requests | none
  guard (packet.bytes[4]? == some 2)
  let (u,_) ← step t (callback 17 2 1)
  guard (u.runtime.model == 101 && u.refused.isEmpty)
  -- The row itself is renamed or disabled: no message, and one refusal with its reason.
  for n in [2,3] do
    let (t,_) ← (s.deliver n).toOption
    guard (t.requests.length == 1)
    let (u,_) ← step t (callback 17 2 1)
    guard (u.runtime.model == n && u.refused == [goneRow] && u.runtime.host.route.activation.issued == 0)
    let (u,_) ← step u (record 2)
    guard u.refused.isEmpty
  -- One token, with the time of the delivery and not of the frame before.
  let (t,_) ← (LeanGtk.Mac.Backend.step t (.clock 70)).toOption
  let (_,some token) := t.runtime.host.route.activation.choose .key | none
  let (u,_) ← step t ((callback 17 3 1).set! 16 1)
  let ledger := u.runtime.host.route.activation
  guard (u.runtime.model == 300 && ledger.issued == 1 && u.refused.isEmpty &&
    ledger.deadline? lim token == some (70+lim.activationWindow))

-- Thirty frames with the same rows ask for one menu, and its choice gets the message of the last frame.
private def quietFrames (cfg : Config Nat lim) : Option Unit := do
  let (s,_) ← (LeanGtk.Mac.Backend.start rowsApp cfg.backend geometry (services := rowsServices)).toOption
  let mut s := s
  let mut menus := s.requests.length
  for n in [10:40] do
    let (t,o) ← (s.deliver n).toOption
    guard (o.uploaded == 1)
    menus := menus + t.requests.length
    s := t
  let (t,_) ← (LeanGtk.Mac.Backend.step s (.display (callback 17 2 1))).toOption
  guard (menus == 1 && t.runtime.model == 139 && t.refused.isEmpty)

-- A click read at a timer deadline is delivered after the frame of the timer, with the message of that frame.
private def stagedClick (cfg : Config Nat lim) : Option Unit := do
  let s : S ← (start program cfg (services := {services with appearance := false})).toOption
  let .openWindow _ _ _ opened ← (s.plan epoch).toOption | none
  let .poll _ first ← ((← opened.toOption).plan epoch).toOption | none
  let s ← submit (← (first (some geometry) epoch).toOption) epoch 32 32
  let .service (.menu _) ack ← (s.plan epoch).toOption | none
  guard !(ack (ByteArray.empty.push 0)).isOk
  let .poll _ poll ← ((← (ack .empty).toOption).plan epoch).toOption | none
  let due := epoch + 1500001
  let s ← submit (← (poll (some (callback 17 1 1)) due).toOption) due 32 32
  let s ← advance s due
  -- The timer adds 2, and the row then adds 3.
  let .present shown _ ← (s.plan due).toOption | none
  let (five,_) ← (LeanGtk.Mac.Backend.start {program with init := (5,[])} cfg.backend geometry).toOption
  guard (five.runtime.front.map (·.surface.bytes) == some shown.pixels)
  let s ← submit s due 32 32
  let .poll _ _ ← (s.plan due).toOption | none

private def nativeServices (cfg : Config Nat lim) : Option Unit := do
  let s : S ← (start serviceApp cfg (services := services)).toOption
  let send := fun req : LeanGtk.Mac.Service.Request => do
    logAction (if req.packet == "LGA1".toUTF8 then "watch" else "menu")
    pure ByteArray.empty
  let mut s := s
  let mut trace := ({} : Trace)
  for _ in [:6] do
    if trace.actions == ["open","frame","check"] then
      guard (((perform ops s).run trace).1 matches .error _)
      let bad := fun _ => pure (ByteArray.empty.push 1)
      guard (((perform ops s (some bad)).run trace).1 matches .error _)
    let (.ok (.inr next),t) := (perform ops s (some send)).run trace | none
    s := next
    trace := t
  let .poll _ _ ← (s.plan epoch).toOption | none
  guard (((cleanup ops s).run trace).2.actions == ["open","frame","check","watch","menu","close"])

/-- The model picks the title and the bounds. -/
private def sizes : Program Nat Nat Nat Nat where
  init := (0,[.after 1500001 1])
  update m _ := (m,[])
  scene n := {Window s!"Size {n}" (Text (toString n)) with
    options := if n == 0 then {minimum := some ⟨16,16⟩,maximum := some ⟨32,48⟩} else {}}

-- The window gets them right after the frame of the view that asks for them, and only then waits.
private def settings (cfg : Config Nat lim) : Option Unit := do
  let s : S ← (start sizes cfg).toOption
  let .openWindow 32 32 "Size 0" next ← (s.plan epoch).toOption | none
  let .poll _ wake ← ((← next.toOption).plan epoch).toOption | none
  let s ← submit (← (wake (some geometry) epoch).toOption) epoch 32 32
  let .configure ⟨"Size 0",(16,16),(32,48),false⟩ next ← (s.plan epoch).toOption | none
  let .poll _ wake ← ((← next.toOption).plan epoch).toOption | none
  let due := epoch+1500001
  let s ← submit (← (wake none due).toOption) due 32 32
  let .configure ⟨"Size 1",(0,0),(0,0),false⟩ next ← (s.plan due).toOption | none
  let .poll 0xffffffff _ ← ((← next.toOption).plan due).toOption | none
  -- Contradictory bounds and a bad title end the start, before a window is there.
  let bad := fun (w : Scene Nat) => ((start {sizes with scene := fun _ => w} cfg : Result S)).isOk
  guard !(bad {Window "a" (Text "") with options := {minimum := some ⟨9,9⟩,maximum := some ⟨8,9⟩}})
  guard !(bad (Window "a\x00" (Text "")))

/-! ## Full screen, on a stand-in for the shim and the system -/

private inductive Msg where
  | toggle
  | told (on : Bool)

/-- What happens outside while the loop waits. -/
private inductive Step where
  /-- The model changes its wish. -/
  | toggle
  /-- The user starts a change. -/
  | user
  /-- The change under way is over, or it failed, or it ended without a word. -/
  | arrive | fail | silent
  | wait (time : Duration)

private structure World where
  now : Instant := epoch
  full : Bool := false
  /-- The change under way, and where it leads. -/
  moving : Option Bool := none
  records : List ByteArray := [geometry]
  steps : List Step
  log : List String := []
  /-- The longest wait while a report does not come. -/
  longest : UInt32 := 0

private def note (a : String) : StateM World Unit := modify fun w => {w with log := w.log ++ [a]}

private def World.over (w : World) (on : Bool) : World :=
  {w with full := on,moving := none,records := w.records ++ [LeanGtk.Mac.Service.fullScreenRecord on]}

private def World.step (w : World) : Step → World
  | .toggle => {w with records := [LeanGtk.Mac.Service.aboutRecord]}
  | .user => {w with moving := some !w.full}
  | .arrive => w.over (w.moving.getD w.full)
  | .fail => w.over w.full
  | .silent => {w with moving := none}
  | .wait time => {w with now := w.now+time}

/-- The user closes the window after the last step. -/
private def outside (able bounded : Bool) : Ops (StateM World) Msg Bool Nat Nat where
  now := return (← get).now
  openWindow _ _ _ := pure ()
  closeWindow := pure ()
  configure s := if bounded then note s!"most {s.most.1}x{s.most.2}" else pure ()
  next ms := do
    let before ← get
    let w := match before.records,before.steps with
      | [],step :: rest => {before with steps := rest}.step step
      | [],[] => {before with records := [record 4]}
      | _,_ => before
    let longest := match before.steps with
      | .silent :: _ | .wait _ :: _ => max w.longest ms
      | _ => w.longest
    set {w with records := w.records.drop 1,longest}
    return w.records.head?
  present _ _ _ := pure ()
  readback _ _ _ := pure .empty
  jobs := {
    effect := fun on => do note s!"told {on}"; return none
    launch := fun _ => pure 0
    check := fun _ => pure none
    cancel := fun _ => pure () }
  fullScreen := if able then some fun on => do
    let w ← get
    if w.moving.isSome || w.full == on then
      note s!"busy {on}"
      return false
    set {w with moving := some on}
    note s!"ask {on}"
    return true else none

/-- The view differs in its wish alone. With `follow` the program copies every report into its model. -/
private def screens (wish follow : Bool) (most : Option Size) : Program Bool Msg Bool Nat where
  init := (wish,[])
  update msg wish := match msg with
    | .toggle => (!wish,[])
    | .told on => (if follow then on else wish,[.app on])
  subscriptions _ := [.fullScreen .told]
  scene wish := {Window "Screen" (Text "a") with options := {fullScreen := wish,maximum := most}}

private structure Heard where
  log : List String
  refused : Nat
  longest : UInt32
  deriving BEq,Repr

private def play (fonts : LayoutFonts lim) (steps : List Step) (wish := false) (follow := false)
    (most : Option Size := none) (able := true) : Option Heard := Id.run do
  let cfg : Config Msg lim := {backend := {fonts,controlMotion := false},size := ⟨32,32⟩}
  let .ok s := (start (τ := Nat) (screens wish follow most) cfg (services := {about := some .toggle}) :
    Result (State Bool Msg Bool Nat Nat lim)) | return none
  let mut s := s
  let mut world : World := {steps}
  for _ in [:400] do
    let (turn,w) := (perform (outside able most.isSome) s).run world
    world := w
    match turn with
    | .error _ => return none
    | .ok (.inl stats) =>
      return if stats.code == 0 && w.steps.isEmpty then some ⟨w.log,stats.refused,w.longest⟩ else none
    | .ok (.inr next) => s := next
  return none

private def hears (name : String) (got : Option Heard) (log : List String) (refused := 0) : IO Nat := do
  let good := got.any fun h => h.log == log && h.refused == refused
  unless good do IO.eprintln s!"  heard {repr got}"
  expect s!"full screen: {name}" good

private def fullScreen (fonts : LayoutFonts lim) : IO Nat := do
  let mut n := 0
  n := n + (← hears "asked by the program, both ways" (play fonts [.toggle,.arrive,.toggle,.arrive])
    ["ask true","told true","ask false","told false"])
  n := n + (← hears "changed by the user, both ways, and not undone"
    (play fonts [.user,.arrive,.user,.arrive,.toggle,.arrive,.user,.arrive])
    ["told true","told false","ask true","told true","told false"])
  n := n + (← hears "a wish that the user fulfilled before" (play fonts [.user,.arrive,.toggle]) ["told true"])
  n := n + (← hears "a wish during a change of the user" (play fonts [.user,.toggle,.arrive])
    ["busy true","told true"])
  n := n + (← hears "a wish during a change of the user that fails" (play fonts [.user,.toggle,.fail,.arrive])
    ["busy true","ask true","told false","told true"])
  n := n + (← hears "a wish reversed during a change" (play fonts [.toggle,.toggle,.arrive,.arrive])
    ["ask true","ask false","told true","told false"])
  n := n + (← hears "a wish reversed twice during a change" (play fonts [.toggle,.toggle,.toggle,.arrive])
    ["ask true","told true"])
  n := n + (← hears "a failed change is told and not repeated"
    (play fonts [.toggle,.fail,.toggle,.toggle,.arrive,.toggle,.fail])
    ["ask true","told false","ask true","told true","ask false","told true"])
  n := n + (← hears "from the start" (play fonts [.arrive] (wish := true)) ["ask true","told true"])
  n := n + (← hears "a program that follows the reports"
    (play fonts [.user,.arrive,.user,.arrive,.toggle,.toggle,.arrive,.arrive,.toggle,.fail] (follow := true))
    ["told true","told false","ask true","ask false","told true","told false","ask true","told false"])
  n := n + (← hears "no largest size meanwhile"
    (play fonts [.toggle,.arrive,.toggle,.arrive] (most := some ⟨32,48⟩))
    ["most 32x48","most 0x0","ask true","most 0x0","told true","most 0x0","ask false","most 32x48","told false"])
  n := n + (← hears "the largest size after a failed change"
    (play fonts [.toggle,.toggle,.fail] (most := some ⟨32,48⟩))
    ["most 32x48","most 0x0","ask true","most 0x0","most 32x48","told false"])
  -- Without a report the loop waits ten seconds, counts it, and hears the next wish.
  let silent := play fonts [.toggle,.silent,.wait timeoutNs,.toggle,.toggle,.arrive]
  n := n + (← hears "no report" silent ["ask true","ask true","told true"] 1)
  n := n + (← expect "full screen: a bounded wait" (silent.any (·.longest == 10000)))
  n := n + (← hears "no report, and the shim had not asked"
    (play fonts [.user,.toggle,.silent,.wait timeoutNs,.arrive]) ["busy true","ask true","told true"] 1)
  n := n + (← hears "closed during a change" (play fonts [.toggle,.user]) ["ask true"])
  n := n + (← hears "a host that cannot" (play fonts [.toggle,.toggle,.toggle] (able := false)) [] 2)
  let decode := LeanGtk.Mac.Service.decode lim
  let strict := [true,false].all fun on => Id.run do
    let b := LeanGtk.Mac.Service.fullScreenRecord on
    unless b == callback 19 (if on then 1 else 0) 0 && !(decode (b.push 0)).isOk &&
      !(decode (b.extract 0 127)).isOk do return false
    unless (match decode b with | .ok (.fullScreen x) => x == on | _ => false) do return false
    for i in [4:128] do
      if (decode (b.set! i 2)).isOk || (i > 4 && (decode (b.set! i 1)).isOk) then return false
    return true
  n := n + (← expect "full screen: the record is strict" strict)
  return n

/-! ## Input methods, on a stand-in for the shim -/

/-- What the shim reports next. A text has the number that it was told last, or the given one. -/
private inductive Typed where
  | event (record : ByteArray)
  /-- A key press with this label. In a replacement the old text is the first letter. -/
  | key (label : String) (code : UInt32 := 0)
  | text (kind : LeanGtk.Mac.Ime.Kind) (content : String := "") (editor : Option UInt32 := none)
  /-- These bytes behind the magic of a text. -/
  | broken (more : ByteArray)

private structure Desk where
  editor : UInt32 := 0
  records : List Typed
  log : List String := []

private def Typed.bytes (editor : UInt32) : Typed → ByteArray
  | .event b => b
  | .key label code => (((record 14 (label := label)).set! 4 code.toUInt8).set! 44 editor.toUInt8)
  | .text k s to => (⟨to.getD editor,k,if k = .replace then 1 else 0,0,s⟩ : LeanGtk.Mac.Ime.Record).encode
  | .broken more => "LTX1".toUTF8 ++ more

/-- The user closes the window after the last record. -/
private def desk (able : Bool) : Ops (StateM Desk) (Bool × String) String Nat Nat where
  now := return epoch
  openWindow _ _ _ := pure ()
  closeWindow := pure ()
  configure _ := pure ()
  next _ := modifyGet fun w => match w.records with
    | [] => (some (record 4),w)
    | r :: rest => (some (r.bytes w.editor),{w with records := rest})
  present _ _ _ := pure ()
  readback _ _ _ := pure .empty
  jobs := {
    effect := fun s => do modify fun w => {w with log := w.log ++ [s]}; return none
    launch := fun _ => pure 0
    check := fun _ => pure none
    cancel := fun _ => pure () }
  ime := if able then some fun ask => modify fun w =>
      let place := if ask.caret.y0 < ask.caret.y1 then " with a caret" else ""
      let log := if ask.serial == w.editor then w.log else w.log ++ [s!"editor {ask.serial}{place}"]
      {w with editor := ask.serial,log}
    else none

private def form : Program (String × String) (Bool × String) String Nat where
  init := (("",""),[])
  update msg m := match msg with
    | (false,s) => ((s,m.2),[.app s!"name {s}"])
    | (true,s) => ((m.1,s),[.app s!"pin {s}"])
  scene m := Window "Form" (VStack do
    TextField "Name" ⟨m.1,(false,·)⟩
    SecureField "Pin" ⟨m.2,(true,·)⟩)

private def types (fonts : LayoutFonts lim) (name : String) (input : List Typed) (log : List String)
    (refused := 0) (able := true) : IO Nat := do
  let cfg : Config (Bool × String) lim := {backend := {fonts,controlMotion := false},size := ⟨200,100⟩}
  let begin := [Typed.event (record 1 (200*64) (100*64) 64),.event (record 2),.key "\t" 48]
  let run : Except String (Desk × Nat) := do
    let mut s ← ((start (τ := Nat) form cfg).mapError toString :
      Except String (State (String × String) (Bool × String) String Nat Nat lim))
    let mut w : Desk := {records := begin ++ input}
    for _ in [:600] do
      let (turn,next) := (perform (desk able) s).run w
      w := next
      match turn with
      | .error e => throw (toString e)
      | .ok (.inl stats) => return (w,stats.refused)
      | .ok (.inr next) => s := next
    throw "no end"
  match run with
  | .error e => expect s!"input method: {name}: {e}" false
  | .ok (w,n) =>
    let good := w.log == log && n == refused && w.records.isEmpty
    unless good do IO.eprintln s!"  heard {w.log} and refused {n}"
    expect s!"input method: {name}" good

private def typing (fonts : LayoutFonts lim) : IO Nat := do
  let first := "editor 1 with a caret"
  let long := String.ofList (List.replicate 104 'x')
  let mut n := 0
  n := n + (← types fonts "a letter, Japanese, and a cancel"
    [.key "a",.text .commit "a",.text .preedit "に",.text .preedit "にほ",.text .commit "日本",
      .text .preedit "x",.text .cancel,.text .commit "!"]
    [first,"name a","name a日本","name a日本!","editor 0"])
  n := n + (← types fonts "a letter that is held, a choice, and the same choice again"
    [.key "e",.text .commit "e",.text .replace "eé",.text .replace "eé",.text .replace "éê" (some 2),.key "s",.text .commit "s"]
    [first,"name e","name é","name és","editor 0"])
  n := n + (← types fonts "a choice for a secure field"
    [.text .commit "e",.key "\t" 48,.key "e",.text .replace "eé",.text .replace "eé" (some 1)]
    [first,"name e","editor 0","pin e"] 1) -- a record with the number 0 is refused
  n := n + (← types fonts "a key alone brings no text" [.key "a",.key "b"] [first,"editor 0"])
  n := n + (← types fonts "texts and keys keep their order"
    [.text .commit "ab",.key "\x7f" 51,.text .commit "c",.key "\x7f" 51,.key "\x7f" 51]
    [first,"name ab","name a","name ac","name a","name ","editor 0"])
  n := n + (← types fonts "a host without input methods" [.key "a",.key "b",.text .commit "x" (some 9)]
    ["name a","name ab"] (able := false))
  n := n + (← types fonts "a secure field"
    [.text .commit "a",.key "\t" 48,.key "s",.text .commit "late" (some 1),.key "t"]
    [first,"name a","editor 0","pin s","pin st"])
  n := n + (← types fonts "another number" [.text .commit "a" (some 2),.text .commit "b"] [first,"name b","editor 0"])
  -- Among them the header alone, by which the shim tells that a text was lost.
  n := n + (← types fonts "refused records"
    [.text .commit "a",.broken .empty,.broken (⟨#[1,0,0,0,1]⟩ ++ ⟨Array.replicate 11 0⟩ ++ ⟨#[1,0,0,0]⟩),
      .broken ⟨Array.replicate 5000 7⟩,.broken ⟨Array.replicate 124 0⟩,.text .commit (long ++ String.ofList (List.replicate 921 'y')),
      .text .commit "b"] [first,"name a","name ab","editor 0"] 5)
  n := n + (← types fonts "a text of 128 bytes, as many as an event has" [.text .commit long]
    [first,"name " ++ long,"editor 0"])
  n := n + (← types fonts "the window loses the focus"
    [.text .preedit "に",.event (record 3),.text .commit "late" (some 1),.event (record 2),.key "\t" 48,.text .commit "a"]
    [first,"editor 0","editor 2 with a caret","name a","editor 0"])
  return n

/-! ## Late answers -/

private def milli : Nat := 1000000

private inductive Note where
  | ask | got (n : Nat) | frame | input | fin

/-- Asks after 100 ms and ends after 400 ms. Effects: 7 is the question, 8 a
key, 9 the end, and 1000 + n the message of the reply n. -/
private def asker (questions : Nat) (frames : Bool) : Program Nat Note Nat Nat where
  init := (0, [.after (100 * milli) .ask, .after (400 * milli) .fin])
  scene n := Window "Late" (Text (toString n))
  update msg n := match msg with
    | .ask => (n, .replicate questions (.app 7))
    | .got r => (n, [.app (1000 + r)])
    | .frame => (n + 1, [])
    | .input => (n, [.app 8])
    | .fin => (n, [.app 9, .quit])
  onEffect _ r := some (.got r)
  subscriptions _ := .activated (fun _ _ => .input) :: if frames then [.frames fun _ => .frame] else []

/-- The shim with a clock, and the host's side of the late answers. -/
private structure Later where
  now : Nat := epoch
  /-- Records of the window, by time. -/
  input : List (Nat × ByteArray) := []
  /-- When the first question is answered, by the time since it, with a number added to its id. -/
  plan : List (Nat × Nat × Option Nat) := []
  due : List (Nat × EffectId × Option Nat) := []
  queue : LeanGtk.Backend.LateQueue Nat lim := { phase := .running }
  rung : Bool := false
  effects : List (Nat × Nat) := []
  asked : Option Nat := none
  /-- Start and limit of each wait. -/
  waits : Array (Nat × UInt32) := #[]
  /-- Questions for a late answer. -/
  fetches : Nat := 0
  tasks : Nat := 0

private abbrev L := EStateM String Later

/-- Time passes. The answering threads first queue and then wake. -/
private def Later.pass (s : Later) (t : Nat) : Later :=
  let (past, due) := s.due.partition (·.1 ≤ t)
  { s with
    now := max s.now t, due, rung := s.rung || !past.isEmpty
    queue := past.foldl (fun q (_, id, reply) => (q.put id reply).toOption.getD q) s.queue }

/-- As `lgtk_mac_record`: a record first, then a wake-up, then the clock. -/
private def Later.look (s : Later) : Option (Option ByteArray × Later) :=
  match s.input with
  | (t, b) :: rest =>
    if t ≤ s.now then some (some b, { s with input := rest })
    else if s.rung then some (none, { s with rung := false }) else none
  | [] => if s.rung then some (none, { s with rung := false }) else none

private def later (defers : Bool := true) : Ops L Note Nat Nat Nat where
  now := return (← get).now
  openWindow _ _ _ := pure ()
  configure _ := pure ()
  closeWindow := pure ()
  present _ _ _ := pure ()
  readback _ _ _ := pure .empty
  next ms := do
    let s := (← get).pass (← get).now
    let mut s := { s with waits := s.waits.push (s.now, ms) }
    let ends := if ms == 0xffffffff then none else some (s.now + ms.toNat * milli)
    -- Only a record, a wake-up or the limit ends the wait, not an answer by itself.
    for _ in [:100] do
      if let some (b, left) := s.look then set left; return b
      if ends.any (· ≤ s.now) then set s; return none
      let some stop := [ends, (s.input.map (·.1)).min?, (s.due.map (·.1)).min?].reduceOption.min?
        | throw "asleep"
      s := s.pass stop
    throw "a wait without an end"
  jobs := {
    effect := fun e => do
      modify fun s => { s with effects := s.effects ++ [(e, s.now)] }
      return none
    launch := fun _ => do modify fun s => { s with tasks := s.tasks + 1 }; return 0
    check := fun _ => pure none
    cancel := fun _ => pure ()
    defer := if !defers then none else some fun id e => do
      modify fun s => { s with effects := s.effects ++ [(e, s.now)] }
      if e != 7 then return .now none
      if (← get).asked.isNone then modify fun s => { s with
        asked := some s.now, due := s.plan.map fun (t, k, reply) => (s.now + t, id + k, reply) }
      return .later
    arrived := if !defers then none else some do
      let s ← get
      let (found, queue) := s.queue.take
      set { s with queue, fetches := s.fetches + 1 }
      return found }

private structure Ran where
  result : Except String Stats
  last : Later

private def Ran.text (r : Ran) : String :=
  let how := match r.result with
    | .ok s => s!"{s.frames} frames, {s.refused} refused"
    | .error e => e
  s!"{r.last.effects.map fun (e, t) => (e, (t - epoch) / milli)}, {how}"

private def Ran.told (r : Ran) (marks : List Nat) (refused : Nat := 0) : Bool :=
  r.last.effects.map (·.1) == marks && match r.result with
    | .ok s => s.code == 0 && s.refused == refused && s.refusal.isSome == (refused != 0)
    | .error _ => false

private def Ran.time (r : Ran) (e : Nat) : Option Nat :=
  (r.last.effects.find? (·.1 == e)).map fun x => x.2 - epoch

/-- The waits that can block and began within 200 ms after the question, by the time since it. -/
private def Ran.during (r : Ran) : List (Nat × UInt32) :=
  let asked := (r.time 7).getD 0 + epoch
  (r.last.waits.toList.filter fun w => asked ≤ w.1 && w.1 < asked + 200 * milli && w.2 != 0).map
    fun (t, limit) => (t - asked, limit)

private def runLate (fonts : LayoutFonts lim) (plan : List (Nat × Nat × Option Nat)) (frames : Bool := false)
    (questions : Nat := 1) (input : List (Nat × ByteArray) := []) (defers : Bool := true)
    (door : Bool := false) : Ran := Id.run do
  let ops := later defers
  let ops := if door then
    {ops with jobs := {ops.jobs with effect := Backend.AuthElsewhere.door.elsewhere ops.jobs.effect}} else ops
  let cfg : Config Note lim := { backend := { fonts, controlMotion := false }, size := ⟨32, 32⟩ }
  let s : Result (State Nat Note Nat Nat Nat lim) := start (asker questions frames) cfg
  let mut last : Later := { plan, input := (epoch, geometry) :: input.map fun (t, b) => (epoch + t, b) }
  let .ok s := s | return ⟨.error "start", last⟩
  let mut s := s
  for _ in [:20000] do
    match (perform ops s).run last with
    | .error e w => return ⟨.error e, w⟩
    | .ok (.error e) w => return ⟨.error (toString e), w⟩
    | .ok (.ok (.inl stats)) w => return ⟨.ok stats, w⟩
    | .ok (.ok (.inr next)) w => s := next; last := w
  return ⟨.error "no end", last⟩

private def lateAnswers (fonts : LayoutFonts lim) : IO Nat := do
  let mut bad := 0
  let answer := [(200 * milli, 0, some 42)]
  let quiet := runLate fonts answer
  bad := bad + (← expect s!"the message of a late answer comes once, at its time ({quiet.text})"
    (quiet.told [7, 1042, 9] && quiet.time 7 == some (100 * milli) && quiet.time 1042 == some (300 * milli)))
  -- Only the timer of the program limits the single wait.
  bad := bad + (← expect s!"one wait for it, not cut short ({quiet.during})"
    (quiet.during == [(0, 300)]))
  let busy := runLate fonts answer (frames := true)
  let plain := runLate fonts [] (frames := true) (defers := false)
  bad := bad + (← expect s!"beside frames ({busy.text})" (busy.told [7, 1042, 9]))
  bad := bad + (← expect s!"the same waits as without late answers ({busy.during.length})"
    (plain.told [7, 9] && busy.during.length ≥ 11 && busy.during == plain.during))
  let door := runLate fonts [] (defers := false) (door := true)
  bad := bad + (← expect s!"no authentication service ({door.text})" (door.told Backend.AuthElsewhere.marks))
  bad := bad + (← expect "without them the host is never asked" (plain.last.fetches == 0 && busy.last.fetches > 0))
  let typed := runLate fonts answer (input := [150, 200, 250].map fun t => (t * milli, record 14 (label := "a")))
  bad := bad + (← expect s!"input goes on ({typed.text})" (typed.told [7, 8, 8, 8, 1042, 9]))
  -- A key at the same moment is served, and the wake-up is still there.
  let both := runLate fonts answer (input := [(300 * milli, record 14 (label := "a"))])
  bad := bad + (← expect s!"a key at the moment of the answer ({both.text})"
    ((both.told [7, 8, 1042, 9] || both.told [7, 1042, 8, 9]) && both.time 1042 == some (300 * milli) &&
      both.time 8 == some (300 * milli)))
  -- One wake-up for all of these.
  let many := runLate fonts [(200 * milli, 0, some 42), (200 * milli, 0, some 43), (200 * milli, 5000, some 44)]
  bad := bad + (← expect s!"a second answer and an unknown id are refused ({many.text})" (many.told [7, 1042, 9] 2))
  let behind := runLate fonts [(200 * milli, 5000, some 44), (200 * milli, 0, some 42)]
  bad := bad + (← expect s!"an answer behind a refused one is not delayed ({behind.text})"
    (behind.told [7, 1042, 9] 1 && behind.time 1042 == some (300 * milli)))
  let three := runLate fonts ([2, 0, 1].map fun k => (200 * milli, k, some k)) (questions := 3)
  bad := bad + (← expect s!"three answers in their order ({three.text})"
    (three.told [7, 7, 7, 1002, 1000, 1001, 9] && three.time 1001 == some (300 * milli)))
  -- The answer is there before the loop comes to its wait.
  let early := runLate fonts [(0, 0, some 42)]
  bad := bad + (← expect s!"an answer before the wait ({early.text})"
    (early.told [7, 1042, 9] && early.time 1042 == some (100 * milli)))
  let none' := runLate fonts [(200 * milli, 0, none)]
  bad := bad + (← expect s!"an acknowledgement has no message ({none'.text})" (none'.told [7, 9]))
  let after := runLate fonts [(5000 * milli, 0, some 42)]
  bad := bad + (← expect s!"an answer after the end is dropped ({after.text})" (after.told [7, 9]))
  return bad

/-! ## The mouse pointer -/

/-- What the stand-in does with a shape. -/
private inductive Mouse where
  | absent | obeys | refuses

/-- The records that are still to come, the picture of the layer, and what happened. -/
private structure Screenplay where
  input : List ByteArray
  layer : ByteArray := .empty
  log : Array String := #[]

private def pointing {μ ε ρ : Type} (host : Mouse) : Ops (StateM Screenplay) μ ε ρ μ :=
  let note := fun (a : String) => modify fun (d : Screenplay) => {d with log := d.log.push a}
  { now := pure epoch
    openWindow := fun _ _ _ => pure ()
    closeWindow := pure ()
    configure := fun _ => note "settings"
    next := fun _ => do
      match (← get).input with
      | [] => return none
      | b :: rest =>
        modify fun d => {d with input := rest}
        note s!"read {b[0]!}"
        return some b
    present := fun _ _ bytes => do note "frame"; modify fun d => {d with layer := bytes}
    readback := fun _ _ _ => return (← get).layer
    jobs := {
      effect := fun _ => pure none
      launch := fun run => pure (run ())
      check := fun t => pure (some t)
      cancel := fun _ => pure () }
    pointer := match host with
      | .absent => none
      | .obeys => some fun shape => do note s!"{repr shape}"; return true
      | .refuses => some fun shape => do note s!"{repr shape}"; return false }

/-- Two views below each other, a hand over the first. A key turns the hand into a cross. -/
private def shapes : Program Nat Nat Nat Nat where
  init := (0,[])
  scene n := Window "Client" (VStack (spacing := 0) do
    (View.Spacer ⟨.ofPx 32,.ofPx 16⟩ 0).pointer (if n == 0 then .pointer else .crosshair)
    View.Spacer ⟨.ofPx 32,.ofPx 16⟩ 0)
  subscriptions _ := [.activated fun _ _ => 1]
  update m n := (m+n,[])

private def mouse (tag : UInt32) (y : Int32) : ByteArray := record tag (8*64) (y*64)

private def played {σ μ ε ρ : Type} {lim : Limits} (cfg : Config μ lim) (ops : Ops (StateM Screenplay) μ ε ρ μ)
    (input : List ByteArray) (p : Program σ μ ε ρ) : Option (Stats × List String) := do
  let s ← (start (τ := μ) p cfg).toOption
  let mut s := s
  let mut desk : Screenplay := {input}
  for _ in [:300] do
    let (.ok r,next) := (perform ops s).run desk | none
    desk := next
    match r with
    | .inl stats => return (stats,desk.log.toList)
    | .inr n => s := n
  none

private def pointed (cfg : Config Nat lim) (host : Mouse) (input : List ByteArray) (p := shapes) :
    Option (Stats × List String) := played cfg (pointing host) (geometry :: input) p

/-- Enter over the hand, move within it, press a key, leave it, come back, and end. -/
private def tour : List ByteArray :=
  [mouse 8 4,mouse 10 5,mouse 10 6,record 14 (label := "a"),mouse 10 24,mouse 10 25,mouse 10 4,mouse 9 4,record 4]

private def shapeCalls (l : List String) : List String := l.filter (·.startsWith "LeanGtk.PointerShape")

private def cursors (cfg : Config Nat lim) : IO Nat := do
  -- Each move of the tour is to arrive.
  let cfg := {cfg with mergeInput := false}
  let name := fun (s : PointerShape) => s!"{repr s}"
  let some (stats,calls) := pointed cfg .obeys tour | return ← expect "pointer: a run" false
  let wanted := [.pointer,.crosshair,.arrow,.crosshair,.arrow].map name
  let a ← expect s!"pointer: one call for each change ({calls})" (shapeCalls calls == wanted && stats.refused == 0)
  -- The view with the cross has the same pixels, so its frame is not presented.
  let b ← expect s!"pointer: a new shape alone needs no frame ({stats.frames}, {stats.unchanged})"
    (stats.frames == 1 && stats.unchanged == 1)
  -- The cross comes with the view that has it, so after its frame, if there is one.
  let painted := {shapes with scene := fun n => Window "Client" (((View.Spacer ⟨.ofPx 32,.ofPx 32⟩ 0).background
    (.fixed (.ofRgb 9 9 (if n == 0 then 9 else 99)))).pointer (if n == 0 then .pointer else .crosshair))}
  let some (drawn,colours) := pointed cfg .obeys tour painted | return ← expect "pointer: a run with colours" false
  let i ← expect "pointer: after the frame that has the shape" (drawn.frames == 2 && drawn.unchanged == 0 &&
    ((colours.dropWhile (· != "frame")).drop 1 |>.dropWhile (· != "frame") |>.take 2 |> (· == ["frame",name .crosshair])))
  let some (no,refused) := pointed cfg .refuses tour | return ← expect "pointer: a run that is refused" false
  let c ← expect s!"pointer: refusals are counted, once for each change, and nothing else changes ({no.refused})"
    (refused == calls && no == stats.refuse (List.replicate 5 (.unsupported "AppKit mouse pointer")))
  let some (old,without) := pointed cfg .absent tour | return ← expect "pointer: a run without the call" false
  let d ← expect "pointer: a host without the call"
    (old == stats && without == calls.filter fun a => !(shapeCalls calls).contains a)
  let some (_,still) := pointed cfg .obeys [mouse 8 24,mouse 10 25,record 4]
    | return ← expect "pointer: a run over nothing" false
  let some (_,plain) := pointed cfg .obeys tour {program with init := (0,[])}
    | return ← expect "pointer: a run without shapes" false
  let e ← expect "pointer: a new window has the arrow, and a program without shapes makes no call"
    (shapeCalls still == [] && shapeCalls plain == [])
  -- Minimized: the arrow, which the loss of the pointer brings, waits until the window is shown again.
  let some (_,away) := pointed cfg .obeys [mouse 8 4,record 6,record 7,record 5,mouse 8 4,record 4]
    | return ← expect "pointer: a run of a minimized window" false
  let f ← expect s!"pointer: nothing while the window is minimized ({away})"
    (away.filter (fun a => a.startsWith "read" || a.startsWith "LeanGtk") ==
      ["read 1","read 8",name .pointer,"read 6","read 7","read 5",name .arrow,"read 8",name .pointer,"read 4"])
  let all : List PointerShape := [.arrow,.pointer,.text,.crosshair,.move,.wait,.help,.horizontal,.vertical,
    .northWest,.northEast,.southWest,.southEast]
  -- The order of `lgtkCursor` in `c/macos/lgtk_pointer.inc`.
  let g ← expect "pointer: the numbers of the shim"
    (all.map LeanGtk.Mac.Pointer.number == (List.range LeanGtk.Mac.Pointer.count).map (·.toUInt32))
  let h ← expect "pointer: the records about a minimized window"
    ([(false,some (record 6)),(true,some (record 5)),(true,some (record 7)),(true,none),(false,none),
      (true,some .empty)].map (fun x => LeanGtk.Mac.Pointer.awayAfter x.1 x.2) ==
      [true,false,true,true,false,true])
  return a+b+c+d+e+f+g+h+i

/-! ## The pinch -/

private def pinch (code : UInt32) (x : Int32) (change : Int32 := 0) (y : Int32 := 8) : ByteArray :=
  let w := (Bytes.Writer.empty 128).u32le 22 |>.u32le code |>.zeros 8 |>.i32le (x*64) |>.i32le (y*64)
  (w.i32le change |>.zeros 100).bytes

/-- What a view hears, as one number. -/
private def told (view : Nat) (phase : MagnifyPhase) (x : Int) (change : Int := 0) : Nat :=
  let p := match phase with | .began => 0 | .changed => 1 | .ended => 2 | .cancelled => 3
  ((view*4+p)*1000+(x+100).toNat)*200000+(change+100000).toNat

/-- Two views beside each other, 16 wide. Each message is an effect, so the log has it. -/
private def pair : Program Nat Nat Nat Nat where
  init := (0,[])
  scene _ :=
    let side := fun (view : Nat) => (View.Spacer ⟨.ofPx 16,.ofPx 32⟩ 0).onMagnify fun e =>
      told view e.phase (e.position.x.units / 64) e.change
    Window "Pinch" (HStack (spacing := 0) do side 1; side 2)
  update m n := (n,[.app m])

/-- The number of refused records, and what the program heard. -/
private def fingers (cfg : Config Nat lim) (input : List ByteArray) : Option (Nat × List String) := do
  let ops : Ops (StateM Screenplay) Nat Nat Nat Nat := pointing .absent
  let ops := {ops with jobs := {ops.jobs with
    effect := fun e => do modify fun d => {d with log := d.log.push s!"told {e}"}; return none}}
  let (stats,log) ← played cfg ops (geometry :: input) pair
  return (stats.refused,log.filter (·.startsWith "told"))

/-- The zoom of the document viewer in percent, which stands in the title here, during a pinch at `x`. -/
private def zooms (face : Face .default) (x : Int32) : Option (List String) := do
  let size : Size := ⟨640,480⟩
  let p ← (PdfShell.program (.single face) size (mac := true)).toOption
  let zoom := fun (m : PdfShell.Model) => s!"{(m.canvas.layout.zoom * 100).floor}"
  let p := {p with scene := fun m => Window (zoom m) (PdfShell.view (.single face) m)}
  let title := fun (t : String) => modify fun (d : Screenplay) => {d with log := d.log.push s!"title {t}"}
  let ops := {pointing .absent with openWindow := fun _ _ t => title t,configure := fun s => title s.title}
  -- Each change of the pinch is to arrive.
  let cfg : Config PdfShell.Msg .default :=
    {backend := {fonts := .single face,controlMotion := false},size,mergeInput := false}
  let (_,log) ← played cfg ops
    [record 1 (640*64) (480*64) 64,pinch 1 x 0 200,pinch 4 x 32768 200,pinch 4 x 32768 200,pinch 8 x 0 200,record 4] p
  return log.filter (·.startsWith "title")

private def pinches (cfg : Config Nat lim) (face : Face .default) : IO Nat := do
  let run := fun (what : String) (input : List ByteArray) (refused : Nat) (want : List Nat) => do
    let got := fingers cfg input
    expect s!"pinch: {what} ({repr got})" (got == some (refused,want.map (s!"told {·}")))
  let a ← run "a whole gesture belongs to the view where it began, and the next one to the other"
    [pinch 32 4,pinch 1 4,pinch 4 28 6554,pinch 4 40 (-9),pinch 8 28,pinch 1 20 5,pinch 8 21,record 4] 0
    [told 1 .began 4,told 1 .changed 28 6554,told 1 .changed 40 (-9),told 1 .ended 28,
      told 2 .began 4 5,told 2 .ended 5]
  let b ← run "minimizing cuts it once, and its rest is dropped"
    [pinch 1 4,pinch 4 5 7,record 6,pinch 4 5 7,pinch 8 5,record 5,pinch 1 4,pinch 8 4,record 4] 0
    [told 1 .began 4,told 1 .changed 5 7,told 1 .cancelled 5,told 1 .began 4,told 1 .ended 4]
  let c ← run "the loss of the keyboard cuts it once" [pinch 1 20,record 3,record 6,pinch 8 20,record 4] 0
    [told 2 .began 4,told 2 .cancelled 4]
  let d ← run "the shim's cancellation at full screen counts only for an open gesture"
    [pinch 16 4,pinch 1 4,pinch 16 4,pinch 16 4,pinch 8 4,record 4] 0 [told 1 .began 4,told 1 .cancelled 4]
  let e ← run "one record can begin and end it, and a doubled beginning is repaired"
    [pinch 9 4 655,pinch 1 4,pinch 1 20,pinch 8 20,record 4] 0
    [told 1 .began 4 655,told 1 .ended 4,told 1 .began 4,told 1 .cancelled 4,told 2 .began 4,told 2 .ended 4]
  let f ← run "a bad record is counted, and the gesture goes on"
    [pinch 1 4,(pinch 4 4).set! 127 1,pinch 4 4 3,pinch 8 4,record 4] 1
    [told 1 .began 4,told 1 .changed 4 3,told 1 .ended 4]
  let over := zooms face 400
  let g ← expect s!"pinch: the document viewer zooms over its page, by 3/2 each time ({over})"
    (over == some ["title 67","title 101","title 151"])
  let beside := zooms face 40
  let h ← expect s!"pinch: and not over its thumbnails ({beside})" (beside == some ["title 67"])
  return a+b+c+d+e+f+g+h

/-! ## Publications that change no pixel (docs/macos-frames-plan.md §5.2) -/

private def mark : Image := Image.ofFn 40 20 fun _ _ => .ofRgb 42 53 65

/-- The program of docs/macos-frames-plan.md §10.1. Model: the offset of the page, and how many answers came for
something out of view. The message `some d` moves the page, and `none` is such an answer. -/
private def pages : Program (Int × Nat) (Option Int) Nat (Option Int) where
  init := ((0,0),[])
  scene m := Window "Viewer" (.emit {
    kind := .custom "Page"
    props := {minimum := ⟨Len.ofPx 32,Len.ofPx 32⟩,clipped := true
              draw := some fun _ _ _ => .transform ⟨1,0,0,1,0,((m.1 % 200 : Int) : Rat)⟩ (.image mark .nearest)}})
  update msg m := (match msg with
    | some d => (m.1+d,m.2)
    | none => (m.1,m.2+1),[])

/-- A run on a host that keeps the layer: its end, and what it was asked for beside records. -/
private def shown {σ μ ε : Type} (fonts : LayoutFonts lim) (input : List ByteArray) (p : Program σ μ ε μ)
    (checkFrames : Bool := true) : Option (Stats × List String) := do
  let title := fun (t : String) => modify fun (d : Screenplay) => {d with log := d.log.push s!"title {t}"}
  let ops := {pointing .absent with configure := fun s => title s.title}
  -- The moves only make time for the answers, so each is to arrive.
  let cfg : Config μ lim :=
    {backend := {fonts,controlMotion := false},size := ⟨32,32⟩,checkFrames,mergeInput := false}
  let (stats,log) ← played cfg ops (geometry :: input) p
  return (stats,log)

/-- Frames all the time and a timer without delay, for 100 ms. With `still` no message changes the picture. At the
end the effects tell how many frames and timers there were. -/
private def ticking (still : Bool) : Program (Nat × Nat) Note Nat Nat where
  init := ((0,0),[.after (100*milli) .fin,.after 0 .ask])
  scene m := Window "Ticks" (Text (if still then "still" else s!"{m.1} {m.2}"))
  update msg m := match msg with
    | .frame => ((m.1+1,m.2),[])
    | .ask => ((m.1,m.2+1),if m.2 < 49 then [.after 0 .ask] else [])
    | .fin => (m,[.app (1000+m.1),.app (2000+m.2),.quit])
    | _ => (m,[])
  subscriptions _ := [.frames fun _ => .frame]

private def runTicks (fonts : LayoutFonts lim) (still : Bool) : Ran := Id.run do
  let ops := later
  let cfg : Config Note lim := {backend := {fonts,controlMotion := false},size := ⟨32,32⟩}
  let mut last : Later := {input := [(epoch,geometry)]}
  let .ok s := (start (ticking still) cfg : Result (State (Nat × Nat) Note Nat Nat Nat lim))
    | return ⟨.error "start",last⟩
  let mut s := s
  for _ in [:20000] do
    match (perform ops s).run last with
    | .error e w => return ⟨.error e,w⟩
    | .ok (.error e) w => return ⟨.error (toString e),w⟩
    | .ok (.ok (.inl stats)) w => return ⟨.ok stats,w⟩
    | .ok (.ok (.inr next)) w => s := next; last := w
  return ⟨.error "no end",last⟩

private def Ran.counts (r : Ran) : Nat × Nat := match r.result with
  | .ok s => (s.frames,s.unchanged)
  | .error _ => (0,0)

/-- The effects of the end and their time, with the ticks and the 50 timers. -/
private def Ran.ends (r : Ran) : List (Nat × Nat) := r.last.effects.map fun (e,t) => (e,(t-epoch)/milli)

/-- Both had the same ticks, timers and waits, and ended alike. Only the pictures of `moving` were shown. -/
private def goesOn (still moving : Ran) : Bool :=
  let ends := still.ends
  let (first,rest) := still.counts
  let (all,none_) := moving.counts
  ends.length == 2 && ends == moving.ends && ends.contains (2050,100) &&
    ends.all (fun x => decide (1005 ≤ x.1) && x.2 == 100) && still.last.waits == moving.last.waits &&
    first == 1 && decide (55 ≤ rest) && all == rest+1 && none_ == 0

private def unchanged (fonts : LayoutFonts lim) : IO Nat := do
  let answer := (do
    let cfg : LeanGtk.Mac.Backend.Config (Option Int) lim := {fonts,controlMotion := false}
    let (s,o) ← (LeanGtk.Mac.Backend.start pages cfg geometry).toOption
    guard (o.uploaded == 1 && !decide s.damage.IsEmpty)
    let (t,o) ← (s.deliver none).toOption
    -- The backend hands the frame over and says itself that nothing changed.
    guard (t.runtime.model == (0,1) && o.uploaded == 1 && decide t.damage.IsEmpty)
    let (u,o) ← (t.deliver (some 3)).toOption
    guard (u.runtime.model == (3,1) && o.uploaded == 1 && !decide u.damage.IsEmpty) : Option Unit)
  let a ← expect "unchanged: the backend says that the damage is empty" answer.isSome
  let frames := fun (l : List String) => (l.filter (· == "frame")).length
  -- Between two records one answer is taken.
  let busy := record 2 :: List.replicate 8 (mouse 10 4) ++ [record 4]
  let once := shown fonts busy {pages with init := (pages.init.1,[.task ⟨fun _ => none⟩])}
  let b ← expect s!"unchanged: an answer for something out of view is not presented ({repr once})"
    (once.any fun (stats,log) => stats == {frames := 1,checked := 1,unchanged := 1} && frames log == 1)
  -- Every event of the window is such an answer: the focus, a resize, and the loss of the focus. The last ends.
  let resized := shown fonts [record 2,record 1 2560 2048 128,record 3,record 4] {pages with
    subscriptions := fun _ => [.windowEvents fun e => if e matches .closeRequested then some 0 else none]
    update := fun msg m => if msg.isSome then (m,[.quit]) else pages.update msg m}
  let c ← expect s!"unchanged: the same message with a resize is presented ({repr resized})"
    (resized.any fun (stats,log) => stats == {frames := 2,checked := 2,unchanged := 2} &&
      log.filter (!·.startsWith "title") == ["read 1","frame","read 2","read 1","frame","read 3","read 4"])
  let still := runTicks fonts true
  let moving := runTicks fonts false
  let d ← expect s!"unchanged: frames and timers go on ({still.text}, {still.counts} and {moving.counts})"
    (goesOn still moving)
  -- Four messages, of which two move the page.
  let mixed := {pages with init := (pages.init.1,[none,some 3,none,some 4].map fun m => .task ⟨fun _ => m⟩)}
  let e ← expect "unchanged: every frame that is shown is compared, and no other"
    ((shown fonts busy mixed).any fun (stats,log) => stats == {frames := 3,checked := 3,unchanged := 2} &&
      frames log == 3)
  let f ← expect "unchanged: without the comparison the same frames are shown"
    ((shown fonts busy mixed (checkFrames := false)).any fun (stats,log) =>
      stats == {frames := 3,checked := 0,unchanged := 2} && frames log == 3)
  let named := {pages with
    init := (pages.init.1,[.task ⟨fun _ => none⟩])
    scene := fun m => {pages.scene m with title := s!"{m.2} answers"}}
  let titles := shown fonts busy named
  let g ← expect s!"unchanged: a new title reaches the window all the same ({repr titles})"
    (titles.any fun (stats,log) => stats == {frames := 1,checked := 1,unchanged := 1} &&
      log.filter (!·.startsWith "read") == ["frame","title 1 answers"])
  return a+b+c+d+e+f+g

/-! ## Input that waits (docs/macos-frames-plan.md §5.4) -/

/-- A scroll by so many 1/64 points, as AppKit counts them. -/
private def scroll (dy : Int32) (precise : UInt32 := 1) : ByteArray :=
  let w := (Bytes.Writer.empty 128).u32le 13 |>.zeros 12 |>.i32le (8*64) |>.i32le (8*64) |>.i32le 0 |>.i32le dy
  (w.u32le 0 |>.u32le precise |>.u32le 2 |>.zeros 84).bytes

/-- A page that a scroll moves and that can be dragged. The model is the sum of the scrolls. Each message is told,
so the log has it. -/
private def reader : Program Int (Int × String) String (Int × String) where
  init := (0,[])
  scene offset := Window "Reader" (.emit {
    kind := .custom "Page"
    props := {minimum := ⟨Len.ofPx 32,Len.ofPx 32⟩,clipped := true
              draw := some fun _ _ _ => .transform ⟨1,0,0,1,0,((offset % 200 : Int) : Rat)⟩ (.image mark .nearest)}
    handlers := {
      onAdjust := some fun
        | .wheel d => some (d.y.units / 64,s!"scroll {d.y.units / 64}")
        | _ => none
      drag := some {
        changed := fun p => (0,s!"drag {p.y.units / 64}")
        ended := some fun p => (0,s!"drop {p.y.units / 64}")
        minimumDistance := 0}}})
  update msg offset := (offset+msg.1,[.app msg.2])

/-- A host that notes what it is asked: waits, looks with 0 ms, and frames. -/
private def noting {μ ρ : Type} : Ops (StateM Screenplay) μ String ρ μ :=
  let note := fun (a : String) => modify fun (d : Screenplay) => {d with log := d.log.push a}
  let ops : Ops (StateM Screenplay) μ String ρ μ := pointing .absent
  {ops with
    next := fun ms => modifyGet fun d =>
      let what := if ms == 0 then "look" else "wait"
      match d.input with
      | [] => (none,{d with log := d.log.push s!"{what}: none"})
      | b :: rest => (some b,{d with input := rest,log := d.log.push s!"{what}: {b[0]!}"})
    dragAnswer := some fun takes => note s!"answer {takes}"
    jobs := {ops.jobs with effect := fun e => do note e; return none}}

private def reads {σ μ ρ : Type} {lim : Limits} (fonts : LayoutFonts lim) (merge : Bool) (input : List ByteArray)
    (p : Program σ μ String ρ) : Option (Stats × List String) := do
  let cfg : Config μ lim := {backend := {fonts,controlMotion := false},size := ⟨32,32⟩,mergeInput := merge}
  let s ← (start (τ := μ) p cfg).toOption
  let mut s := s
  let mut desk : Screenplay := {input := geometry :: input}
  for _ in [:1000] do
    let (.ok r,next) := (perform noting s).run desk | none
    desk := next
    match r with
    | .inl stats => return (stats,desk.log.toList)
    | .inr n => s := n
  none

/-- What the program was told. -/
private def heard (l : List String) : List String := l.filter fun a => a.startsWith "scroll" || a.startsWith "dr"

/-- One secure view over the whole window. Every press that it accepts is the effect 8. -/
private def guarded : Program Nat Note Nat Nat where
  init := (0,[.after (3000*milli) .fin])
  scene _ := Window "Secure" (.emit {
    kind := .custom "Key"
    props := {minimum := ⟨Len.ofPx 32,Len.ofPx 32⟩}
    handlers := {onTap := some .input}})
  update msg n := match msg with
    | .input => (n,[.app 8])
    | .fin => (n,[.quit])
    | _ => (n,[])

/-- When the secure view was pressed with success, in ms. -/
private def pressedIn (p : Program Nat Note Nat Nat) (fonts : LayoutFonts lim) (merge : Bool)
    (input : List (Nat × ByteArray)) : Option (List Nat × Stats) := do
  let cfg : Config Note lim := {
    backend := {fonts,controlMotion := false,host := {routing := {secure := fun id => id.kind == .custom "Key"}}}
    size := ⟨32,32⟩,mergeInput := merge}
  let s : State Nat Note Nat Nat Nat lim ← (start p cfg).toOption
  let mut s := s
  let mut last : Later := {input := (epoch,geometry) :: input.map fun (t,b) => (epoch+t*milli,b)}
  for _ in [:1000] do
    match (perform (later (defers := false)) s).run last with
    | .ok (.ok (.inl stats)) w => return (w.effects.map fun e => (e.2-epoch)/milli,stats)
    | .ok (.ok (.inr next)) w => s := next; last := w
    | _ => none
  none

private def presses (fonts : LayoutFonts lim) (merge : Bool) (input : List (Nat × ByteArray)) :
    Option (List Nat × Nat) :=
  (pressedIn guarded fonts merge input).map fun (times,stats) => (times,stats.merged)

/-! ### A press that waited (docs/publications.md §4; `Spec.mac_made`, `Spec.native_press_made`) -/

/-- What the user does, with the times of the events. -/
private inductive Act where
  /-- The pointer goes to this place. -/
  | move (y : Int32)
  /-- The pointer leaves. -/
  | leave
  /-- The pointer comes in. -/
  | enter
  /-- A click. -/
  | click

private def Act.records (stamp : Option UInt32) : Act → List ByteArray
  | .move y => [record 10 (8*64) (y*64) (stamp := stamp)]
  | .leave => [record 9 (8*64) (9*64) (stamp := stamp)]
  | .enter => [record 8 (8*64) (9*64) (stamp := stamp)]
  | .click => [record 11 (8*64) (9*64) (stamp := stamp),record 12 (8*64) (9*64) (stamp := stamp)]

/-- `(read, made, act)`: our clock and the one of AppKit. Each refusal stands beside a script that differs in one
number and succeeds. The refusals fail if `State.receiver` does not ask `State.late`, and the ones around a wrap
fail if the stamps are compared as plain numbers. -/
private def latePress (fonts : LayoutFonts lim) : IO Nat := do
  let run := fun (script : List (Nat × Option UInt32 × Act)) =>
    presses fonts false (script.flatMap fun (t,stamp,act) => (act.records stamp).map fun b => (t,b))
  let expect := fun what script count => do
    let got := run script
    Tests.expect s!"secure: {what} ({repr got})" (got.map (·.1.length) == some count)
  let mut bad := 0
  -- `origin` is what the clock of AppKit shows when ours shows 0.
  let after := fun (origin : UInt32) (read made : Nat) =>
    [(100,some (origin+100),Act.enter),(100,some (origin+100),.move 9),(read,some (origin+made.toUInt32),.click)]
  for origin in [0,5000,0xffffff00,0x7fffff00] do
    bad := bad + (← expect s!"{origin}: made after 10 ms, read after 600" (after origin 700 110) 0)
    bad := bad + (← expect s!"{origin}: made one ms too early" (after origin 700 599) 0)
    bad := bad + (← expect s!"{origin}: made after the rest, read later" (after origin 750 600) 1)
    bad := bad + (← expect s!"{origin}: read at once" (after origin 700 700) 1)
  -- The old rule stays: a stamp from the future does not help.
  bad := bad + (← expect "read too early with a late stamp" (after 0 599 5000) 0)
  bad := bad + (← expect "read in time with a late stamp" (after 0 600 5000) 1)
  -- The refused press is over. The same user presses again after a new rest.
  bad := bad + (← expect "a new press" (after 0 700 110 ++ [(1201,some 1201,.click)]) 1)
  bad := bad + (← expect "a new press that is too early" (after 0 700 110 ++ [(1199,some 1199,.click)]) 0)
  -- An arrival starts the rest anew.
  let arrival := fun made =>
    [(100,some 100,Act.enter),(100,some 100,.move 9),(200,some 200,.leave),(300,some 300,.enter),(900,some made,.click)]
  bad := bad + (← expect "after an arrival, made early" (arrival 799) 0)
  bad := bad + (← expect "after an arrival, made late" (arrival 800) 1)
  -- Without a stamp there is only the time of the reading. A stamp of 0 is a stamp.
  let none' := fun read => [(100,some 100,Act.enter),(read,none,.click)]
  bad := bad + (← expect "a press without a stamp, read late" (none' 600) 1)
  bad := bad + (← expect "a press without a stamp, read early" (none' 599) 0)
  bad := bad + (← expect "a press with the stamp 0" [(100,some 100,.enter),(600,some 0,.click)] 0)
  bad := bad + (← expect "the same press with a prompt stamp" [(100,some 100,.enter),(600,some 600,.click)] 1)
  bad := bad + (← expect "no stamp before the press" [(100,none,.enter),(600,some 7,.click)] 1)
  -- A clock that stands still keeps the old rule, once it is clear that it does.
  let still := fun n => (100,some 7,Act.enter) ::
    (List.range n).map (fun i => (101+i,some 7,Act.move (if i%2 == 0 then 9 else 10))) ++ [(1000,some 7,.click)]
  bad := bad + (← expect "a clock that stands still" (still 64) 1)
  bad := bad + (← expect "a clock that only seems to" (still 8) 0)
  return bad

/-- After 300 ms the secure view is another one that looks the same. Without `other` it is the same one. -/
private def lookalike (other : Bool) : Program Nat Note Nat Nat := {guarded with
  init := (0,[.after (300*milli) .ask,.after (3000*milli) .fin])
  scene := fun n => {guarded.scene n with content := (guarded.scene n).content.id (if other then n else 0)}
  update := fun msg n => match msg with
    | .ask => (n+1,[])
    | _ => guarded.update msg n}

/-- The new tree is published and nothing is presented, because no pixel differs. The rest starts again all
the same (docs/publications.md §8). -/
private def lookalikes (fonts : LayoutFonts lim) : IO Nat := do
  let press := fun (t : Nat) => [(t,mouse 11 9),(t,mouse 12 9)]
  let run := fun other at_ => (pressedIn (lookalike other) fonts true ((0,mouse 8 8) :: press at_)).map
    fun (times,stats) => (times,stats.frames,decide (stats.unchanged > 0))
  let others := [500,799,800].map (run true)
  let same := [499,500].map (run false)
  expect s!"a secure view that is replaced by one with the same picture ({repr others}, {repr same})"
    (others == [some ([],1,true),some ([],1,true),some ([800],1,true)] &&
      same == [some ([],1,true),some ([500],1,true)])

/-- The window gives a move, and every call after it fails. -/
private def failing (fonts : LayoutFonts lim) (merge : Bool) : Option (String × Nat) := do
  let cfg : Config Note lim := {backend := {fonts,controlMotion := false},size := ⟨32,32⟩,mergeInput := merge}
  let s : State Nat Note Nat Nat Nat lim ← (start (asker 0 false) cfg).toOption
  let next : UInt32 → L (Option ByteArray) := fun _ => do
    match (← get).input with
    | [] => throw "a fault of the window"
    | (_,b) :: rest =>
      modify fun s => {s with input := rest}
      return some b
  let ops := {later (defers := false) with next}
  let mut s := s
  let mut last : Later := {input := [(epoch,geometry),(epoch,mouse 8 8),(epoch,mouse 10 9)]}
  for turns in [:100] do
    match (perform ops s).run last with
    | .ok (.ok (.inr next)) w => s := next; last := w
    | .error e _ => return (e,turns)
    | _ => none
  none

private def waiting (fonts : LayoutFonts lim) : IO Nat := do
  let five := [mouse 8 8] ++ List.replicate 5 (scroll (-192)) ++ [record 4]
  -- The arrival of the pointer publishes too, but changes no pixel.
  let one := reads fonts true five reader
  let a ← expect s!"waiting: five scrolls are one frame ({repr one})"
    (one.any fun (stats,log) => stats == {frames := 2,merged := 4,unchanged := 1} && log == ["wait: 1","frame","wait: 8",
      "wait: 13","look: 13","look: 13","look: 13","look: 13","look: 4","frame","scroll 15"])
  let each := reads fonts false five reader
  let b ← expect s!"waiting: without merging they are five, and nobody looks ahead ({repr each})"
    (each.any fun (stats,log) => stats == {frames := 6,unchanged := 1} && heard log == List.replicate 5 "scroll 3" &&
      !log.any (·.startsWith "look"))
  let clicks := reads fonts true ([mouse 8 8] ++ List.replicate 3 (scroll (-192) 0) ++ [record 4]) reader
  let c ← expect s!"waiting: clicks of a wheel come one by one ({repr clicks})"
    (clicks.any fun (stats,log) => stats == {frames := 4,unchanged := 1} && heard log == List.replicate 3 "scroll 3")
  let back := reads fonts true ([mouse 8 8] ++ [-192,-192,64,64,-192].map (scroll ·) ++ [record 4]) reader
  let d ← expect s!"waiting: a change of direction stays ({repr back})"
    (back.any fun (stats,log) => stats.merged == 2 && heard log == ["scroll 6","scroll -2","scroll 3"])
  -- Moves without a button, a press, moves with it, a release, moves.
  let drag := [mouse 8 4] ++ [5,6].map (mouse 10) ++ [mouse 11 6] ++ [8,10,12].map (mouse 10) ++ [mouse 12 12] ++
    [13,14].map (mouse 10) ++ [record 4]
  let dragged := reads fonts true drag reader
  let e ← expect s!"waiting: a press and a release between moves keep their places ({repr dragged})"
    (dragged.any fun (stats,log) => stats.merged == 4 && (heard log).getLast? == some "drop 6" &&
      (heard log).filter (· != "drag 0") == ["drag 6","drop 6"])
  let all := reads fonts false drag reader
  let f ← expect s!"waiting: without merging every place of a drag arrives ({repr all})"
    (all.any fun (stats,log) => stats.merged == 0 &&
      (heard log).filter (· != "drag 0") == ["drag 2","drag 4","drag 6","drop 6"])
  let few := {lim with eventQueue := 4}
  let g ← match Face.parse few (← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf") with
    | .error _ => expect "waiting: a font" false
    | .ok face =>
      let ten := reads (.single face) true ([mouse 8 8] ++ List.replicate 10 (scroll (-64)) ++ [record 4]) reader
      expect s!"waiting: no more than the limit of the queue are one ({repr ten})"
        (ten.any fun (stats,log) => stats.merged == 7 && heard log == ["scroll 4","scroll 4","scroll 2"])
  -- What a record says besides input is looked at in its turn, also when it was read ahead.
  let over := LeanGtk.Mac.Files.Notice.over ⟨.ofPx 4,.ofPx 4⟩
  let files := reads fonts true [mouse 8 4,mouse 10 5,mouse 10 6,over.record,mouse 10 7,record 4] reader
  let h ← expect s!"waiting: files over the window, read ahead, get one answer ({repr files})"
    (files.any fun (stats,log) => stats.refused == 0 && log == ["wait: 1","frame","wait: 8","wait: 10","look: 10",
      "look: 21","answer false","wait: 10","look: 4"])
  let screen := reads fonts true [mouse 8 4,mouse 10 5,mouse 10 6,LeanGtk.Mac.Service.fullScreenRecord true,
      mouse 10 7,LeanGtk.Mac.Service.fullScreenRecord false,record 4]
    ({
      init := (0,[])
      scene := fun _ => Window "Screen" (Text "a")
      update := fun on n => (n,[.app s!"{on}"])
      subscriptions := fun _ => [.fullScreen id]} : Program Nat Bool String Nat)
  let i ← expect s!"waiting: reports about full screen, read ahead, are told ({repr screen})"
    (screen.any fun (stats,log) => stats.merged == 1 && log.filter (fun a => a == "true" || a == "false") ==
      ["true","false"])
  let some (_,away) := pointed {backend := {fonts,controlMotion := false},size := ⟨32,32⟩} .obeys
      [mouse 8 4,mouse 10 5,mouse 10 6,record 6,record 7,record 5,mouse 8 4,record 4]
    | return ← expect "waiting: a run of a minimized window" false
  let hand := s!"{repr PointerShape.pointer}"
  let j ← expect s!"waiting: that the window is minimized, read ahead, is noted ({away})"
    (away.filter (fun a => a.startsWith "read" || a.startsWith "LeanGtk") == ["read 1","read 8",hand,"read 10",
      "read 10","read 6","read 7","read 5",s!"{repr PointerShape.arrow}","read 8",hand,"read 4"])
  let k ← types fonts "texts behind moves" [.event (mouse 10 60),.event (mouse 10 61),.text .commit "a",
    .event (mouse 10 62),.broken .empty,.event (mouse 10 63),.event (mouse 10 64),.text .commit "b"]
    ["editor 1 with a caret","name a","name ab","editor 0"] 1
  -- The answer comes at the moment of the move, and the look for more input takes the wake-up.
  let late := runLate fonts [(200*milli,0,some 42)] (input := [(300*milli,mouse 10 5),(300*milli,mouse 10 6)])
  let l ← expect s!"waiting: a late answer whose wake-up a look took ({late.text})"
    (late.told [7,1042,9] && late.time 1042 == some (300*milli) && late.last.waits.contains (epoch+300*milli,0))
  -- The pointer rests on the secure view from the start on. Its delay is 500 ms.
  let press := fun (t : Nat) => [(t,mouse 11 9),(t,mouse 12 9)]
  let onto := [(0,mouse 8 8)] ++ [7,8,9].map (fun y => (1000,mouse 10 y)) ++ press 1000 ++ press 1499 ++ press 1500
  let secure := presses fonts true onto
  let m ← expect s!"waiting: after merged moves a secure view waits for its delay again ({repr secure})"
    (secure == some ([1500],2))
  let open_ := presses fonts false onto
  let n ← expect s!"waiting: and does not without them ({repr open_})" (open_ == some ([1000,1499,1500],0))
  let single := presses fonts true ([(0,mouse 8 8),(1000,mouse 10 9)] ++ press 1000)
  let o ← expect s!"waiting: one move is not a merged one ({repr single})" (single == some ([1000],0))
  -- Three moves in one wait are one with a skip, so the rest counts from them. The same moves one by one are not.
  let moved := fun merge at_ => presses fonts merge ([(0,mouse 8 8)] ++ [7,8,9].map (fun y => (400,mouse 10 y)) ++ press at_)
  let skips := [500,899,900].map (moved true)
  let whole := moved false 500
  let r ← expect s!"waiting: the rest counts from the merged move ({repr skips}, {repr whole})"
    (skips == [some ([],2),some ([],2),some ([900],2)] && whole == some ([500],0))
  -- A publication at another scale starts the rest anew, and one at the same scale does not.
  let resized := fun scale at_ => presses fonts true ([(0,mouse 8 8),(400,record 1 2560 2560 scale)] ++ press at_)
  let same := resized 64 500
  let dense := [500,899,900].map (resized 128)
  let u ← expect s!"waiting: a new scale starts the rest anew ({repr same}, {repr dense})"
    (same == some ([500],0) && dense == [some ([],0),some ([],0),some ([900],0)])
  -- An error of a look ends the run, as that of the next wait would. The move is not delivered then.
  let faults := [true,false].map (failing fonts)
  let q ← expect s!"waiting: an error while a record is in hand ends the run ({repr faults})"
    (match faults with
      | [some (x,i),some (y,j)] => x == "a fault of the window" && y == x && decide (i < j)
      | _ => false)
  -- The first message ends the program, and the key that was read ahead goes with the window.
  let ending := reads fonts true [mouse 8 8,scroll (-64),scroll (-64),record 14 (label := "a"),record 4]
    {reader with update := fun msg n => (n+msg.1,[.app msg.2,.quit]),subscriptions := fun _ =>
      [.activated fun _ _ => (0,"drag of a key")]}
  let t ← expect s!"waiting: a record that was read ahead goes with the window ({repr ending})"
    (ending.any fun (stats,log) => stats.code == 0 && stats.refused == 0 && heard log == ["scroll 2"] &&
      log.contains "look: 14")
  return a+b+c+d+e+f+g+h+i+j+k+l+m+n+o+q+r+t+u

/-! ## Service records, byte by byte (docs/readers-mac.md)

Written by hand: 32 words, or 128 bytes, of which most must be zero. -/

/-- A record with these first words. -/
private def words (xs : List Nat) : ByteArray :=
  xs.foldl (fun b x => b ++ Tests.Fuzz.Common.put false 4 x) .empty ++ Tests.Fuzz.Common.fill (128 - 4*xs.length) 0

/-- The record with another value in the byte at `i`. -/
private def with_ (b : ByteArray) (i : Nat) (x : UInt8) : ByteArray :=
  b.extract 0 i ++ ⟨#[x]⟩ ++ b.extract (i+1) b.size

private def says {α : Type} : Result α → Option Error
  | .ok _ => none
  | .error e => some e

private def shim (place : Nat) (text : String) : Option Error := some (.malformed "AppKit" place text)

/-- The size of a word. A constant, so that it is made once and not at each call. -/
@[noinline] private def wordSize : Nat := 2^32

/-- The records that get another answer than they should, by the decoder. -/
private def serviceBytes (choice : Nat) : List String := Id.run do
  let decode := LeanGtk.Mac.Service.decode lim
  let menu := words [17,3,1,choice,1]
  let look := words [18,5,96]
  let full := words [19,1]
  let about := words [23]
  let mut tests : List (String × ByteArray × Option Error) := []
  for (name,b) in [("menu",menu),("appearance",look),("full screen",full),("About",about)] do
    tests := (name,b,none) :: tests
    for n in [:128] do tests := (s!"{name}, {n} bytes",b.extract 0 n,shim 0 "expected one event") :: tests
    for more in [ByteArray.mk #[0],b] do
      tests := (s!"{name} and {more.size} bytes",b ++ more,shim 0 "expected one event") :: tests
  for i in [16:128] do
    for x in [1,0x80,0xff] do
      tests := (s!"appearance, byte {i} is {x}",with_ look i x,shim 16 "reserved service bytes") :: tests
      if i > 16 then
        tests := (s!"menu, byte {i} is {x}",with_ menu i x,
          if i < 20 then shim 16 "unknown cause of a menu choice" else shim 20 "reserved bytes of a menu choice") :: tests
  for i in [4:128] do
    tests := (s!"About, byte {i}",with_ about i 1,shim 4 "reserved bytes of About") :: tests
    if i > 4 then tests := (s!"full screen, byte {i}",with_ full i 1,shim 4 "invalid full screen report") :: tests
  for x in [2,3,0x100,0xffffffff] do
    tests := (s!"full screen {x}",words [19,x],shim 4 "invalid full screen report") :: tests
  -- Three bits, and a scale of 1 to 512 in 64ths.
  for bits in [:8] do tests := (s!"bits {bits}",words [18,bits,64],none) :: tests
  for k in [3:32] do tests := (s!"bit {k}",words [18,2^k,64],shim 4 "invalid appearance") :: tests
  for (scale,ok) in [(0,false),(1,true),(512,true),(513,false),(0x10040,false),(0xffffffff,false)] do
    tests := (s!"scale {scale}",words [18,0,scale],if ok then none else shim 4 "invalid appearance") :: tests
  for i in [12:16] do tests := (s!"appearance, byte {i}",with_ look i 1,shim 4 "invalid appearance") :: tests
  -- A choice has a row and a menu, and its cause is 0, 1 or 2.
  for (what,xs,want) in [("no row",[17,0,1,0,1],shim 4 "invalid menu address"),
      ("no menu",[17,1,0,0,1],shim 4 "invalid menu address"),("only the high half",[17,1,0,1,1],none),
      ("no cause known",[17,1,1,0,0],none),("a key",[17,1,1,0,2],none),
      ("cause 3",[17,1,1,0,3],shim 16 "unknown cause of a menu choice"),
      ("cause 257",[17,1,1,0,257],shim 16 "unknown cause of a menu choice")] do
    tests := (what,words xs,want) :: tests
  -- Tags that nobody has. The last ones are 17 and 18 with another byte, or in the other byte order.
  for tag in [0,24,99,0x111,0x112,0x11000000,0x12000000,0xffffffff] do
    tests := (s!"tag {tag}",words [tag],shim 0 "event tag") :: tests
  let mut wrong := []
  for (what,b,want) in tests do
    if says (decode b) != want then wrong := s!"{what}: {repr (says (decode b))}" :: wrong
  -- What the accepted ones say.
  if !((decode menu).toOption.any fun x => match x with
    | .menu r 3 (cause := .mouse) => r.toNat == 1 + choice * wordSize
    | _ => false) then wrong := "the choice" :: wrong
  if !((decode look).toOption.any fun x => match x with
    | .appearance a => a == {dark := true,reduceMotion := true,textScale := 3/2}
    | _ => false) then wrong := "the appearance" :: wrong
  if !(decode full matches .ok (.fullScreen true)) || !(decode (words [19]) matches .ok (.fullScreen false)) then
    wrong := "full screen" :: wrong
  return wrong

/-- The same records through the loop. A record of another length ends the run. A bad choice, About, report about full
screen or pinch is counted with its reason, and the loop waits again. A bad appearance ends the run. -/
private def serviceLoop (cfg : Config Nat lim) (watch : Bool) : Option Unit := do
  let s : S ← (start serviceApp cfg (services := {services with appearance := watch,menu := none})).toOption
  let .openWindow _ _ _ opened ← (s.plan epoch).toOption | none
  let .poll _ first ← ((← opened.toOption).plan epoch).toOption | none
  let mut s ← submit (← (first (some geometry) epoch).toOption) epoch 32 32
  if watch then
    let .service .watchAppearance ack ← (s.plan epoch).toOption | none
    s ← (ack .empty).toOption
  let .poll _ wake ← (s.plan epoch).toOption | none
  let hear := fun (b : ByteArray) => do
    let .advance next ← ((← (wake (some b) epoch).toOption).plan epoch).toOption | none
    return next
  for b in [words [17,1,1,0,1],words [18,5,96],words [19,1],words [23]] do
    for n in [:128] do
      guard (says (wake (some (b.extract 0 n)) epoch) == some (.protocol "AppKit" "wrong native event length"))
    guard (says (wake (some (b.push 0)) epoch) == some (.protocol "AppKit" "wrong native event length"))
  for (b,why) in [(words [17,0,1],shim 4 "invalid menu address"),(words [17,1,1,0,3],shim 16 "unknown cause of a menu choice"),
      (words [17,1,1,0,1,9],shim 20 "reserved bytes of a menu choice"),(words [17,1,1],some (.protocol "AppKit" "unsolicited selection")),
      (words [23,1],shim 4 "reserved bytes of About"),(words [23],some (.protocol "AppKit" "unsolicited About")),
      (words [19,2],shim 4 "invalid full screen report")] do
    let next ← (← hear b).toOption
    guard (next.stats.refused == 1 && next.stats.refusal == why)
    let .poll _ _ ← (next.plan epoch).toOption | none
  for (b,why) in [(words [18,8,64],shim 4 "invalid appearance"),(words [18,0,64,0,1],shim 16 "reserved service bytes"),
      (words [99],shim 0 "event tag")] do
    guard (says (← hear b) == why)
  let good ← hear (words [18,5,96])
  if watch then
    guard (good.toOption.any (·.stats.refused == 0))
  else guard (says good == some (.protocol "AppKit" "unsolicited appearance"))

/-! ## A protected button that is held (`Tests/Kit/HeldButton.lean`) -/

private def Held.records (width : Nat) (x : Int32) (stamp : UInt32) : Kit.HeldButton.Act → List ByteArray
  | .enter => [button 8 0]
  | .leave => [button 9 0]
  | .move _ => [button 10 0]
  | .down b => [button 11 b]
  | .up b => [button 12 b]
  | .focus has => [record (if has then 2 else 3)]
  | .visible on => [record (if on then 5 else 6)]
  | .scale n => [record 1 (width*64).toUInt32.toInt32 (60*64) (64*n).toUInt32]
  | .width n => [record 1 (n*64).toUInt32.toInt32 (60*64) 64]
where
  /-- The number of the button is the second word: 0 for the left one, 1 for the right one. -/
  button (tag : UInt32) (b : Nat) : ByteArray :=
    (record tag (x*64) (30*64) (stamp := some stamp)).set! 4 (if b == 3 then 1 else 0)

private def Held.play (fonts : LayoutFonts lim) (story : Kit.HeldButton.Story) : Except String Kit.HeldButton.Played := do
  let host : Host.Config Note lim := {routing := {
    secure := Kit.HeldButton.secure,recognizers := Kit.HeldButton.recognizers story
    onGesture := fun _ _ => Kit.HeldButton.recognized .got story}}
  let cfg : Config Note lim := {backend := {fonts,controlMotion := story.motion,host},size := ⟨80,60⟩}
  let p := Kit.HeldButton.program .got (fun | .got n => some n | _ => none) .fin story
  let s : State Kit.HeldButton.Face Note Nat Nat Nat lim ← (start p cfg).mapError toString
  let picture := 1000000
  let plain := later (defers := false)
  let ops : Ops L Note Nat Nat Nat := {plain with
    now := do let s ← get; return epoch + story.clock (s.now - epoch)
    present := fun _ _ _ => modify fun s => {s with effects := s.effects ++ [(picture,s.now)]}}
  let mut x : Int32 := 20
  let mut input := [(epoch,record 1 (80*64) (60*64) 64)]
  for (t,act) in story.acts do
    if let .move n := act then x := n.toUInt32.toInt32
    input := input ++ (Held.records 80 x (Kit.HeldButton.stamp t) act).map fun b => (epoch+story.read t,b)
  let mut s := s
  let mut last : Later := {input}
  for _ in [:2000] do
    match (perform ops s).run last with
    | .ok (.ok (.inl _)) w =>
      let told : List (Nat × Nat) := w.effects.map fun e => (e.2-epoch,e.1)
      return ⟨told.filter (·.2 != picture),
        Kit.HeldButton.pictures story ((told.filter (·.2 == picture)).map (·.1))⟩
    | .ok (.ok (.inr next)) w => s := next; last := w
    | .ok (.error e) _ => throw (toString e)
    | .error e _ => throw e
  throw "no end"

private def heldButton (fonts : LayoutFonts lim) : IO Nat := do
  Kit.HeldButton.checks "mac" [.hide,.scale,.width,.capture] (Held.play fonts)

/-- Exercise typed continuations and the actual polymorphic interpreter. -/
def suite : Suite where
  name := "mac.loop"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "AppKit font" false
    let cfg := config (.single face)
    let a ← expect "geometry, timer, key, resize, readback and close" (ordering cfg).isSome
    let b ← expect "saturating waits and stop after presentation" (deadlines cfg).isSome
    let c ← expect "ordered task, effect and cancellation transcript" (transcript cfg)
    let d ← expect "cleanup uses the last completed action" (unwind cfg)
    let e ← expect "bounded task polling and malformed event cleanup" (fault cfg)
    let f ← expect "owner isolation and bounded task cancellation" owners.isSome
    let g ← expect "checked service records and reserved fields" serviceCodec.isSome
    let h ← expect "menu, choices without a row and installed keyboard table" (menuInput cfg).isSome
    let i ← expect "appearance reflow, two budgets and one menu" (appearance cfg).isSome
    let j ← expect "frame before scoped service acknowledgements" (nativeServices cfg).isSome
    let k ← expect "failed publication retains menu targets" (failedPublication cfg).isSome
    let l ← expect "staged click delivered after timer publication" (stagedClick cfg).isSome
    let m ← expect "title and size bounds after the frame" (settings cfg).isSome
    let n ← expect "About is a message, or is refused and counted" (about cfg).isSome
    let o ← expect "menu choices of the mouse and the keyboard get a token" (menuToken cfg).isSome
    let p ← fullScreen (.single face)
    let q ← typing (.single face)
    let r ← lateAnswers (.single face)
    let t ← cursors cfg
    let u ← match Face.parse .default bytes with
      | .ok face => pinches cfg face
      | .error _ => expect "pinch font" false
    let v ← expect "a frame between a menu choice and its reading" (lateChoice cfg).isSome
    let w ← expect "a menu choice after a frame that changed rows" (changedRows cfg).isSome
    let x ← expect "thirty frames with the same rows ask for one menu" (quietFrames cfg).isSome
    let y ← unchanged (.single face)
    let z ← waiting (.single face)
    let twins ← lookalikes (.single face)
    let waited ← latePress (.single face)
    let held ← heldButton (.single face)
    let wrong := serviceBytes 2
    let aa ← expect s!"service records, byte by byte: {wrong}" wrong.isEmpty
    let ab ← expect "bad service records in the loop, and a watched appearance" (serviceLoop cfg true).isSome
    let ac ← expect "an appearance that nobody asked for ends the run" (serviceLoop cfg false).isSome
    return a+b+c+d+e+f+g+h+i+j+k+l+m+n+o+p+q+r+t+u+v+w+x+y+z+aa+ab+ac+twins+waited+held+(← Backlog.checks bytes)

end Tests.Mac.Loop
