import LeanGtk.Backend.Mac.Loop
import LeanGtk.Core.Bytes.Writer
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # AppKit worker transcripts without a native display (Plan.md §3.4, §4.10 B-9) -/

namespace Tests.Mac.Loop
open LeanGtk LeanGtk.Mac.Loop

private def lim := {Limits.default with msgsPerFrame := 1}
private abbrev S := State Nat Nat Nat Nat Nat lim
private def epoch := 40000000000

private def record (tag : UInt32) (x y : Int32 := 0) (scale : UInt32 := 0)
    (label := "") : ByteArray :=
  let w := (Bytes.Writer.empty 128).u32le tag |>.zeros 12 |>.i32le x |>.i32le y
  let w := w.zeros 8 |>.u32le scale |>.u32le 0 |>.u32le label.utf8ByteSize.toUInt32 |>.u32le 0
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
  guard (!(wake none (epoch+10000000000)).isOk && !(wake (some (record 2)) epoch).isOk)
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
  let bad ← (wake (some (record 17)) due).toOption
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
    return a+b+c+d+e+f

end Tests.Mac.Loop
