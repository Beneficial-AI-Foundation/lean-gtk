import Tests.Backend.AuthElsewhere
import LeanGtk.Backend.Win.Loop
import LeanGtk.View.Primitives
import Tests.Kit.HeldButton
import Tests.Win.Backlog
import Tests.Win.Event

/-! # The Win32 loop against a stand-in for the shim (Plan.md §3.4, §4.10 B-8, B-9; docs/windows.md)

The stand-in keeps a picture as the shim does: a new size gives a new one full of rubbish, and
`present` writes only the rows that it gets. So the comparison after every frame fails if a row is
missing.

Then comes the shape of the mouse pointer: which calls the stand-in gets, on a host that has the call,
refuses it, or lacks it.

The last part has late answers: other "threads" answer at a moment of the simulated clock and call the
stand-in for `lgtk_win_wake`. `Tests/Win/LateLive.lean` does the same with a real window.
-/

namespace Tests.Win.Loop
open LeanGtk LeanGtk.Win.Loop

private def lim := { Limits.default with msgsPerFrame := 1, paragraphBytes := 1024 }
private abbrev S := State Nat Nat Nat Nat Nat lim
-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def epoch : Nat := 40000000000
@[noinline] private def patience : Nat := 10000000000

private def geometry (w h : Int32 := 32) (dpi : UInt32 := 96) : ByteArray :=
  Event.record 1 (x := w) (y := h) (dpi := dpi)

private def key (text : List UInt16) : ByteArray := Event.record 14 0x1E (virtual := 0x41) (text := text)

private def program : Program Nat Nat Nat Nat where
  init := (0, [.after 1500001 2])
  scene n := Window "Client" (Text (toString n))
  update m n := (m + n, [])

private def config (fonts : LayoutFonts lim) : Config Nat lim :=
  { backend := { fonts, controlMotion := false }, size := ⟨32, 32⟩, checkFrames := true }

private def initial (cfg : Config Nat lim) : Option S := do
  let s : S ← (start program cfg).toOption
  guard (!s.opened)
  let early := epoch - 1000000
  let .openWindow 32 32 "Client" next ← (s.plan early).toOption | none
  let s ← next.toOption
  guard s.opened
  let .poll wait wake ← (s.plan early).toOption | none
  guard (wait.toNat == patience)
  -- Too late, or something else than the size first.
  guard (!(wake none (epoch + patience)).isOk && !(wake (some (Event.record 2)) epoch).isOk)
  let s ← (wake none epoch).toOption
  let .poll wait wake ← (s.plan epoch).toOption | none
  guard (wait.toNat == patience - 1000000)
  (wake (some (geometry)) epoch).toOption

private def submit (s : S) (t : Instant) (w h : Nat) : Option S := do
  let .present f sent ← (s.plan t).toOption | none
  guard (f.image.w == w && f.image.h == h && s.owed.isSome)
  let s ← (sent t).toOption
  let .readback g checked ← (s.plan t).toOption | none
  guard (f.whole == g.whole && !(checked .empty).isOk && !(checked (f.whole.push 0)).isOk)
  (checked f.whole).toOption

private def advance (s : S) (now : Instant) : Option S := do
  let .advance next ← (s.plan now).toOption | none
  next.toOption

-- A wake-up too early, a key at the deadline of the timer, a density change, the end.
private def ordering (cfg : Config Nat lim) : Option Unit := do
  let s ← submit (← initial cfg) epoch 32 32
  let .poll 1500001 wake ← (s.plan epoch).toOption | none
  let due := epoch + 1500001
  let s ← (wake none (due - 1)).toOption
  let .poll 1 wake ← (s.plan epoch).toOption | none
  guard (!(wake (some ⟨#[1]⟩) due).isOk)
  let s ← (wake (some (key [0x61])) due).toOption
  -- The timer's frame comes before the key.
  let s ← submit s due 32 32
  let s ← advance (← advance s due) due
  let .poll 0xffffffffffffffff wake ← (s.plan due).toOption | none
  let bad ← (wake (some (Event.record 21)) due).toOption
  let .advance (.error _) ← (bad.plan due).toOption | none
  -- A drop record without a number ends the run as well.
  guard (!(wake (some (Event.record 16)) due).isOk)
  -- So does text of an input method without the number of an editor.
  guard (!(wake (some (Event.record 19)) due).isOk)
  guard (!(wake (some (Event.record 20)) due).isOk)
  -- So do settings that nobody asked for, and the end of a dialog that was never shown.
  guard (!(wake (some (Event.record 18)) due).isOk)
  guard (!(wake (some (Event.record 17 1 (x := 2))) due).isOk)
  let s ← advance (← (wake (some (geometry 80 64 144)) due).toOption) due
  let s ← submit s due 80 64
  let .poll _ wake ← (s.plan due).toOption | none
  let s ← advance (← (wake (some (Event.record 4)) due).toOption) due
  let .done stats ← (s.plan due).toOption | none
  guard (stats == { frames := 3, checked := 3 })

private def deadlines (cfg : Config Nat lim) : Option Unit := do
  guard (timeout 4 none == forever && timeout 4 (some 3) == 0 && timeout 4 (some 4) == 0 &&
    timeout 4 (some 5) == 1 && timeout 0 (some 999999) == 999999 &&
    (timeout 0 (some (2 ^ 80))).toNat == 2 ^ 62)
  let s ← submit (← initial { cfg with stopAfter := some 1000000 }) (epoch + 250000) 32 32
  let .poll 250000 wake ← (s.plan (epoch + 1000000)).toOption | none
  let t := epoch + 1250000
  let stopped ← (wake (some (Event.record 7)) (t + 1000000)).toOption
  let .done late ← (stopped.plan (t + 1000000)).toOption | none
  guard (late == { frames := 1, checked := 1 })
  let .done stats ← ((← advance s t).plan t).toOption | none
  guard (stats == { frames := 1, checked := 1 })

/-! ## Whole runs -/

/-- The stand-in: its picture, its script, and a log of the calls. -/
private structure Shim where
  now : Nat := epoch
  w : Nat := 0
  h : Nat := 0
  bytes : ByteArray := .empty
  input : List ByteArray := []
  waits : List Nat := []
  /-- First row and number of rows of each `present`. -/
  rows : List (Nat × Nat) := []
  actions : List String := []
  /-- Fail the call of this name. -/
  failing : Option String := none

private abbrev M := EStateM String Shim

private def note (a : String) : M Unit := do
  modify fun s => { s with actions := s.actions ++ [a] }
  if (← get).failing == some a then throw a

private def ops : Ops M Nat Nat Nat Nat where
  now := return (← get).now
  openWindow w h title := note s!"open {w} {h} {title}"
  configure s := note s!"title {s.title} {s.least} {s.most} {s.full}"
  closeWindow := note "close"
  copy _ _ := do note "copy"; return true
  paste _ := do note "paste"; return none
  files _ := do note "files"; return none
  dialog _ _ _ := note "dialog"
  chosen := do note "chosen"; return none
  appearance := do note "appearance"; return .empty
  ime _ := pure ()
  publish _ _ := pure ()
  request := pure none
  next ns := do
    let s ← get
    let s := { s with waits := s.waits ++ [ns.toNat] }
    match s.input with
    | b :: rest => set { s with input := rest }; return some b
    -- Nothing would ever wake this wait.
    | [] =>
      if ns == forever then throw "asleep"
      set { s with now := s.now + ns.toNat }; return none
  present w h row bytes := do
    note "frame"
    let s ← get
    let (w, h, row) := (w.toNat, h.toNat, row.toNat)
    if w == 0 || bytes.size % (4 * w) != 0 || 4 * w * row + bytes.size > 4 * w * h then
      throw "bad rows"
    let base := if s.w == w && s.h == h then s.bytes
      else ⟨Array.replicate (4 * w * h) 0xA5⟩
    set { s with
      w, h, bytes := bytes.copySlice 0 base (4 * w * row) bytes.size
      rows := s.rows ++ [(row, bytes.size / (4 * w))] }
  readback w h := do
    note "check"
    let s ← get
    return if w.toNat == s.w && h.toNat == s.h then s.bytes else .empty
  jobs := {
    effect := fun e => do
      note s!"effect {e}"
      return if e == 41 then some 3 else none
    launch := fun run => do
      let n := run ()
      note s!"launch {n}"
      return n
    check := fun n => pure (if n == 4 then some n else none)
    cancel := fun n => note s!"cancel {n}" }

/-- How a run ended, and what the shim saw. The client's `finally` is part of it. -/
private def drive (s : S) (shim : Shim) : Option (Except String Stats) × Shim := Id.run do
  let mut s := s
  let mut shim := shim
  for _ in [:200] do
    let turn := (perform ops s).run shim
    let (result, next) := match turn with
      | .ok r t => (Except.ok r, t)
      | .error e t => (Except.error e, t)
    shim := next
    let stop : Option (Except String Stats) := match result with
      | .error e => some (.error e)
      | .ok (.error e) => some (.error e.toMessage)
      | .ok (.ok (.inl stats)) => some (.ok stats)
      | .ok (.ok (.inr _)) => none
    if let some r := stop then
      let last := match (cleanup ops s).run shim with | .ok _ t | .error _ t => t
      return (some r, last)
    if let .ok (.ok (.inr t)) := result then s := t
  return (none, shim)

private def tasks : Program Nat Nat Nat Nat :=
  { program with
    init := (0, [.app 41, .task ⟨fun _ => 4⟩, .app 42, .task ⟨fun _ => 99⟩])
    onEffect := fun id n => if id == 0 then some n else none
    update := fun m n => (n + m, if m == 4 then [.app (n + m), .quit] else []) }

private def opened := "open 32 32 Client"

private def transcript (cfg : Config Nat lim) : Bool := Id.run do
  let .ok s := start tasks cfg | return false
  let (some (.ok stats), t) := drive s { input := [geometry] } | return false
  return stats == { frames := 2, checked := 2 } && t.waits == [patience, 0, 0, 0] && t.actions ==
    [opened, "frame", "check", "effect 41", "launch 4", "effect 42", "launch 99",
     "frame", "check", "effect 7", "cancel 99", "close"]

/-- A failure of every native call in turn. The window is closed once if it opened, and the
running tasks are cancelled before it. `quit` cancels the last task within the run; if that fails,
the clean-up tries once more. -/
private def failures (cfg : Config Nat lim) : Bool := Id.run do
  let .ok s := start tasks cfg | return false
  for (name, cancelled, closes) in [(opened, [], 0), ("frame", [], 1), ("check", [], 1),
      ("effect 41", [], 1), ("launch 4", [], 1), ("effect 42", ["cancel 4"], 1),
      ("launch 99", ["cancel 4"], 1), ("effect 7", ["cancel 99"], 1), ("cancel 99", ["cancel 99", "cancel 99"], 1),
      ("close", ["cancel 99"], 1)] do
    let (some r, t) := drive s { input := [geometry], failing := some name } | return false
    -- Closing comes after the end of the run.
    if r.isOk != (name == "close") then return false
    if t.actions.count "close" != closes then return false
    if t.actions.filter (·.startsWith "cancel") != cancelled then return false
  return true

/-- A short record while a task runs. The wait before it is bounded although no timer is set. -/
private def malformed (cfg : Config Nat lim) : Bool := Id.run do
  let .ok s := start { program with init := (0, [.task ⟨fun _ => 99⟩]) } cfg | return false
  let (some (.error _), t) := drive s { input := [geometry, geometry.extract 0 127] } | return false
  return t.waits == [patience, 2000000] &&
    t.actions == [opened, "frame", "check", "launch 99", "cancel 99", "close"]

/-- A number that a key raises, at the bottom of a tall window. -/
private def counter : Program Nat Nat Nat Nat where
  init := (0, [])
  scene n := Window "Client" (VStack do
    Text "x"
    Text "y"
    Text (toString n))
  subscriptions _ := [.activated fun _ _ => 1]
  update m n := (m + n, [])

/-- Later frames of one size give only the rows that changed, and the picture is still whole. -/
private def partialRows (cfg : Config Nat lim) : Bool := Id.run do
  let .ok s := start counter cfg | return false
  let press := [key [0x61], Event.record 15 0x1E (virtual := 0x41)]
  let (some (.ok stats), t) := drive s
    { input := [geometry 64 200] ++ press ++ [geometry 70 200] ++ press ++ [Event.record 4] }
    | return false
  let [a, b, c, d] := t.rows | return false
  return stats.frames == 4 && stats.checked == 4 && a == (0, 200) && c == (0, 200) &&
    [b, d].all fun (row, n) => 0 < row && 0 < n && n < 60

/-- Half characters are counted, and a hidden window goes on. -/
private def halves (cfg : Config Nat lim) : Bool := Id.run do
  let .ok s := start counter cfg | return false
  let (some (.ok stats), _) := drive s
    { input := [geometry, key [0xD83D], key [0xDE00], key [0xD83D], key [0x61], Event.record 6,
        Event.record 5, Event.record 4] } | return false
  return stats.dropped == 1 && stats.code == 0

private def refusedStarts (cfg : Config Nat lim) : Bool :=
  let fails := fun (p : Program Nat Nat Nat Nat) (c : Config Nat lim) =>
    match (start p c : Result S) with | .ok _ => false | .error _ => true
  fails { program with scene := fun _ => Window "a\x00b" (Text "x") } cfg &&
  fails { program with scene := fun _ => Window (String.ofList (List.replicate 4097 'a')) (Text "x") } cfg &&
  fails program { cfg with size := ⟨100000, 32⟩ } && !fails program cfg

/-- The title counts the timer's messages; the view is full screen at 2 and has bounds from the
start. What does not change is not sent again, and the frame comes first. The
message that quits publishes no view. -/
private def settings (cfg : Config Nat lim) : Bool := Id.run do
  let p : Program Nat Nat Nat Nat := {
    init := (0, [.after 1000000 2, .after 2000000 0, .after 3000000 1, .after 4000000 9])
    scene := fun n => { Window s!"T{n}" (Text (toString n)) with
      options := { minimum := some ⟨20, 10⟩, fullScreen := n == 2 } }
    update := fun m n => (m + n, if m == 9 then [.quit] else []) }
  let .ok s := start p cfg | return false
  let (some (.ok stats), t) := drive s { input := [geometry] } | return false
  return stats.code == 0 && t.actions.filter (· != "check") ==
    ["open 32 32 T0", "frame", "title T0 (20, 10) (0, 0) false",
     "frame", "title T2 (20, 10) (0, 0) true", "frame", "frame", "title T3 (20, 10) (0, 0) false", "close"]

/-! ## The mouse pointer -/

/-- What the stand-in does with a shape. -/
private inductive Mouse where
  | absent | obeys | refuses

private def pointing : Mouse → Ops M Nat Nat Nat Nat
  | .absent => ops
  | .obeys => { ops with pointer := some fun shape => do note s!"{repr shape}"; return true }
  | .refuses => { ops with pointer := some fun shape => do note s!"{repr shape}"; return false }

/-- Two views below each other, a hand over the first. The letter turns the hand into a cross. -/
private def shapes : Program Nat Nat Nat Nat where
  init := (0, [])
  scene n := Window "Client" (VStack do
    (View.Spacer ⟨.ofPx 32, .ofPx 16⟩ 0).pointer (if n == 0 then .pointer else .crosshair)
    View.Spacer ⟨.ofPx 32, .ofPx 16⟩ 0)
  subscriptions _ := [.activated fun _ _ => 1]
  update m n := (m + n, [])

private def mouse (tag : UInt32) (y : Int32) : ByteArray := Event.record tag (x := 8) (y := y)

private def pointed (cfg : Config Nat lim) (host : Mouse) (input : List ByteArray) :
    Option (Stats × List String) := do
  let s : S ← (start shapes cfg).toOption
  let mut s := s
  let mut shim : Shim := { input := geometry :: input }
  for _ in [:200] do
    let .ok (.ok r) t := (perform (pointing host) s).run shim | none
    shim := t
    match r with
    | .inl stats => return (stats, t.actions.filter fun a => a != "check" && !a.startsWith "title")
    | .inr n => s := n
  none

/-- Enter over the hand, move within it, press a key, leave it, come back, and end. -/
private def tour : List ByteArray :=
  [mouse 8 4, mouse 10 5, mouse 10 6, key [0x61], Event.record 15 0x1E (virtual := 0x41),
   mouse 10 24, mouse 10 25, mouse 10 4, mouse 9 4, Event.record 4]

private def shapeCalls (l : List String) : List String := l.filter (·.startsWith "LeanGtk.PointerShape")

private def cursors (cfg : Config Nat lim) : IO Nat := do
  let name := fun (s : PointerShape) => s!"{repr s}"
  let some (stats, calls) := pointed cfg .obeys tour | return ← expect "pointer: a run" false
  let wanted := [.pointer, .crosshair, .arrow, .crosshair, .arrow].map name
  let a ← expect s!"pointer: one call for each change ({calls})" (shapeCalls calls == wanted && stats.refused == 0)
  -- The cross comes with the view that has it, so after its frame.
  let b ← expect "pointer: after the frame that has the shape"
    ((calls.dropWhile (· != "frame")).drop 1 |>.dropWhile (· != "frame") |>.take 2 |> (· == ["frame", name .crosshair]))
  let some (no, refused) := pointed cfg .refuses tour | return ← expect "pointer: a run that is refused" false
  let c ← expect s!"pointer: refusals are counted, once for each change, and nothing else changes ({no.refused})"
    (refused == calls && no == stats.refuse (List.replicate 5 (.unsupported "Win32 mouse pointer")))
  let some (old, without) := pointed cfg .absent tour | return ← expect "pointer: a run without the call" false
  let d ← expect "pointer: a host without the call"
    (old == stats && without == calls.filter fun a => !(shapeCalls calls).contains a)
  let some (_, still) := pointed cfg .obeys [mouse 8 24, mouse 10 25, Event.record 4]
    | return ← expect "pointer: a run over nothing" false
  let e ← expect "pointer: a new window has the arrow and is not asked for it" (shapeCalls still == [])
  let all : List PointerShape := [.arrow, .pointer, .text, .crosshair, .move, .wait, .help, .horizontal,
    .vertical, .northWest, .northEast, .southWest, .southEast]
  -- The order of the table in `c/win/lgtk_win.c`.
  let f ← expect "pointer: the numbers of the shim"
    (all.map Win.Pointer.number == [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 9])
  return a + b + c + d + e + f

/-! ## Late answers -/

private def ms : Nat := 1000000

private inductive Msg where
  | ask | got (n : Nat) | frame | input | fin

/-- Asks after 100 ms and ends after 400 ms. Effects: 7 is the question, 8 a
key, 9 the end, and 1000 + n the message of the reply n. -/
private def asker (questions : Nat) (frames : Bool) : Program Nat Msg Nat Nat where
  init := (0, [.after (100 * ms) .ask, .after (400 * ms) .fin])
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
  waits : Array (Nat × UInt64) := #[]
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

/-- As `lgtk_win_next`: a record first, then a wake-up, then the clock. -/
private def Later.look (s : Later) : Option (Option ByteArray × Later) :=
  match s.input with
  | (t, b) :: rest =>
    if t ≤ s.now then some (some b, { s with input := rest })
    else if s.rung then some (none, { s with rung := false }) else none
  | [] => if s.rung then some (none, { s with rung := false }) else none

private def later (defers : Bool := true) : Ops L Msg Nat Nat Nat where
  now := return (← get).now
  openWindow _ _ _ := pure ()
  configure _ := pure ()
  closeWindow := pure ()
  copy _ _ := pure true
  paste _ := pure none
  files _ := pure none
  dialog _ _ _ := pure ()
  chosen := pure none
  appearance := pure .empty
  ime _ := pure ()
  publish _ _ := pure ()
  request := pure none
  present _ _ _ _ := pure ()
  readback _ _ := pure .empty
  next ns := do
    let s := (← get).pass (← get).now
    let mut s := { s with waits := s.waits.push (s.now, ns) }
    let ends := if ns == forever then none else some (s.now + ns.toNat)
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
  s!"{r.last.effects.map fun (e, t) => (e, (t - epoch) / ms)}, {how}"

private def Ran.told (r : Ran) (marks : List Nat) (refused : Nat := 0) : Bool :=
  r.last.effects.map (·.1) == marks && match r.result with
    | .ok s => s.code == 0 && s.refused == refused && s.refusal.isSome == (refused != 0)
    | .error _ => false

private def Ran.time (r : Ran) (e : Nat) : Option Nat :=
  (r.last.effects.find? (·.1 == e)).map fun x => x.2 - epoch

/-- The waits that can block and began within 200 ms after the question, by the time since it. -/
private def Ran.during (r : Ran) : List (Nat × UInt64) :=
  let asked := (r.time 7).getD 0 + epoch
  (r.last.waits.toList.filter fun w => asked ≤ w.1 && w.1 < asked + 200 * ms && w.2 != 0).map
    fun (t, ns) => (t - asked, ns)

private def runLate (fonts : LayoutFonts lim) (plan : List (Nat × Nat × Option Nat)) (frames : Bool := false)
    (questions : Nat := 1) (input : List (Nat × ByteArray) := []) (defers : Bool := true)
    (door : Bool := false) : Ran := Id.run do
  let ops := later defers
  let ops := if door then
    { ops with jobs := { ops.jobs with effect := Backend.AuthElsewhere.door.elsewhere ops.jobs.effect } } else ops
  let cfg : Config Msg lim := { backend := { fonts, controlMotion := false }, size := ⟨32, 32⟩ }
  let s : Result (State Nat Msg Nat Nat Nat lim) := start (asker questions frames) cfg
  let mut last : Later := { plan, input := (epoch, geometry) :: input.map fun (t, b) => (epoch + t, b) }
  let .ok s := s | return ⟨.error "start", last⟩
  let mut s := s
  for _ in [:20000] do
    match (perform ops s).run last with
    | .error e w => return ⟨.error e, w⟩
    | .ok (.error e) w => return ⟨.error e.toMessage, w⟩
    | .ok (.ok (.inl stats)) w => return ⟨.ok stats, w⟩
    | .ok (.ok (.inr next)) w => s := next; last := w
  return ⟨.error "no end", last⟩

private def lateAnswers (fonts : LayoutFonts lim) : IO Nat := do
  let mut bad := 0
  let answer := [(200 * ms, 0, some 42)]
  let quiet := runLate fonts answer
  bad := bad + (← expect s!"the message of a late answer comes once, at its time ({quiet.text})"
    (quiet.told [7, 1042, 9] && quiet.time 7 == some (100 * ms) && quiet.time 1042 == some (300 * ms)))
  -- Only the timer of the program limits the single wait.
  bad := bad + (← expect s!"one wait for it, not cut short ({quiet.during})"
    (quiet.during == [(0, (300 * ms).toUInt64)]))
  let busy := runLate fonts answer (frames := true)
  let plain := runLate fonts [] (frames := true) (defers := false)
  bad := bad + (← expect s!"beside frames ({busy.text})" (busy.told [7, 1042, 9]))
  bad := bad + (← expect s!"the same waits as without late answers ({busy.during.length})"
    (plain.told [7, 9] && busy.during.length ≥ 11 && busy.during == plain.during))
  let door := runLate fonts [] (defers := false) (door := true)
  bad := bad + (← expect s!"no authentication service ({door.text})" (door.told Backend.AuthElsewhere.marks))
  bad := bad + (← expect "without them the host is never asked" (plain.last.fetches == 0 && busy.last.fetches > 0))
  let typed := runLate fonts answer (input := [150, 200, 250].map fun t => (t * ms, key [0x61]))
  bad := bad + (← expect s!"input goes on ({typed.text})" (typed.told [7, 8, 8, 8, 1042, 9]))
  -- A key at the same moment is served, and the wake-up is still there.
  let both := runLate fonts answer (input := [(300 * ms, key [0x61])])
  bad := bad + (← expect s!"a key at the moment of the answer ({both.text})"
    ((both.told [7, 8, 1042, 9] || both.told [7, 1042, 8, 9]) && both.time 1042 == some (300 * ms) &&
      both.time 8 == some (300 * ms)))
  -- One wake-up for all of these.
  let many := runLate fonts [(200 * ms, 0, some 42), (200 * ms, 0, some 43), (200 * ms, 5000, some 44)]
  bad := bad + (← expect s!"a second answer and an unknown id are refused ({many.text})" (many.told [7, 1042, 9] 2))
  let behind := runLate fonts [(200 * ms, 5000, some 44), (200 * ms, 0, some 42)]
  bad := bad + (← expect s!"an answer behind a refused one is not delayed ({behind.text})"
    (behind.told [7, 1042, 9] 1 && behind.time 1042 == some (300 * ms)))
  let three := runLate fonts ([2, 0, 1].map fun k => (200 * ms, k, some k)) (questions := 3)
  bad := bad + (← expect s!"three answers in their order ({three.text})"
    (three.told [7, 7, 7, 1002, 1000, 1001, 9] && three.time 1001 == some (300 * ms)))
  -- The answer is there before the loop comes to its wait.
  let early := runLate fonts [(0, 0, some 42)]
  bad := bad + (← expect s!"an answer before the wait ({early.text})"
    (early.told [7, 1042, 9] && early.time 1042 == some (100 * ms)))
  let none' := runLate fonts [(200 * ms, 0, none)]
  bad := bad + (← expect s!"an acknowledgement has no message ({none'.text})" (none'.told [7, 9]))
  let after := runLate fonts [(5000 * ms, 0, some 42)]
  bad := bad + (← expect s!"an answer after the end is dropped ({after.text})" (after.told [7, 9]))
  return bad

/-! ## A protected button (Plan.md §4.6 H-8; `Spec.win_native`, `Spec.win_clock`) -/

/-- One secure view over the whole window. Every press that it accepts is the effect 8. -/
private def guarded : Program Nat Msg Nat Nat where
  init := (0, [.after (3000 * ms) .fin])
  scene _ := Window "Secure" (.emit {
    kind := .custom "Key"
    props := { minimum := ⟨.ofPx 32, .ofPx 32⟩ }
    handlers := { onTap := some .input } })
  update msg n := match msg with
    | .input => (n, [.app 8])
    | .fin => (n, [.quit])
    | _ => (n, [])

/-- When the secure view was pressed with success, in ms. The loop is the real one. -/
private def presses (fonts : LayoutFonts lim) (input : List (Nat × ByteArray)) : Option (List Nat) := do
  let host : Host.Config Msg lim := { routing := { secure := fun id => id.kind == .custom "Key" } }
  let cfg : Config Msg lim := { backend := { fonts, controlMotion := false, host }, size := ⟨32, 32⟩ }
  let s : State Nat Msg Nat Nat Nat lim ← (start guarded cfg).toOption
  let mut s := s
  let mut last : Later := { input := (epoch, geometry) :: input.map fun (t, b) => (epoch + t * ms, b) }
  for _ in [:1000] do
    match (perform (later (defers := false)) s).run last with
    | .ok (.ok (.inl _)) w => return w.effects.map fun e => (e.2 - epoch) / ms
    | .ok (.ok (.inr next)) w => s := next; last := w
    | _ => none
  none

private def press (t : Nat) : List (Nat × ByteArray) := [(t, mouse 11 9), (t, mouse 12 9)]

/-- Each refusal has its positive control: the same script with one number changed. -/
private def protectedPress (fonts : LayoutFonts lim) : IO Nat := do
  -- Nothing but the records wakes this loop. Without a reading before each of them the clock would stand
  -- still, and no press would count. With one reading for the whole wait the move would have an old time.
  let rests := fun came at_ => presses fonts ((came, mouse 8 8) :: press at_)
  let early := rests 100 599
  let due := rests 100 600
  let a ← expect s!"secure: the rest counts from the move, to the millisecond ({repr early}, {repr due})"
    (early == some [] && due == some [600])
  -- A publication at another scale starts the rest anew, and one at the same scale does not.
  let resized := fun (size : Int32) dpi at_ =>
    presses fonts ([(0, mouse 8 8), (400, geometry size size dpi)] ++ press at_)
  let same := resized 48 96 500
  let dense := resized 64 192 500
  let later_ := resized 64 192 900
  let b ← expect s!"secure: a new scale starts the rest anew ({repr same}, {repr dense}, {repr later_})"
    (same == some [500] && dense == some [] && later_ == some [900])
  -- Off the window and back. The shim says that as a leave and an enter.
  let away := fun first second at_ =>
    presses fonts ([(0, mouse 8 8), (300, mouse first 8), (301, mouse second 8)] ++ press at_)
  let left := away 9 8 500
  let stayed := away 10 10 500
  let back := away 9 8 801
  let c ← expect s!"secure: leaving ends the rest ({repr left}, {repr stayed}, {repr back})"
    (left == some [] && stayed == some [500] && back == some [801])
  return a + b + c

/-! ## A press that waited (docs/publications.md §4; `Spec.win_made`, `Spec.native_press_made`) -/

/-- What the user does, with the times of the messages. -/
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
  | .move y => [Event.record 10 (x := 8) (y := y) (stamp := stamp)]
  | .leave => [Event.record 9 (x := 8) (y := 9) (stamp := stamp)]
  | .enter => [Event.record 8 (x := 8) (y := 9) (stamp := stamp)]
  | .click => [Event.record 11 (x := 8) (y := 9) (stamp := stamp),Event.record 12 (x := 8) (y := 9) (stamp := stamp)]

/-- `(read, made, act)`: our clock and the one of Windows. Each refusal stands beside a script that differs in one
number and succeeds. The refusals fail if `accept` does not ask `anyLate`, and the ones around a wrap fail if the
stamps are compared as plain numbers. -/
private def latePress (fonts : LayoutFonts lim) : IO Nat := do
  let run := fun (script : List (Nat × Option UInt32 × Act)) =>
    presses fonts (script.flatMap fun (t,stamp,act) => (act.records stamp).map fun b => (t,b))
  let expect := fun what script count => do
    let got := run script
    Tests.expect s!"secure: {what} ({repr got})" (got.map (·.length) == some count)
  let mut bad := 0
  -- `origin` is what the clock of Windows shows when ours shows 0.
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

/-! ## A protected button that is held (`Tests/Kit/HeldButton.lean`) -/

private def Held.record (width : Nat) (x : Int32) (stamp : UInt32) : Kit.HeldButton.Act → List ByteArray
  | .enter => [Event.record 8 (x := x) (y := 30) (stamp := some stamp)]
  | .leave => [Event.record 9 (x := x) (y := 30) (stamp := some stamp)]
  | .move _ => [Event.record 10 (x := x) (y := 30) (stamp := some stamp)]
  | .down b => [Event.record 11 (code := if b == 1 then 0 else 1) (x := x) (y := 30) (stamp := some stamp)]
  | .up b => [Event.record 12 (code := if b == 1 then 0 else 1) (x := x) (y := 30) (stamp := some stamp)]
  | .focus has => [Event.record (if has then 2 else 3)]
  | .visible on => [Event.record (if on then 5 else 6)]
  | .scale n => [geometry (width*n).toUInt32.toInt32 (60*n).toUInt32.toInt32 (96*n).toUInt32]
  | .width n => [geometry n.toUInt32.toInt32 60]

private def Held.play (fonts : LayoutFonts lim) (story : Kit.HeldButton.Story) : Except String Kit.HeldButton.Played := do
  let host : Host.Config Msg lim := {routing := {
    secure := Kit.HeldButton.secure,recognizers := Kit.HeldButton.recognizers story
    onGesture := fun _ _ => Kit.HeldButton.recognized .got story}}
  let cfg : Config Msg lim := {backend := {fonts,controlMotion := story.motion,host},size := ⟨80,60⟩}
  let p := Kit.HeldButton.program .got (fun | .got n => some n | _ => none) .fin story
  let s : State Kit.HeldButton.Face Msg Nat Nat Nat lim ← (start p cfg).mapError toString
  let picture := 1000000
  let plain := later (defers := false)
  let ops : Ops L Msg Nat Nat Nat := {plain with
    now := do let s ← get; return epoch + story.clock (s.now - epoch)
    present := fun _ _ _ _ => modify fun s => {s with effects := s.effects ++ [(picture,s.now)]}}
  let mut x : Int32 := 20
  let mut input := [(epoch,geometry 80 60)]
  for (t,act) in story.acts do
    if let .move n := act then x := n.toUInt32.toInt32
    input := input ++ (Held.record 80 x (Kit.HeldButton.stamp t) act).map fun b => (epoch+story.read t,b)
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
  Kit.HeldButton.checks "win" [.hide,.scale,.width,.capture] (Held.play fonts)

/-- Turns, waits, frames and ends of the Windows loop. -/
def suite : Suite where
  name := "win.loop"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "font" false
    let cfg := config (.single face)
    let a ← expect "geometry, timer, key, density, end" (ordering cfg).isSome
    let b ← expect "waits to the nanosecond, stop after a time" (deadlines cfg).isSome
    let c ← expect "order of frames, effects and tasks" (transcript cfg)
    let d ← expect "a failing call: closed once, tasks cancelled" (failures cfg)
    let e ← expect "a malformed record while a task runs" (malformed cfg)
    let f ← expect "only the changed rows" (partialRows cfg)
    let g ← expect "half characters and a hidden window" (halves cfg)
    let h ← expect "titles and sizes that are refused" (refusedStarts cfg)
    let i ← expect "title, bounds and full screen follow the view" (settings cfg)
    let j ← lateAnswers (.single face)
    let k ← cursors cfg
    let l ← protectedPress (.single face)
    let m ← latePress (.single face)
    let n ← Backlog.checks bytes
    let o ← heldButton (.single face)
    return a + b + c + d + e + f + g + h + i + j + k + l + m + n + o

end Tests.Win.Loop
