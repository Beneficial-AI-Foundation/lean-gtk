import LeanGtk.Backend.Win.Loop
import LeanGtk.View.Primitives
import Tests.Win.Event

/-! # The Win32 loop against a stand-in for the shim (Plan.md §3.4, §4.10 B-8, B-9; docs/windows.md)

The stand-in keeps a picture as the shim does: a new size gives a new one full of rubbish, and
`present` writes only the rows that it gets. So the comparison after every frame fails if a row is
missing.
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
    return a + b + c + d + e + f + g + h + i

end Tests.Win.Loop
