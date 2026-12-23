import LeanGtk.App.Host
import LeanGtk.App.NesShell
import LeanGtk.Backend.X11.Loop
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Frame deadlines on a grid (Plan.md §1.4 R-NES-1, R-NES-2, §4.7 V-9, §4.8 A-4, A-5)

A simulated host sleeps until the planned wake-up and starts late by a random time. The
reference model numbers the grid points and never looks at the scheduler's state.
-/

namespace Tests.App.Cadence
open LeanGtk LeanGtk.Scheduler

private def ms : Nat := 1000000
private def second : Nat := 1000*ms
@[noinline] private def minutes : Nat := 600000000000

/-! ## Random readings against the model -/

/-- The model keeps the times of all frames and of the starts of animations, latest first. -/
private structure Model where
  now : Nat := 0
  marks : List Nat := []
  time : Nat := 0
  shown : Option Nat := none

/-- One reading. `real` publishes the time of the reading, otherwise its grid point. A frame
is due when the number of whole intervals has grown since the last mark. -/
private def Model.read (interval cap : Nat) (real : Bool) (m : Model) (t : Nat) :
    Model × Option FrameInfo :=
  let p := max 1 interval
  let m := {m with now := max m.now t}
  match m.marks with
  | [] => (m,none)
  | mark :: _ =>
    if m.now / p ≤ mark / p then (m,none) else
      let at_ := if real then m.now else m.now / p * p
      let delta := min cap (at_ - m.shown.getD at_)
      ({m with marks := m.now :: m.marks,time := m.time + delta,shown := some at_},
        some ⟨m.time + delta,delta⟩)

private def Model.arm (real running : Bool) (m : Model) : Model :=
  if !running then {m with marks := [],shown := none}
  else if m.marks.isEmpty then {m with marks := [m.now],shown := if real then some m.now else none}
  else m

private def intervals : List (Nat × Nat) :=
  [(16666667,100*ms),(NesShell.tickTime 1,100*ms),(0,5),(8*ms,3*ms),(7,1000),(1000*ms,60000*ms)]

private abbrev lim := Limits.default
private def observer : List (LeanGtk.Sub FrameInfo) := [.frames id]

/-- Random readings, regressions, jumps of hours, stops and starts. The clock of a window and
the shared clock of frame observers both agree with the model after every input. The count of
frames never exceeds the count of grid points. -/
private def agrees (script : List Nat) : Bool := Id.run do
  let some (interval,cap) := intervals[script.headD 0 % intervals.length]? | return false
  let cfg : Host.Config FrameInfo lim := {interval,frameCap := cap}
  let mut c : Clock := {}
  let mut h : Host.State FrameInfo lim := {}
  let mut m : Model := {}
  let mut g : Model := {}
  let mut wall := 0
  let mut frames := 0
  for x in script do
    let arg := x / 16
    match x % 16 with
    | 0 | 1 =>
      c := c.arm false
      h := (Host.clock cfg [] h h.clock.now).state
      m := m.arm true false
      g := g.arm false false
    | 2 | 3 | 4 =>
      c := c.arm true
      let out := (Host.clock cfg observer h h.clock.now).take
      if !out.1.isEmpty then return false
      h := out.2.state
      m := m.arm true true
      g := g.arm false true
    | k =>
      wall := wall + (if k == 5 then arg * 3600 * second else arg % 40 * interval / 13 + arg % 3)
      let t := if k == 6 then wall - arg * ms else wall
      let due := c.lastFrame.isSome &&
        (planTracks c (c.gridPace interval) [some (c.animation+1)] ⟨false,none⟩).wakeAt.any (· ≤ max c.now t)
      let (c',info) := c.advance t (c.gridPace interval) cap
      let (m',want) := m.read interval cap true t
      if info != want || info.isSome != due then return false
      let subs := if g.marks.isEmpty then [] else observer
      let planned := subs.isEmpty || (Host.plan cfg subs h false false).wakeAt.any (· ≤ max h.clock.now t)
      let out := (Host.clock cfg subs h t).take
      let (g',seen) := g.read interval cap false t
      if out.1 != seen.toList || (seen.isSome && !planned) then return false
      if subs.isEmpty && Host.plan cfg subs out.2.state false false != ⟨false,none⟩ then return false
      if info.isSome then frames := frames + 1
      c := c'
      m := m'
      h := out.2.state
      g := g'
    if c.now != m.now || c.animation != m.time || c.lastFrame != m.marks.head? then return false
    if h.clock.now != g.now || h.clock.animation != g.time || h.frameAnchor != g.marks.head? then
      return false
    if frames * max 1 interval > c.now then return false
  return true

/-! ## Rates over ten minutes -/

/-- How a simulated host waits and what it publishes. -/
private structure Policy where
  /-- Round each wait up to a whole millisecond, as before task 19.11. -/
  coarse : Bool := false
  /-- Count each deadline from the last frame, as before task 19.11. -/
  chained : Bool := false
  /-- Publish the time of the wake-up, not the grid point. -/
  real : Bool := false

private structure Seen where
  frames : Nat := 0
  /-- Frames of the 60.0988 Hz game with no tick, and with more than one. -/
  empty : Nat := 0
  double : Nat := 0
  ticks : Nat := 0
  /-- Grid points that passed without a frame. -/
  missed : Nat := 0
  /-- Shortest time between two frames. -/
  least : Nat := 1000000000
  final : Clock := {}

/-- One animation for `span` nanoseconds. Wake-ups are late by less than `noise`, and one in
`rare` by up to `stall` more. -/
private def simulate (p : Policy) (interval span noise : Nat) (seed : Nat) (rare : Nat := 0)
    (stall : Nat := 0) : Seen := Id.run do
  let mut rng := Kit.Rng.ofSeed seed
  let mut c := Clock.arm {} true
  -- The published clock of frame observers, beside the anchor.
  let mut shown : Clock := {}
  let mut game : GameLoop.Clock := {}
  let mut seen : Seen := {}
  for _ in [:100000] do
    let pace := if p.chained then interval else c.gridPace interval
    let some wake := (planTracks c pace [some (c.animation+1)] ⟨false,none⟩).wakeAt | return seen
    let some wait := Driver.Loop.remaining c.now [some wake] | return seen
    let wait := if p.coarse then (wait + 999999) / 1000000 * 1000000 else wait
    let (a,next) := rng.next
    let (b,next) := next.next
    let (d,next) := next.next
    rng := next
    let late := a.toNat % max 1 noise + (if rare > 0 && b.toNat % rare == 0 then d.toNat % max 1 stall else 0)
    let now := c.now + wait + late
    if now > span then return {seen with final := c}
    let last := c.lastFrame.getD 0
    let (c',some _) := c.advance now pace 100000000 | return {}
    let (s,info) := if p.real || p.chained then (shown.tick now).frame 100000000
      else (shown.tick now).beat interval 100000000
    let batch := NesShell.advance game info
    -- A millisecond of work, then the loop reads the clock again.
    c := (c'.arm true).tick (now + ms)
    shown := s
    game := batch.clock
    let first := seen.frames == 0
    seen := {seen with
      frames := seen.frames + 1
      ticks := seen.ticks + batch.steps
      empty := seen.empty + (!first && batch.steps == 0).toNat
      double := seen.double + (decide (batch.steps > 1)).toNat
      missed := seen.missed + (now / interval - last / interval - 1)
      least := if first then seen.least else min seen.least (now - last)}
  return seen

private def nes : Nat := NesShell.tickTime 1
private def seeds : List Nat := [1911,60,988]

/-- Late wake-ups shorter than the interval cost nothing: over ten minutes there is a frame at
each of the 36,059 grid points, and one tick in each. -/
private def steady : Bool := seeds.all fun seed =>
  [100000,2*ms,nes-ms].all fun noise =>
    let s := simulate {} nes minutes noise seed
    -- The last grid point may still be waiting for its late wake-up.
    s.frames + 1 ≥ minutes / nes && s.frames ≤ minutes / nes && s.missed == 0 &&
      s.empty == 0 && s.double == 0 && s.ticks + 1 == s.frames

/-- The old timer on the same delays: every one is kept, and the rate falls below 58. -/
private def before : Bool := seeds.all fun seed =>
  let old := simulate {coarse := true,chained := true} nes minutes ms seed
  let fine := simulate {chained := true} nes minutes ms seed
  let grid := simulate {coarse := true} nes minutes ms seed
  old.frames < 58*600 && fine.frames < 59*600 && fine.frames > old.frames &&
    grid.frames + 1 ≥ minutes / nes

/-- Why observers get the grid point: with the time of the wake-up, thousands of frames would
show no tick and as many two. How many depends on the delay of the first frame. -/
private def jitter : Bool :=
  let runs := fun p => seeds.map fun seed => simulate p nes minutes (2*ms) seed
  let real := runs {real := true}
  (real.map (·.empty)).sum > 3000 && (real.map (·.double)).sum > 3000 &&
    (runs {}).all fun s => s.empty == 0 && s.double == 0

/-- Stalls of up to 300 ms. Each gives one late frame and nothing is caught up. Every grid
point has its frame or is counted as missed. A game slower than the frames may show no tick. -/
private def stalls : Bool := seeds.all fun seed =>
  [nes,16666667,8*ms].all fun interval =>
    let s := simulate {} interval minutes (2*ms) seed 50 (300*ms)
    s.missed > 0 && s.final.lastFrame.any (· / interval == s.frames + s.missed) &&
      (s.empty == 0 || interval < nes)

/-- A sleep of hours in the middle: one frame with a capped step, then the grid again. -/
private def suspended : Bool := Id.run do
  let cfg : Host.Config FrameInfo lim := {interval := nes}
  let sample := fun (s : Host.State FrameInfo lim) t => (Host.clock cfg observer s t).take
  let (none_,out) := sample {} 0
  let (first,out) := sample out.state (nes + 3*ms)
  let wake := 9000*second
  let point := wake / nes * nes
  let (one,out) := sample out.state (wake + 5)
  let (early,out) := sample out.state (wake + 6)
  let (back,out) := sample out.state (3*second)
  let plan := Host.plan cfg observer out.state false false
  let (next,out) := sample out.state (point + nes)
  let (last,_) := sample out.state (point + 3*nes - 1)
  let cap := 100*ms
  return none_.isEmpty && first == [⟨0,0⟩] && one == [⟨cap,cap⟩] && early.isEmpty && back.isEmpty &&
    plan == ⟨true,some (point + nes)⟩ && next == [⟨cap+nes,nes⟩] && last == [⟨cap+2*nes,nes⟩]

/-- Two windows and the frame observers that start at different times share each wake-up. -/
private def shared : Bool :=
  let a : Clock := {now := 5*ms,lastFrame := some (2*ms)}
  let b : Clock := {now := 5*ms,lastFrame := some (5*ms)}
  let wake := fun c : Clock => (planTracks c (c.gridPace nes) [some 1] ⟨false,none⟩).wakeAt
  wake a == some nes && wake b == some nes

/-- Exact waits, their form in whole milliseconds, a passed deadline, none, and the longest. -/
private def waits : Bool :=
  let remaining := Driver.Loop.remaining
  let coarse := fun ns => (⟨some ns,0,false,false,false,false⟩ : Driver.Loop.Plan).timeoutMs
  remaining 100 [none,some 350,some 250] == some 150 && remaining 100 [some 50] == some 0 &&
    remaining 100 [none] == none && remaining 0 [] == none &&
    remaining 0 [some (minutes*second)] == some Driver.Loop.longestWait &&
    coarse 0 == some 0 && coarse 1 == some 1 && coarse 1000000 == some 1 &&
    coarse 1000001 == some 2 && coarse Driver.Loop.longestWait == some 0x7fffffff

/-- Random readings against the model, ten simulated minutes at 60.0988 Hz, stalls, sleep. -/
def suite : Suite where
  name := "app.cadence"
  run := do
    let a ← Kit.check "readings, jumps, stops and starts" (.listOf 150 (.nat 100000)) agrees 1500
    let b ← expect "R-NES-1 every grid point for ten minutes" steady
    let c ← expect "the old timer falls behind" before
    let d ← expect "R-NES-2 one tick in each frame" jitter
    let e ← expect "stalls without catch-up" stalls
    let f ← expect "suspension and clock regression" suspended
    let g ← expect "one wake-up for all windows" shared
    let h ← expect "exact waits" waits
    return a+b+c+d+e+f+g+h

end Tests.App.Cadence
