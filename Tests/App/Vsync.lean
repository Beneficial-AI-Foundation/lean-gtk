import LeanGtk.App.Fast.Vsync
import LeanGtk.App.NesShell
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Vsync clock against a history model and simulated displays (Plan.md §4.7 V-9, §4.8 A-4, A-5) -/

namespace Tests.App.Vsync
open LeanGtk LeanGtk.Vsync

private def ms : Nat := 1000000

/-- The reference keeps lists of what happened and derives every decision from them. -/
private structure Model where
  now : Nat := 0
  /-- Times of the frames and of the start of the current animation, latest first. -/
  anchors : List Nat := []
  running : Bool := false
  offered : Bool := false
  time : Nat := 0
  /-- Requests, latest first: serial, time, and the answer if any (arrived in time, used). -/
  asked : List (UInt32 × Nat × Option (Bool × Bool)) := []
  /-- The latest request was given up on, or the extension was refused after it. -/
  given : Bool := false

private def Model.outstanding (m : Model) : Bool := match m.asked with
  | (_,_,none) :: _ => true
  | _ => false

private def Model.fresh (m : Model) : Bool := match m.asked with
  | (_,_,some (true,false)) :: _ => m.running
  | _ => false

/-- The answer before the outstanding request came in time and nothing went wrong since. -/
private def Model.trusts (m : Model) : Bool := !m.given && match m.asked with
  | (_,_,none) :: (_,_,some (inTime,_)) :: _ => inTime
  | _ => false

private def Model.use (m : Model) : Model := match m.asked with
  | (s,t,some (inTime,_)) :: rest => {m with asked := (s,t,some (inTime,true)) :: rest}
  | _ => m

private def Model.step (cfg : Vsync.Config) (m : Model) : Input → Model × Output
  | .offer => ({m with offered := true},{})
  | .refuse => ({m.use with offered := false,given := true},{})
  | .notice n t =>
    let m := {m with now := max m.now t}
    match m.asked with
    | (s,at_,none) :: rest =>
      if s != n.serial then (m,{}) else
        let inTime := m.now ≤ at_ + max (max 1 cfg.interval) cfg.patience
        ({m with asked := (s,at_,some (inTime,!m.running)) :: rest,given := false},{})
    | _ => (m,{})
  | .arm false => ({m.use with running := false},{})
  | .arm true =>
    let m := if m.running then m else {m with running := true,anchors := m.now :: m.anchors}
    if !m.offered || m.outstanding || m.fresh then (m,{}) else
      let serial := match m.asked with | (s,_) :: _ => s+1 | [] => 1
      ({m with asked := (serial,m.now,none) :: m.asked},{request := some serial})
  | .clock t =>
    let m := {m with now := max m.now t}
    if !m.running then (m,{}) else
      let last := m.anchors.headD m.now
      let period := max 1 cfg.interval
      -- The timer is due at the first multiple of the interval after the last frame.
      let due := if m.fresh then last + max 1 (min cfg.floor cfg.interval)
        else if m.trusts then last + max period cfg.patience else (last/period + 1)*period
      if m.now < due then (m,{}) else
        let delta := min cfg.cap (m.now - last)
        let info : FrameInfo := ⟨m.time+delta,delta⟩
        let m := if m.fresh then m.use else if m.outstanding then {m with given := true} else m
        ({m with anchors := m.now :: m.anchors,time := info.time},{frame := some info})

private def configs : List Vsync.Config := [{},
  {interval := NesShell.tickTime 1},{interval := 0},{floor := 100*ms,patience := 0},
  {cap := 5*ms},{interval := 8*ms,floor := 0,patience := 9*ms}]

/-- Random arrival, loss, repetition, reordering, foreign serials and clock jumps. The server
values are arbitrary. After every input the clock agrees with the model. -/
private def agrees (script : List Nat) : Bool := Id.run do
  let some cfg := configs[script.headD 0 % configs.length]? | return false
  let mut s : Vsync.State := {}
  let mut m : Model := {}
  let mut wall := 0
  let mut synced := 0
  let mut timed := 0
  for x in script do
    let arg := x / 32
    let hostile := (arg*0x9e3779b97f4a7c15).toUInt64
    let notice := fun serial => (⟨serial,hostile,hostile ^^^ 0xffffffffffffffff⟩ : Notice)
    wall := wall + (arg % 97) * ms / 8
    let input := match x % 32 with
      | 0 => Input.refuse
      | 1 | 2 | 3 => .offer
      | 4 | 5 => .arm false
      | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => .arm true
      | 14 | 15 | 16 | 17 | 18 | 19 => .notice (notice s.pacer.serial) wall
      | 20 => .notice (notice (s.pacer.serial - (arg % 5).toUInt32)) wall
      | 21 => .notice (notice hostile.toUInt32) (wall - arg*ms)
      | 22 => .clock (wall - arg*ms)
      | 23 => .clock (wall + arg*ms)
      | _ => .clock wall
    let before := s
    let (s',out) := Vsync.step cfg s input
    let (m',want) := m.step cfg input
    if out != want || s'.clock.now != m'.now || s'.clock.animation != m'.time ||
        s'.clock.lastFrame != (if m'.running then m'.anchors.head? else none) then return false
    if let .clock t := input then
      let due := (Vsync.wake cfg before).any (· ≤ max before.clock.now t)
      if due != out.frame.isSome then return false
    if (Vsync.wake cfg s').isSome != m'.running then return false
    if out.frame.isSome then
      if before.pacer.ready then synced := synced + 1 else timed := timed + 1
    if synced * cfg.least + timed > s'.clock.now || timed * max 1 cfg.interval > s'.clock.now then
      return false
    s := s'
    m := m'
  return true

/-- A display and a host loop in simulated time. -/
private structure World where
  /-- Time between refreshes. Zero answers every request at once. -/
  period : Nat
  /-- Largest delay of an answer, drawn per notification. -/
  noise : Nat := 0
  /-- Host work after the start of a frame. The next request goes out after it. -/
  work : Nat := 1*ms
  /-- The server offers the extension. -/
  offers : Bool := true
  /-- Answers stop after this many. -/
  answers : Nat := 1000000000

private structure Seen where
  times : Array Nat := #[]
  infos : Array FrameInfo := #[]
  requests : Nat := 0
  wakes : Nat := 0

/-- Run for `span` nanoseconds with one animation that never ends. -/
private def simulate (cfg : Vsync.Config) (w : World) (span : Nat) (seed : Nat := 193) :
    Seen := Id.run do
  let mut rng := Kit.Rng.ofSeed seed
  let mut s : Vsync.State := {}
  if w.offers then s := (Vsync.step cfg s .offer).1
  let mut seen : Seen := {}
  let mut mail : Option (Nat × Notice) := none
  let mut sent := 0
  let mut now := 0
  let mut arm := true
  for _ in [:400000] do
    if arm then
      let (next,out) := Vsync.step cfg s (.arm true)
      s := next
      arm := false
      if let some serial := out.request then
        seen := {seen with requests := seen.requests + 1}
        if sent < w.answers then
          let (r,rest) := rng.next
          rng := rest
          let at_ := if w.period == 0 then now else (now/w.period + 1)*w.period
          mail := some (at_ + (if w.noise == 0 then 0 else r.toNat % w.noise),⟨serial,r,r⟩)
          sent := sent + 1
    let some wake := Vsync.wake cfg s | return seen
    let (at_,input) := match mail with
      | some (t,n) => if t ≤ wake then (t,Input.notice n (max now t)) else (wake,.clock (max now wake))
      | none => (wake,.clock (max now wake))
    now := max now at_
    if now > span then return seen
    if input matches .notice .. then mail := none
    let (next,out) := Vsync.step cfg s input
    s := next
    seen := {seen with wakes := seen.wakes + 1}
    if let some info := out.frame then
      seen := {seen with times := seen.times.push now,infos := seen.infos.push info}
      now := now + w.work
      s := {s with clock := s.clock.tick now}
      arm := true
  return seen

private def gaps (s : Seen) : Array Nat := (Array.range (s.times.size-1)).map fun i =>
  s.times.getD (i+1) 0 - s.times.getD i 0

private def second : Nat := 1000*ms
private def hz60 : Nat := 16666667

private def displays : Bool := Id.run do
  let cfg : Vsync.Config := {}
  let timer := simulate cfg {period := hz60,offers := false} (10*second)
  -- 60 Hz with late delivery: one frame per refresh.
  let a := simulate cfg {period := hz60,noise := 3*ms} (10*second)
  if a.times.size < 597 || a.times.size > 601 then return false
  if (gaps a).toList.drop 3 |>.any (fun g => g < hz60 - 3*ms || g > hz60 + 3*ms) then return false
  -- 144 Hz: every refresh. 30 Hz: every refresh, with no timer frame between.
  let b := simulate cfg {period := second/144} (10*second)
  if b.times.size < 1430 || b.times.size > 1441 then return false
  let c := simulate cfg {period := second/30} (10*second)
  if c.times.size < 299 || c.times.size > 304 then return false
  -- Once a second, never, or after a while no more: the timer, exactly or after one limit.
  let d := simulate cfg {period := second} (10*second)
  let e := simulate cfg {period := hz60,answers := 0} (10*second)
  if d.times != timer.times || e.times != timer.times || e.requests != 1 then return false
  let f := simulate cfg {period := hz60,answers := 100} (10*second)
  if ((gaps f).filter (· > 17*ms)).size != 1 || (gaps f).any (· > cfg.limit) then return false
  -- Answers at once are held to the shortest frame time.
  let g := simulate cfg {period := 0} (10*second)
  return !(gaps g).any (· < cfg.least) && g.times.size ≤ 10*second/cfg.least &&
    timer.infos == e.infos && timer.requests == 0

/-- Logical ticks of the 60.0988 Hz game in each frame. -/
private def ticks (s : Seen) : Array Nat := Id.run do
  let mut clock : GameLoop.Clock := {}
  let mut out := #[]
  for info in s.infos do
    let batch := NesShell.advance clock info
    clock := batch.clock
    out := out.push batch.steps
  return out

/-- R-NES-1 on a 60 Hz display: each refresh shows one frame, and once in about ten seconds
one frame runs two ticks. Nothing is lost over a minute. -/
private def console : Bool :=
  let cfg : Vsync.Config := {interval := NesShell.tickTime 1}
  let n := ticks (simulate cfg {period := hz60} (60*second))
  let rest := n.toList.drop 3
  let doubled := (rest.filter (· == 2)).length
  n.size ≥ 3597 && n.size ≤ 3602 && rest.all (fun k => k == 1 || k == 2) &&
    doubled ≥ 5 && doubled ≤ 7 && n.foldl (·+·) 0 ≥ 3603 && n.foldl (·+·) 0 ≤ 3608

private def quiet : Bool := Id.run do
  let cfg : Vsync.Config := {}
  let (s,_) := Vsync.run cfg {} [.offer,.arm true,.notice ⟨1,5,5⟩ (3*ms),.clock (9*ms)]
  let (s,out) := Vsync.run cfg s [.arm true,.arm false]
  if out != [{request := some 2},{}] || (Vsync.wake cfg s).isSome then return false
  -- The last answer arrives in the idle state. Hours later nothing is stale.
  let (s,out) := Vsync.run cfg s [.notice ⟨2,6,6⟩ (17*ms),.clock (4000*second),.notice ⟨2,6,6⟩ 0]
  if out.any (· != {}) || (Vsync.wake cfg s).isSome || s.pacer.ready then return false
  let (s,out) := Vsync.step cfg s (.arm true)
  -- Serials wrap without a special case.
  let t := {s with pacer.serial := 0xffffffff,pacer.waiting := none}
  return out == {request := some 3} && Vsync.wake cfg s == some (4000*second + cfg.limit) &&
    (Vsync.step cfg t (.arm true)).2.request == some 0

/-- History model, simulated displays, the 60.0988 Hz game and idle. -/
def suite : Suite where
  name := "app.vsync"
  run := do
    let a ← Kit.check "arrival, loss, repetition, order and clock jumps" (.listOf 120 (.nat 100000))
      agrees 1500
    let b ← expect "60, 144, 30 and 1 Hz, silent, failing and instant displays" displays
    let c ← expect "60.0988 Hz game on a 60 Hz display" console
    let d ← expect "idle, stale answers and serial wrap" quiet
    return a+b+c+d

end Tests.App.Vsync
