import LeanGtk.App.Scheduler

/-!
# Opt-in frame pacing from display notifications (Plan.md §3.3, §4.7 V-9, §4.8 A-4, A-5, §8.4 "present")

The timer schedule starts a frame one interval after the last one. A display server can
instead say when a refresh has happened. `Pacer` asks for one such notification at a time and
turns the answers into a *pace*: how long after the last frame the next one may start. The
frame itself is always `Scheduler.Clock.advance` at that pace, so animation time obeys the
same rules as on the timer.

1. No answer is ready, and the last one did not come in time (or there never was one): the
   pace leads to the next grid point of the interval. This is exactly the timer.
2. The last answer came in time and another is awaited: wait for it, but no longer than
   `Config.limit` after the last frame.
3. An answer is ready: start now, but no sooner than `Config.least` after the last frame.

An answer that comes later than the limit leaves the clock on the timer, and the next request
is only a probe. A server that answers once a second, as some do for a hidden window, thus
never slows an animation down.

The server's counters (`msc`, `ust`) never influence a decision. A refresh is asked for as
"the next one", which needs no counter, and `ust` belongs to a clock that need not be ours.
Only the serial that we chose ourselves is compared, and all times are readings of the host.
-/

namespace LeanGtk.Vsync
open Scheduler

/-- Durations in nanoseconds. The interval and the cap are those of the timer schedule. -/
structure Config where
  interval : Duration := 16666667
  cap : Duration := 100000000
  /-- Shortest time between two frames. An answer that comes sooner waits for the rest. -/
  floor : Duration := interval / 4
  /-- Longest wait for an answer before the timer takes over. -/
  patience : Duration := 3 * interval
  deriving Repr, DecidableEq

/-- Shortest time between frames in every mode. Never zero, never above the interval. -/
def Config.least (cfg : Config) : Duration := max 1 (min cfg.floor cfg.interval)

/-- Longest time between frames in every mode. Never below the interval. -/
def Config.limit (cfg : Config) : Duration := max (max 1 cfg.interval) cfg.patience

/-- One answer: our serial, and the server's refresh count and time stamp. -/
structure Notice where
  serial : UInt32
  msc : UInt64 := 0
  ust : UInt64 := 0
  deriving Repr, DecidableEq

/-- The state of the conversation with the server, apart from any clock. -/
structure Pacer where
  /-- Notifications may be requested. -/
  offered : Bool := false
  /-- The last answer came in time. -/
  prompt : Bool := false
  /-- The unanswered request and the host time at which it was made. -/
  waiting : Option (UInt32 × Instant) := none
  /-- An answer has arrived and no frame has used it yet. -/
  ready : Bool := false
  /-- Serial of the latest request. -/
  serial : UInt32 := 0
  deriving Repr, DecidableEq

namespace Pacer

/-- The display decides about the next frame: an answer is ready, or a trusted one is awaited.
Otherwise the timer does. -/
def leads (p : Pacer) : Bool := p.ready || (p.prompt && p.waiting.isSome)

/-- Time from the last frame of this clock to the next one, as things stand. -/
def pace (cfg : Config) (c : Clock) (p : Pacer) : Duration :=
  if p.ready then cfg.least
  else if p.prompt && p.waiting.isSome then cfg.limit
  else c.gridPace cfg.interval

/-- A frame starts. It uses up a ready answer. Without one, an awaited answer is late. -/
def frame (p : Pacer) : Pacer :=
  if p.ready then {p with ready := false}
  else if p.waiting.isSome then {p with prompt := false}
  else p

/-- Take an answer to the outstanding request, and ignore any other. With nothing animating
it ends the request and has no further effect. -/
def answer (cfg : Config) (animating : Bool) (now : Instant) (n : Notice) (p : Pacer) : Pacer :=
  match p.waiting with
  | none => p
  | some (serial,since) =>
    if n.serial = serial then
      let prompt := decide (now ≤ since + cfg.limit)
      {p with waiting := none,prompt,ready := prompt && animating}
    else p

/-- Request one notification unless one is outstanding or ready. -/
def ask (now : Instant) (p : Pacer) : Pacer × Option UInt32 :=
  if p.offered && p.waiting.isNone && !p.ready then
    let serial := p.serial + 1
    ({p with serial,waiting := some (serial,now)},some serial)
  else (p,none)

/-- Follow a change of demand after a publication. -/
def arm (now : Instant) (animating : Bool) (p : Pacer) : Pacer × Option UInt32 :=
  if animating then p.ask now else ({p with ready := false},none)

/-- The server refused a request or the event selection. Go back to the timer. A request
that may still be answered stays on record, so that a later offer cannot double it. -/
def refuse (p : Pacer) : Pacer := {p with offered := false,prompt := false,ready := false}

end Pacer

/-- The presentation clock of the timer schedule with a pacer beside it. -/
structure State where
  clock : Clock := {}
  pacer : Pacer := {}
  deriving Repr, DecidableEq

/-- What the host reports. Times are its own clock readings. -/
inductive Input where
  /-- The extension is negotiated and the events are selected. -/
  | offer
  /-- The server refused a request. -/
  | refuse
  /-- An ordinary clock reading, which may start a frame. -/
  | clock (sample : Instant)
  /-- A decoded notification and the time at which it was read. -/
  | notice (n : Notice) (sample : Instant)
  /-- After a publication: does anything animate? -/
  | arm (animating : Bool)
  deriving Repr, DecidableEq

/-- A frame to prepare now, and the serial of a notification to request now. -/
structure Output where
  frame : Option FrameInfo := none
  request : Option UInt32 := none
  deriving Repr, DecidableEq

/-- One host input. Only a clock reading starts a frame. Only `arm` makes a request. -/
def step (cfg : Config) (s : State) : Input → State × Output
  | .offer => ({s with pacer.offered := true},{})
  | .refuse => ({s with pacer := s.pacer.refuse},{})
  | .clock sample =>
    let (clock,frame) := s.clock.advance sample (s.pacer.pace cfg s.clock) cfg.cap
    ({clock,pacer := if frame.isSome then s.pacer.frame else s.pacer},{frame})
  | .notice n sample =>
    let clock := s.clock.tick sample
    ({clock,pacer := s.pacer.answer cfg clock.lastFrame.isSome clock.now n},{})
  | .arm animating =>
    let clock := s.clock.arm animating
    let (pacer,request) := s.pacer.arm clock.now animating
    ({clock,pacer},{request})

/-- When to read the clock next. Nothing to do means no wake-up. -/
def wake (cfg : Config) (s : State) : Option Instant :=
  s.clock.lastFrame.map fun anchor => max s.clock.now (anchor + max 1 (s.pacer.pace cfg s.clock))

/-- Replay inputs, collecting every output in order. -/
def run (cfg : Config) (s : State) : List Input → State × List Output
  | [] => (s,[])
  | i :: rest =>
    let (next,out) := step cfg s i
    let (last,outs) := run cfg next rest
    (last,out :: outs)

/-- The timer schedule on the same inputs, for comparison. Notifications only tell the time. -/
def timerStep (cfg : Config) (c : Clock) : Input → Clock × Option FrameInfo
  | .clock sample => c.advance sample (c.gridPace cfg.interval) cfg.cap
  | .notice _ sample => (c.tick sample,none)
  | .arm animating => (c.arm animating,none)
  | .offer | .refuse => (c,none)

/-- Replay the timer schedule, collecting the frame of every input. -/
def timerRun (cfg : Config) (c : Clock) : List Input → Clock × List (Option FrameInfo)
  | [] => (c,[])
  | i :: rest =>
    let (next,out) := timerStep cfg c i
    let (last,outs) := timerRun cfg next rest
    (last,out :: outs)

/-- What a host loop keeps for one connection: this clock beside the clocks of the runtime. It
decides, and `Scheduler.Drive` tells the runtime. -/
structure Link where
  cfg : Config
  state : State := {}
  deriving Repr, DecidableEq

namespace Link

/-- Feed one input. -/
def step (l : Link) (i : Input) : Link × Output :=
  let (state,out) := Vsync.step l.cfg l.state i
  ({l with state},out)

/-- Another window answers from now on. Nothing of the old conversation counts. -/
def restart (l : Link) : Link := {l with state.pacer := {}}

/-- A clock reading, and what the runtime's clocks do with it. While the timer decides, they
follow the grid by themselves. -/
def clock (l : Link) (sample : Instant) : Link × Drive :=
  let (next,out) := l.step (.clock sample)
  (next,if !l.state.pacer.leads then .resume else if out.frame.isSome then .now else .hold)

/-- What can happen to the clock of a connection: any inputs in any order, and new
conversations. Nothing else ever changes it. -/
inductive Run : Link → Link → Prop where
  | refl (l : Link) : Run l l
  | step {l m : Link} (run : Run l m) (i : Input) : Run l (m.step i).1
  | restart {l m : Link} (run : Run l m) : Run l m.restart

/-- Runs can be joined. -/
theorem Run.trans {l m n : Link} (a : Run l m) (b : Run m n) : Run l n := by
  induction b with
  | refl => exact a
  | step _ i ih => exact ih.step i
  | restart _ ih => exact ih.restart

/-- A loop without the switch stays without it. With it, its clock makes a run. -/
def Follows : Option Link → Option Link → Prop
  | none,none => True
  | some l,some m => Run l m
  | _,_ => False

/-- Nothing happened. -/
theorem Follows.refl : (l : Option Link) → Follows l l
  | none => trivial
  | some l => Run.refl l

/-- Parts of a turn can be joined. -/
theorem Follows.trans {a b c : Option Link} (x : Follows a b) (y : Follows b c) : Follows a c := by
  cases a <;> cases b <;> cases c <;> simp only [Follows] at * <;> try contradiction
  exact x.trans y

/-- One input. -/
theorem Follows.input (l : Option Link) (i : Input) : Follows l (l.map fun v => (v.step i).1) := by
  cases l with
  | none => trivial
  | some l => exact (Run.refl l).step i

/-- One new conversation. -/
theorem Follows.again (l : Option Link) : Follows l (l.map Link.restart) := by
  cases l with
  | none => trivial
  | some l => exact (Run.refl l).restart

end Link

end LeanGtk.Vsync
