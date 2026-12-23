import LeanGtk.App.Fast.Vsync

/-! # Frame pacing from display notifications (Plan.md §4.7 V-9, §4.8 A-4, A-5) -/

namespace LeanGtk.Spec
open Scheduler Vsync

/-- Totals over a run. An answer is a notification with the serial of the outstanding
request. A synced frame is one that used a ready answer. -/
structure VsyncTally where
  requests : Nat := 0
  answers : Nat := 0
  synced : Nat := 0
  frames : Nat := 0

/-- Does this input answer the outstanding request? -/
def vsyncAnswers (s : Vsync.State) : Input → Bool
  | .notice n _ => s.pacer.waiting.any (·.1 == n.serial)
  | _ => false

/-- Count one step. -/
def VsyncTally.add (t : VsyncTally) (s : Vsync.State) (i : Input) (o : Output) : VsyncTally :=
  { requests := t.requests + o.request.isSome.toNat
    answers := t.answers + (vsyncAnswers s i).toNat
    synced := t.synced + (s.pacer.ready && o.frame.isSome).toNat
    frames := t.frames + o.frame.isSome.toNat }

/-- Count a run of any inputs. -/
def vsyncTally (cfg : Vsync.Config) (s : Vsync.State) (t : VsyncTally) :
    List Input → Vsync.State × VsyncTally
  | [] => (s,t)
  | i :: rest =>
    let (next,out) := step cfg s i
    vsyncTally cfg next (t.add s i out) rest

/-- PRIMARY SPEC
A-5. At most one notification is outstanding, and at most one frame uses each. Over any
inputs from the start, the requests are exactly the answered ones plus the one still
waiting, if any. The frames that used an answer, plus an answer kept ready, are no more than
the answers. -/
def vsync_single : Prop :=
  ∀ (cfg : Vsync.Config) (inputs : List Input),
    let (s,t) := vsyncTally cfg {} {} inputs
    t.requests = t.answers + s.pacer.waiting.isSome.toNat ∧
    t.synced + s.pacer.ready.toNat ≤ t.answers

/-- PRIMARY SPEC
A-5. No burst. Over any inputs, including forged, early and repeated notifications and
clock readings that jump back, every frame uses up something of its own in the host time that
has passed: the shortest frame time if it used an answer, and a grid point of the timer if it
did not. So a stretch of time has at most one frame without an answer for each whole interval
in it, plus one. Such a frame comes no earlier than the first grid point after the frame
before. -/
def vsync_rate : Prop :=
  (∀ (cfg : Vsync.Config) (s : Vsync.State) (inputs : List Input),
    let start := s.clock.lastFrame.getD s.clock.now
    let (final,t) := vsyncTally cfg s {} inputs
    start ≤ s.clock.now → ∃ timed, t.frames = t.synced + timed ∧
      start + t.synced * cfg.least + timed ≤ final.clock.now ∧
      gridPoint cfg.interval start + timed * max 1 cfg.interval ≤
        gridPoint cfg.interval final.clock.now ∧
      timed ≤ (final.clock.now - start) / max 1 cfg.interval + 1) ∧
  (∀ (cfg : Vsync.Config) (s : Vsync.State) (i : Input) (anchor : Instant),
    s.clock.lastFrame = some anchor → (step cfg s i).2.frame.isSome → s.pacer.ready = false →
      gridPoint cfg.interval anchor + max 1 cfg.interval ≤ (step cfg s i).1.clock.now)

/-- PRIMARY SPEC
V-9, A-5. No stall. While something animates, a clock reading at the wake-up time or later
starts a frame, an earlier one does not, and the wake-up time is never more than the limit
after the last frame, whatever notifications came or failed to come. It is the time at which
the ordinary scheduler wakes for this pace. -/
def vsync_progress : Prop :=
  ∀ (cfg : Vsync.Config) (s : Vsync.State) (anchor : Instant), s.clock.lastFrame = some anchor →
    ∃ w, wake cfg s = some w ∧ w ≤ max s.clock.now (anchor + cfg.limit) ∧
      (∀ lim (μ : Type), (plan (lim := lim) (μ := μ) s.clock (s.pacer.pace cfg s.clock)
        {animating := true} {}).wakeAt = some w) ∧
      ∀ sample, (step cfg s (.clock sample)).2.frame.isSome ↔ w ≤ max s.clock.now sample

/-- PRIMARY SPEC
V-9. Idle means no work. When nothing animates there is no wake-up, and no input other than
the start of an animation gives a frame or a request, or ends the idle state. The end of the
last animation makes the clock idle at once. -/
def vsync_idle : Prop :=
  ∀ (cfg : Vsync.Config) (s : Vsync.State),
    (step cfg s (.arm false)).1.clock.lastFrame = none ∧
    (step cfg s (.arm false)).2 = {} ∧
    (s.clock.lastFrame = none → wake cfg s = none ∧
      ∀ i, i ≠ .arm true → (step cfg s i).2 = {} ∧ (step cfg s i).1.clock.lastFrame = none)

/-- PRIMARY SPEC
A-4. Host time and animation time never run backwards, whatever the notifications say. Only a
frame moves animation time, by exactly the published delta, which is at most the cap. -/
def vsync_time : Prop :=
  ∀ (cfg : Vsync.Config) (s : Vsync.State) (i : Input),
    let (next,out) := step cfg s i
    s.clock.now ≤ next.clock.now ∧
    match out.frame with
    | none => next.clock.animation = s.clock.animation
    | some f => f.time = next.clock.animation ∧ f.time = s.clock.animation + f.delta ∧
        f.delta ≤ cfg.cap

/-- PRIMARY SPEC
A-5. The fallback is exactly the timer schedule. First, if the extension is never offered,
every frame and clock state of a run equals that of `Clock.advance` and `Clock.arm`,
whatever notifications are forged, and nothing is requested. Second, the same holds with the
extension if no notification ever arrives, from any state where none is ready or trusted, as
at the start. Third, a frame that had to start without its awaited notification leads to such
a state, and so do a refusal and an answer that comes after the limit. -/
def vsync_timer : Prop :=
  (∀ (cfg : Vsync.Config) (c : Clock) (inputs : List Input), .offer ∉ inputs →
    let (s,outs) := Vsync.run cfg {clock := c} inputs
    timerRun cfg c inputs = (s.clock,outs.map Output.frame) ∧ ∀ o ∈ outs, o.request = none) ∧
  (∀ (cfg : Vsync.Config) (s : Vsync.State) (inputs : List Input),
    s.pacer.ready = false → s.pacer.prompt = false → (∀ n t, .notice n t ∉ inputs) →
    let (final,outs) := Vsync.run cfg s inputs
    timerRun cfg s.clock inputs = (final.clock,outs.map Output.frame)) ∧
  (∀ (cfg : Vsync.Config) (s : Vsync.State) (i : Input),
    (s.pacer.ready = false ∧ s.pacer.waiting.isSome ∧ (step cfg s i).2.frame.isSome) ∨
      i = .refuse ∨
      (∃ n t serial since, i = .notice n t ∧ s.pacer.waiting = some (serial,since) ∧
        n.serial = serial ∧ since + cfg.limit < max s.clock.now t) →
    (step cfg s i).1.pacer.ready = false ∧ (step cfg s i).1.pacer.prompt = false)

/-- PRIMARY SPEC
B-6, A-5. The server's refresh count and time stamp influence nothing, so no wrap-around, jump
or hostile value can. A notification with another serial than the outstanding request, or
without one, is no more than a clock reading that starts no frame. In particular a second
copy of an accepted notification is ignored. -/
def vsync_counters : Prop :=
  ∀ (cfg : Vsync.Config) (s : Vsync.State) (n : Notice) (sample : Instant),
    (∀ msc ust, step cfg s (.notice {n with msc,ust} sample) = step cfg s (.notice n sample)) ∧
    (vsyncAnswers s (.notice n sample) = false →
      step cfg s (.notice n sample) = ({s with clock := s.clock.tick sample},{})) ∧
    (∀ copy again, let next := (step cfg s (.notice n sample)).1
      copy.serial = n.serial →
      step cfg next (.notice copy again) = ({next with clock := next.clock.tick again},{}))

end LeanGtk.Spec
