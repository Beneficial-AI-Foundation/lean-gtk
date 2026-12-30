import LeanGtk.Backend.X11.Multi

/-! # Vsync pacing in the X11 loop (Plan.md §1.4 R-NES-8, §4.7 V-9, §4.8 A-4, A-5) -/

namespace LeanGtk.Spec
open Scheduler X11 X11.Wire

/-- PRIMARY SPEC
A-5, R-NES-8. The loop's pacer follows `Vsync.step`. Whatever a turn does, with any input from
the server, the host or the application, the frame clock of the connection changes only by inputs
of `Vsync.step` and by new conversations after a change of the asked window. So `vsync_single`,
`vsync_rate` and the other statements about any inputs hold for each conversation. A loop without
the switch never gets such a clock. -/
def vsync_loop_follows : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (s t : Multi.State σ μ ε ρ lim) (i : Multi.Input μ ρ)
    (out : Multi.Output μ ε), Multi.step s i = .ok (t,out) →
    (s.vsync = none → t.vsync = none) ∧
    ∀ l, s.vsync = some l → ∃ m, t.vsync = some m ∧ Vsync.Link.Run l m

/-- PRIMARY SPEC
A-5, R-NES-8. Switched off means unchanged. A new loop is switched off, and switching it off
changes nothing. While it is off, each place where a turn could differ does what it did before the switch
existed: packets are read by `receiveBatches` and answer nothing, a clock reading passes the
runtime on untouched, a publication requests nothing, and the wake-up time is that of the plan.
A turn cannot switch it on.

This is about every start on X11: the ordinary one, the one with IBus, and both of a restricted application. -/
def vsync_loop_off : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits},
    (∀ (p : Program σ μ ε ρ) (cfg : Backend.Config μ lim) (name data : ByteArray)
      (mode : Runtime.Mode μ) (now : Instant) (s : Multi.State σ μ ε ρ lim) (out : Multi.Output μ ε),
      Multi.start p cfg name data mode now = .ok (s,out) ∨
        (∃ address uid timeout, Multi.startWithInputMethod p cfg address uid name data mode now timeout = .ok (s,out)) ∨
        (∃ profile access, Multi.startProfile profile access p cfg name data mode now = .ok (s,out)) →
      s.vsync = none ∧ s.pace false = s) ∧
    ∀ s : Multi.State σ μ ε ρ lim, s.vsync = none →
      (∀ wire r, s.receive wire r = (·,none) <$> wire.receiveBatches r) ∧ s.hear none = s ∧
      s.relink = s ∧
      (∀ rt, s.arm rt = .ok s ∧ s.wake rt = (Windows.plan rt).wakeAt ∧
        ∀ time, s.timed rt time = (s,rt)) ∧
      ∀ i t out, Multi.step s i = .ok (t,out) → t.vsync = none

/-- PRIMARY SPEC
V-9, A-5. No stall when an answer is missing. While the display leads and something animates, the
loop wakes up by the limit after the last frame at the latest. A clock reading from then on starts
a frame, and an earlier one starts none. If that frame had to start without its answer, the
display no longer leads. While it does not lead, wake-up times are those of the ordinary plan and
the runtime's own grid decides. -/
def vsync_loop_progress : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (s : Multi.State σ μ ε ρ lim)
    (rt : Windows.Machine σ μ ε ρ lim) (l : Vsync.Link), s.vsync = some l →
    (l.state.pacer.leads = false → s.wake rt = (Windows.plan rt).wakeAt ∧
      ∀ time, (l.clock time).2 = .resume) ∧
    (l.state.pacer.leads = true → ∀ anchor, l.state.clock.lastFrame = some anchor →
      ∃ due wake, due ≤ max l.state.clock.now (anchor + l.cfg.limit) ∧
        s.wake rt = some wake ∧ wake ≤ due ∧
        ∀ time, (l.clock time).2 = (if due ≤ max l.state.clock.now time then .now else .hold) ∧
          (due ≤ max l.state.clock.now time → l.state.pacer.ready = false →
            (l.clock time).1.state.pacer.leads = false)) ∧
    ∀ time m, s.relink.vsync = some m → s.timed rt time =
      ({s.relink with vsync := some (m.clock time).1},{rt with drive := (m.clock time).2})

/-- PRIMARY SPEC
V-9. An idle application asks for nothing. If nothing animates after a publication, the loop
queues no request, and the pacer adds no wake-up time to the ordinary ones. -/
def vsync_loop_idle : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (s t : Multi.State σ μ ε ρ lim)
    (rt : Windows.Machine σ μ ε ρ lim), rt.busy = false → Windows.animating rt = false →
    s.arm rt = .ok t → t.session = s.session ∧
    (∀ l, t.vsync = some l → l.state.clock.lastFrame = none ∧ l.state.pacer.ready = false ∧
      Vsync.wake l.cfg l.state = none) ∧
    (t.wake rt = (Windows.plan rt).wakeAt ∨ t.wake rt = (Windows.otherPlan rt).wakeAt)

/-- PRIMARY SPEC
B-6, R-NES-8. A refusal costs only the pacing. A paced connection reads each packet as an
ordinary one does, with one exception: an error for a request of the negotiated extension. That
leaves the connection open and ends the pacing. An answer comes only from an event that the
bounded decoder accepted and that is addressed to the asked window. When no window is asked any
more, the timer leads from the next turn on. -/
def vsync_loop_errors : Prop :=
  (∀ {lim : Limits} (s : MultiSession.State lim) (r : Bytes.Reader) (p : MultiSession.Batched lim)
    (answer : Option Vsync.Notice), s.receivePaced r = .ok (p,answer) →
    ((s.receiveBatches r = .ok p) ∨ ∃ u d err ext events next,
      s.receiveBatches r = .ok (.ready u (.response d) events next) ∧
      d.response = .error err ∧ s.client.present.extension? = some ext ∧
      d.entry.opcode = ext.opcode ∧
      p = .ready (s.unpaced u.client d.state.acknowledged) (.response d) [] next) ∧
    ∀ n, answer = some n → ∃ x event next, s.ticker = some x ∧
      ServerEvent.read lim r = .ok (event,next) ∧ x.ticker.notice? event = some n) ∧
  (∀ {lim : Limits} (s : MultiSession.State lim) (client : Client.State lim) (serial : Nat),
    let t := s.unpaced client serial
    t.client.closed = false ∧ t.pacing = false ∧ t.ticker = none ∧ t.pacable?.isNone ∧
    t.slots = s.slots ∧ ∀ n, t.requestRefresh n = .ok t) ∧
  ∀ {σ μ ε ρ : Type} {lim : Limits} (s : Multi.State σ μ ε ρ lim) (l : Vsync.Link),
    s.vsync = some l → s.session.bind (·.ticker) = none → s.asked.isSome →
      s.relink.vsync = some l.restart ∧ l.restart.state.pacer.leads = false

/-- PRIMARY SPEC
A-4. A frame that the display started publishes the time of the host, not a grid point, so
frames on a fast display have different times. A reading that starts no frame only moves the
clock. -/
def vsync_loop_time : Prop :=
  ∀ {μ : Type} {lim : Limits} (cfg : Host.Config μ lim) (subs : List (Sub μ))
    (s : Host.State μ lim) (time last : Instant), Host.animation subs = true →
    s.frameAnchor = some last →
    let c := s.clock.tick time
    let held := (Host.clock cfg subs s time .hold).state
    let drawn := (Host.clock cfg subs s time .now).state
    held.frameAnchor = some last ∧ held.clock = c ∧
    (last < c.now → drawn.frameAnchor = some c.now ∧ drawn.clock = (c.frame cfg.frameCap).1)

end LeanGtk.Spec
