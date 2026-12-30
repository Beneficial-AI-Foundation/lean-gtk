import LeanGtk.Backend.X11.Multi

/-! # Late pointer latching in the X11 loop (Plan.md §4.1 S-7, §4.6 H-3, H-8, H-9, §8.4) -/

namespace LeanGtk.Spec
open X11 X11.Multi
open WindowRoster (Owner)

/-- PRIMARY SPEC
H-9, S-7. Whatever a turn does, waiting inputs leave the queue in the order in which they were
accepted, each exactly once. The log lists every departure. If samples are skipped, a newer
sample of the same window leaves with them and is the application's next input. All of them are
pointer motion with equal modifiers. Fewer are skipped in a row than the queue may hold. The switch
was on, and the window was live and gave its permission at that moment. A turn never changes
the switch. -/
def latency_loop_follows : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (s t : State σ μ ε ρ lim) (i : Input μ ρ) (out : Output μ ε),
    step s i = .ok (t,out) → t.latching = s.latching ∧
    ∃ log : List (Passage μ ε ρ),
      s.waiting ++ log.flatMap Passage.joins = log.flatMap Passage.leaves ++ t.waiting ∧
      ∀ skipped next report, .taken skipped next report ∈ log → skipped ≠ [] →
        s.latching ∧ skipped.length < lim.eventQueue ∧
        ∃ o q, next = .native o (.pointer q) ∧ q.action = .move ∧
          (∀ x ∈ skipped, ∃ p, x = .native o (.pointer p) ∧ p.action = .move ∧
            p.modifiers = q.modifiers ∧ p.gestureTimeMs.isSome = q.gestureTimeMs.isSome) ∧
          ∃ (rt : Windows.Machine σ μ ε ρ lim) (w : Windows.WindowState μ lim),
            rt.state.roster.live o ∧ rt.state.windows[o]? = some w ∧
            Runtime.Latency.allowed .hover w

/-- PRIMARY SPEC
H-9. What leaves the queue is what the application gets. In the log of a turn, every entry of a taken
input was handed to the application's `Windows.step`, and its answer is in the turn's output, in the
order of the log. An input for a window that has closed is the exception. It is dropped with an
empty answer. Skipped samples are never handed over: the input after them is, with the secure dwell of
its window started again. The remaining answers of the turn, such as those to continuations and
to keys released by the input method, are not described here.

With a restricted application the function is another one: `Restricted.Scoped.stepMachine` if each clipboard transfer needs
its own grant, and `Restricted.stepMachine` if the profile decides by class. The rest is about every loop. -/
def latency_loop_received : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits},
    (∀ (p : Program σ μ ε ρ) (cfg : Backend.Config μ lim) (name data : ByteArray)
      (mode : Runtime.Mode μ) (now : Instant) (s : State σ μ ε ρ lim) (out : Output μ ε),
      (start p cfg name data mode now = .ok (s,out) ∨
        (∃ address uid timeout, startWithInputMethod p cfg address uid name data mode now timeout = .ok (s,out)) →
        ∀ m e, s.give m e = Windows.step p m e mode) ∧
      (∀ profile config, startScoped profile config p cfg name data mode now = .ok (s,out) →
        ∀ m e, s.give m e = Windows.Restricted.Scoped.stepMachine profile p m e mode) ∧
      ∀ profile, startRestricted profile p cfg name data mode now = .ok (s,out) →
        ∀ m e, s.give m e = Windows.Restricted.stepMachine profile p m e mode) ∧
    ∀ (s t : State σ μ ε ρ lim) (i : Input μ ρ) (out : Output μ ε), step s i = .ok (t,out) →
      t.give = s.give ∧ ∃ log : List (Passage μ ε ρ),
        s.waiting ++ log.flatMap Passage.joins = log.flatMap Passage.leaves ++ t.waiting ∧
        (log.filterMap Passage.report?).Sublist out.outputs.toList ∧
        ∀ skipped next report, .taken skipped next report ∈ log →
          (skipped = [] ∧ Reported {} report) ∨
          ∃ m m' o, s.give m next = .ok (m',o) ∧ Reported o report ∧
            (skipped ≠ [] → s.latching ∧ ∃ rt, Skips σ ε lim skipped next rt ∧
              ∀ x raw, next = .native x raw → m.state.windows[x]? =
                rt.state.windows[x]?.map Runtime.Latency.interrupt)

/-- PRIMARY SPEC
H-9. One decision, for any state of the loop and the application. The waiting inputs are the
skipped samples, then the input to deliver, then the rest, unchanged. Samples are skipped only
with the switch and with the permission of their window in this very state of the application. -/
def latency_loop_take : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim)
    (t : Taken μ ρ), s.waiting ≠ [] → s.take rt = .ok t →
    ∃ skipped, s.waiting = skipped ++ t.input :: t.rest.flatMap Queued.inputs ∧
      skipped.length = t.skipped ∧ (skipped ≠ [] → s.latching ∧ Skips σ ε lim skipped t.input rt)

/-- PRIMARY SPEC
H-3, H-8, H-9. Buttons, keys, wheel steps, crossings, clock readings and all other inputs except
pointer motion are never skipped. If one of them is the oldest input, it is the next one. Drags get
every sample: nothing is skipped in a window with a held button, with the pointer outside, or
with a target that is secure, recognizes gestures or has a hover handler. -/
def latency_loop_exact : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim)
    (t : Taken μ ρ) (e : Windows.Input μ ρ) (rest : List (Windows.Input μ ρ)),
    s.waiting = e :: rest → s.take rt = .ok t →
    ((∀ o p, e = .native o (.pointer p) → p.action ≠ .move) ∨
      ∃ o raw, e = .native o raw ∧ ∀ w, rt.state.windows[o]? = some w →
        w.host.route.stream.held ≠ [] ∨ w.host.route.stream.inside = false ∨
        ∃ root, w.host.route.root = some root ∧
          ∃ x ∈ HitTarget.frontToBack root, Runtime.Input.sensitive w x) →
    t.input = e ∧ t.skipped = 0 ∧ t.rest.flatMap Queued.inputs = rest

/-- PRIMARY SPEC
H-9. Switched off means unchanged. A new loop is switched off, and switching it off changes nothing.
While it is off, no packet is decoded ahead, the oldest input is always the next one, and
the application's state reaches it untouched. A turn cannot switch it on. One thing is the same in both modes and
comes after this step: a press that was made before the rest on a protected target was over starts that rest anew
(`press_made_reachable`).

This is about every start on X11: the ordinary one, the one with IBus, and both of a restricted application. -/
def latency_loop_off : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits},
    (∀ (p : Program σ μ ε ρ) (cfg : Backend.Config μ lim) (name data : ByteArray)
      (mode : Runtime.Mode μ) (now : Instant) (s : State σ μ ε ρ lim) (out : Output μ ε),
      start p cfg name data mode now = .ok (s,out) ∨
        (∃ address uid timeout, startWithInputMethod p cfg address uid name data mode now timeout = .ok (s,out)) ∨
        (∃ profile access, startProfile profile access p cfg name data mode now = .ok (s,out)) →
      s.latching = false ∧ s.latch false = s) ∧
    ∀ s : State σ μ ε ρ lim, s.latching = false →
      s.ahead = false ∧
      (∀ rt e tail, s.choose rt e tail = ⟨e,tail,0⟩) ∧
      (∀ (rt : Windows.Machine σ μ ε ρ lim) (t : Taken μ ρ), s.take rt = .ok t → t.start rt = rt) ∧
      ∀ i t out, step s i = .ok (t,out) → t.latching = false

/-- PRIMARY SPEC
H-3, H-8, H-9. The frame shows the chosen sample. In a window that gave its permission, the
delivered motion becomes the pointer position, whatever hover, handlers or a protected-action
policy do with it. So no check is needed at run time. A secure dwell that began before the
skipped samples is forgotten first, and the other windows are not touched. -/
def latency_loop_pointer : Prop :=
  (∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (w : Runtime.State σ μ lim)
    (q r : PointerEvent), Runtime.Latency.allowed .hover w → q.action = .move →
    RawEvent.clamp lim (.pointer q) = .pointer r →
    let started := Runtime.Latency.interrupt w
    started.host.route.gate = {} ∧
    (Runtime.receiveInput p started (.native (.pointer q))).state.route.pointer =
      some r.position) ∧
  ∀ {σ μ ε ρ : Type} {lim : Limits} (t : Taken μ ρ) (rt : Windows.Machine σ μ ε ρ lim)
    (o : Owner) (raw : RawEvent), t.input = .native o raw → t.skipped ≠ 0 →
    ∀ x, (t.start rt).state.windows[x]? =
      if o = x then rt.state.windows[x]?.map Runtime.Latency.interrupt else rt.state.windows[x]?

/-- SECONDARY SPEC
S-7. A packet is decoded ahead only with the switch, only while undecoded bytes are there,
and only if the oldest waiting input is pointer motion. So no key, click or clock reading at the
front of the queue ever waits for more input. -/
def latency_loop_ahead : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (s : State σ μ ε ρ lim), s.ahead →
    s.latching ∧ ∃ o p rest, s.waiting = .native o (.pointer p) :: rest ∧ p.action = .move

end LeanGtk.Spec
