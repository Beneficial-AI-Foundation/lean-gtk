import LeanGtk.App.Fast.Latency

/-! # Late pointer latching (Plan.md §4.1 S-7, §4.6 H-3, H-8, H-9, §8.4) -/

namespace LeanGtk.Spec
open LeanGtk.Latency

/-- PRIMARY SPEC
One decision splits the waiting inputs into skipped samples, the input to
deliver and the inputs that keep waiting, in their original order. Only
pointer motion that the delivered motion replaces is skipped, so every
press, release, key and other barrier keeps its place, and the final
pointer position from any start is unchanged (H-9). -/
def latency_order : Prop :=
  ∀ {α : Type} lim ok (view : α → Option RawEvent) queue l, latch lim ok view queue = some l →
    ∃ skipped, queue = skipped ++ l.held.event :: l.rest ∧
      skipped.length = l.held.skipped ∧
      (∀ x ∈ skipped, supersedes view x l.held.event) ∧
      (l.held.event :: l.rest).filter (barrier view) = queue.filter (barrier view) ∧
      ∀ p, position view p (l.held.event :: l.rest) = position view p queue

/-- PRIMARY SPEC
Within a full input queue the delivered sample is the newest one that can
be shown without overtaking a barrier: the next waiting input, if any, does
not replace it. If only replaceable motion waits, the delivered input is the
newest one of all (H-9). -/
def latency_newest : Prop :=
  ∀ {α : Type} lim (view : α → Option RawEvent) queue l, latch lim true view queue = some l →
    queue.length ≤ lim.eventQueue →
      (∀ b ∈ l.rest.head?, supersedes view l.held.event b = false) ∧
      ((∀ x ∈ queue, ∀ y ∈ queue, supersedes view x y) →
        l.rest = [] ∧ queue.getLast? = some l.held.event)

/-- PRIMARY SPEC
Over any session, with inputs arriving before every decision and any choice
of permissions, the deliveries followed by what still waits are a
subsequence of all inputs received. No input is delivered twice or out of
order, no barrier is lost, and the final pointer position agrees (H-9). -/
def latency_session : Prop :=
  ∀ {α : Type} lim (view : α → Option RawEvent) turns queue,
    let received := queue ++ (turns.map Prod.snd).flatten
    let out := play lim view turns queue
    (out.1 ++ out.2).Sublist received ∧
      (out.1 ++ out.2).filter (barrier view) = received.filter (barrier view) ∧
      ∀ p, position view p (out.1 ++ out.2) = position view p received

/-- PRIMARY SPEC
A flood of motion cannot hold up a frame or a timer. One decision uses at
most one queue budget of samples and always shortens the queue. With
permission, a clock reading or any other barrier behind a queue of
replaceable motion is the very next input (S-7, H-9). -/
def latency_bounded : Prop :=
  ∀ {α : Type} lim (view : α → Option RawEvent) queue ok l, latch lim ok view queue = some l →
    l.held.skipped + 1 ≤ max 1 lim.eventQueue ∧ l.rest.length < queue.length ∧
      (l.wants lim view → l.held.skipped + 1 < lim.eventQueue) ∧
      ∀ run b tail, ok = true → queue = run ++ b :: tail → run ≠ [] →
        (∀ x ∈ run, ∀ y ∈ run, supersedes view x y) → barrier view b →
        run.length ≤ lim.eventQueue → l.rest = b :: tail

/-- PRIMARY SPEC
With the pointer inside and no button held, stream validation turns the
shortened queue into a coalesced form of the full one: the same barriers and
repairs, the same pointer before each of them and the same exit state
(H-3, H-9). -/
def latency_stream : Prop :=
  ∀ {α : Type} lim ok (view : α → Option RawEvent) queue l (s : Validator.State),
    latch lim ok view queue = some l → s.inside → s.held = [] →
      let full := Validator.run lim s (queue.filterMap view)
      let short := Validator.run lim s ((l.held.event :: l.rest).filterMap view)
      Coalesce.Trace s full.events short.events ∧ short.state = full.state

/-- SECONDARY SPEC
Deciding after each decoded event gives the same result as deciding once
over the complete queue, so a host may decode exactly as far as needed (H-9). -/
def latency_incremental : Prop :=
  ∀ {α : Type} lim (view : α → Option RawEvent) h xs ys,
    (newest lim view h xs).rest = [] →
      newest lim view h (xs ++ ys) = newest lim view (newest lim view h xs).held ys

open LeanGtk.Runtime

/-- PRIMARY SPEC
A frame is prepared by the ordinary runtime step from the chosen input
alone. When samples were skipped, the frame's transcript is that one
sample, the installed pointer is its position, and any secure dwell starts
again (H-8, H-9). -/
def latency_frame : Prop :=
  ∀ {σ μ ε ρ : Type} {lim} delivery mode (p : Program σ μ ε ρ) (s : State σ μ lim) queue cs r,
    Runtime.Latency.step delivery mode p s queue cs = some r →
      ∃ ok, latch lim ok Runtime.Latency.view queue = some ⟨r.held,r.rest⟩ ∧
        let start := if r.held.skipped = 0 then s else Runtime.Latency.interrupt s
        (r.state,r.output) = stepWith mode p start r.held.event cs ∧
        (r.held.skipped ≠ 0 → ∃ q, r.held.event = .native (.pointer q) ∧ q.action = .move ∧
          let shown : Event := ⟨RawEvent.clamp lim (.pointer q),false⟩
          r.output.events = [shown] ∧
          (receiveInput p start r.held.event).state.route.pointer = Coalesce.track none shown)

/-- PRIMARY SPEC
Every-sample mode, a held button, a pointer outside, and any presentation
with a secure or path-sensitive target deliver the oldest input alone, with
the complete ordinary result (H-8, H-9). -/
def latency_exact : Prop :=
  ∀ {σ μ ε ρ : Type} {lim} delivery mode (p : Program σ μ ε ρ) (s : State σ μ lim) a rest cs,
    (delivery = .everySample ∨ s.host.route.stream.held ≠ [] ∨
      s.host.route.stream.inside = false ∨
      ∃ root, s.host.route.root = some root ∧
        ∃ t ∈ HitTarget.frontToBack root, Input.sensitive s t) →
    Runtime.Latency.step delivery mode p s (a :: rest) cs =
      some (Runtime.Latency.ordinary mode p s a rest cs)

end LeanGtk.Spec
