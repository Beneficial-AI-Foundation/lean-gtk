import LeanGtk.App.Fast.Accessibility
import LeanGtk.Event.Fast.Coalesce

/-!
# Opt-in native batches for one installed presentation (Plan.md §4.6 H-3, H-8, H-9, §8.4)

Supply a bounded batch only when ready for fresh input. Keep every sample for
custom path-sensitive handlers or outside observers. The host also checks the
current tree, active gestures and secure targets. Selected input must pass
the ordinary router's validation again. Never replay synthetic repairs as
physical events. Use the normal retry protocol before the next batch.
-/

namespace LeanGtk.Runtime.Input
variable {σ μ ε ρ : Type} {lim : Limits}

/-- Installed targets requiring path-sensitive or secure observation. -/
def sensitive (s : State σ μ lim) (t : HitTarget μ lim) : Bool :=
  let cfg := Host.routing s.cfg.host s.subscriptions
  cfg.secure t.id || t.node.source.props.accessibilityRole == some .secureField ||
    t.handlers.onHover.isSome || !(cfg.recognizers t).isEmpty

/-- A caller choosing hover promises that custom handlers and external observers
do not depend on intermediate positions. Reject known sensitive paths regardless. -/
def eligible (mode : Coalesce.Mode) (s : State σ μ lim) : Bool :=
  let r := s.dispatchHost.route
  mode == .hover && r.grab.isNone && r.contest.isNone && r.transfer.isNone &&
    r.dragClaim.isNone && r.hoverArena.isNone && r.barDrag.isNone && r.approved.isNone &&
    s.host.route.root.any (fun root => !(HitTarget.frontToBack root).any (sensitive s))

private def route (s : State σ μ lim) (raw : List RawEvent) :
    Route.Output μ lim SecureAction.State :=
  Route.batch (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route s.host.clock.now raw

private def enqueue (s : State σ μ lim) (r : Route.Output μ lim SecureAction.State) :
    Host.Output μ lim :=
  { Host.enqueueTransactions {s.dispatchHost with route := r.state} r.emissions with
    errors := r.errors, events := r.events, clips := r.clips
    refused := r.errors.filter (· == .secretRefused) }

/-- Full validated dispatch against one fixed presentation and subscription set. -/
def reference (s : State σ μ lim) (raw : List RawEvent) : Host.Output μ lim :=
  enqueue s (route s raw)

private structure Delivery (s : State σ μ lim) where
  out : Host.Output μ lim
  reduced : Bool
  layout : reduced → out.state.route.root = s.host.route.root

private def select (mode : Coalesce.Mode) (s : State σ μ lim) (raw : List RawEvent) :
    Delivery s :=
  let full (_ : Unit) : Delivery s := ⟨reference s raw,false,by simp⟩
  if eligible mode s then
    let b := Validator.run lim s.host.route.stream raw
    let events := Coalesce.run .hover s.host.route.stream b.events
    if events.length < b.events.length then
      let r := route s (events.filterMap fun e => if e.synthetic then none else some e.raw)
      if r.events = events ∧ r.state.stream = b.state ∧
          r.state.pointer = events.foldl Coalesce.track s.host.route.pointer then
        -- Pin this batch to the installed layout until Runtime.publish commits a new one.
        ⟨enqueue s {r with state := {r.state with
          gate := {}, root := s.host.route.root
          shapeless := s.host.route.shapeless, shapeless_ok := s.host.route.shapeless_ok}},true,fun _ => rfl⟩
      else full ()
    else full ()
  else full ()

/-- Prefer a reduced batch only if the ordinary router delivers the exact
selected trace, final pointer and stream state. Invalidate dwell across gaps. -/
def dispatch (mode : Coalesce.Mode) (s : State σ μ lim) (raw : List RawEvent) :
    Host.Output μ lim :=
  (select mode s raw).out

/-- On protected or path-sensitive routes preserve the entire host output. -/
theorem fallback (mode : Coalesce.Mode) (s : State σ μ lim) (raw : List RawEvent)
    (h : eligible mode s = false) : dispatch mode s raw = reference s raw := by
  simp only [dispatch,select,h,Bool.false_eq_true,ite_false]

/-- Explicit exact delivery never enters sample selection. -/
theorem everySample (s : State σ μ lim) (raw : List RawEvent) :
    dispatch .everySample s raw = reference s raw :=
  fallback _ _ _ (by rfl)

/-- Every sensitive target protects the entire installed presentation. -/
theorem protectedTarget (mode : Coalesce.Mode) (s : State σ μ lim) (raw : List RawEvent)
    (root : LaidOut μ lim) (installed : s.host.route.root = some root)
    (t : HitTarget μ lim) (member : t ∈ HitTarget.frontToBack root) (h : sensitive s t) :
    dispatch mode s raw = reference s raw := by
  have blocked : (HitTarget.frontToBack root).any (sensitive s) :=
    List.any_eq_true.mpr ⟨t,member,h⟩
  apply fallback
  simp [eligible,installed,blocked]

/-- A single ordinary sample uses the host's existing native pathway. -/
theorem singleton (s : State σ μ lim) (e : RawEvent) :
    reference s [e] = Host.native s.cfg.host s.subscriptions s.dispatchHost e := rfl

/-- Delivery preserves barriers, validator exit state and the physical pointer
immediately before each barrier. On any reduction the router also reports the
tracked final position and no secure dwell survives. -/
theorem dispatch_ok (mode : Coalesce.Mode) (s : State σ μ lim) (raw : List RawEvent) :
    let full := Validator.run lim s.host.route.stream raw
    let out := dispatch mode s raw
    Coalesce.Trace s.host.route.stream full.events out.events ∧
      out.state.route.stream = full.state ∧
      (out = reference s raw ∨
        (out.state.route.pointer = full.events.foldl Coalesce.track s.host.route.pointer ∧
         out.state.route.gate.dwell = none)) := by
  have exactCase : Coalesce.Trace s.host.route.stream
      (Validator.run lim s.host.route.stream raw).events (reference s raw).events :=
    Coalesce.trace .everySample _ _
  simp only [dispatch,select]
  split
  · split
    · split
      · rename_i h
        have tr := Coalesce.trace .hover s.host.route.stream
          (Validator.run lim s.host.route.stream raw).events
        exact ⟨h.1.symm ▸ tr,h.2.1,.inr ⟨h.2.2.trans (tr.position _),rfl⟩⟩
      · exact ⟨exactCase,rfl,.inl rfl⟩
    · exact ⟨exactCase,rfl,.inl rfl⟩
  · exact ⟨exactCase,rfl,.inl rfl⟩

/-- Execute one host budget with the normal command, retry and publication semantics.
The events attached to the incoming output drive window and scroll updates. -/
def step (delivery : Coalesce.Mode) (mode : Mode μ) (p : Program σ μ ε ρ)
    (s : State σ μ lim) (raw : List RawEvent) (commands : List (Cmd μ ε) := []) :
    State σ μ lim × HostOutput μ ε :=
  let incoming := dispatch delivery s raw
  let w := update mode p s incoming commands
  finish incoming w (publish mode p incoming w)

/-- The public host transcript contains the events actually dispatched. -/
theorem step_events (delivery : Coalesce.Mode) (mode : Mode μ) (p : Program σ μ ε ρ)
    (s : State σ μ lim) (raw : List RawEvent) (commands : List (Cmd μ ε)) :
    (step delivery mode p s raw commands).2.events = (dispatch delivery s raw).events := rfl

private theorem window_cfg (events : List Event) (s : State Unit μ lim) :
    (events.foldl window s).cfg.host = s.cfg.host := by
  induction events generalizing s with
  | nil => rfl
  | cons e _ ih =>
    rw [List.foldl_cons, ih]
    unfold window
    split <;> rfl

private theorem update_policy (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (incoming : Host.Output μ lim) (commands : List (Cmd μ ε)) :
    (update mode p s incoming commands).state.accessibilityPolicy = s.accessibilityPolicy := by
  have h : (update mode p s incoming commands).state.cfg.host = s.cfg.host :=
    window_cfg incoming.events {s with model := ()}
  unfold State.accessibilityPolicy
  rw [h]
  rfl

-- Keep the compiler from sinking the focus projection into the reduced
-- branch and retaining the whole old host across update and publication.
@[noinline] private def priorFocus (s : State σ μ lim) : { f // f = s.host.route.focus } :=
  ⟨s.host.route.focus,rfl⟩

/-- Publish the bridge alongside the host transcript. A reduced batch reuses
cached descriptions until a new layout or shutdown replaces the presentation. -/
def stepAccessible (delivery : Coalesce.Mode) (mode : Mode μ) (p : Program σ μ ε ρ)
    (s : State σ μ lim) (cache : Accessibility.Cache s) (raw : List RawEvent)
    (commands : List (Cmd μ ε) := []) :
    (result : State σ μ lim × HostOutput μ ε) × Accessibility.Output cache.tree result.1 :=
  let oldFocus := priorFocus s
  let d := select delivery s raw
  let w := update mode p s d.out commands
  let post := publish mode p d.out w
  ⟨finish d.out w post, (if h : d.reduced then
    Accessibility.publication cache mode p d.out w (d.layout h)
      (update_policy mode p s d.out commands) post rfl oldFocus
  else Accessibility.publish cache.tree post.state).carry rfl⟩

end LeanGtk.Runtime.Input
