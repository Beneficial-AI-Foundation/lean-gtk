import LeanGtk.App.Fast.Input

/-!
# Opt-in late pointer latching (Plan.md §3.3, §4.1 S-7, §4.6 H-3, H-8, H-9, §8.4)

A host that delivers one input per frame shows an old pointer position when
newer samples are already waiting. Just before a frame is prepared, `newest`
moves forward to the last waiting sample that nothing separates from the
first one. Every other input is a barrier: a press, release, key, scroll,
crossing or clock reading is never overtaken and never dropped.

Decide only between frames, once the runtime has no continuation to finish,
and use each result for exactly one step. Whether samples may be skipped at
all is the decision of `allowed`, which follows `Runtime.Input.eligible`.
A host that decodes its input piece by piece asks `Latched.wants` whether to
decode one more event first.
-/

namespace LeanGtk.Latency

variable {α : Type} {lim : Limits} {view : α → Option RawEvent}

/-- The genuine pointer motion carried by a waiting input. The view selects
the raw events of one window. Whatever it leaves out is a barrier. -/
def move? (view : α → Option RawEvent) (a : α) : Option PointerEvent :=
  match view a with
  | some (.pointer p) => if p.action = .move then some p else none
  | _ => none

/-- Anything but a motion sample of the window being latched. -/
def barrier (view : α → Option RawEvent) (a : α) : Bool := (move? view a).isNone

/-- The later sample tells a hover observer everything the earlier one did.
As in `Coalesce`, a change of modifiers or of the device clock is kept. -/
def supersedes (view : α → Option RawEvent) (a b : α) : Bool :=
  match move? view a, move? view b with
  | some p, some q => p.modifiers == q.modifiers &&
      p.gestureTimeMs.isSome == q.gestureTimeMs.isSome
  | _, _ => false

/-- The input chosen for the next frame and the number of samples it replaced. -/
structure Held (α : Type) where
  event : α
  skipped : Nat := 0

/-- Replace the held sample by the next waiting one, within one queue budget. -/
def Held.absorb (lim : Limits) (view : α → Option RawEvent) (h : Held α) (b : α) :
    Option (Held α) :=
  if h.skipped + 1 < lim.eventQueue && supersedes view h.event b then some ⟨b,h.skipped+1⟩
  else none

/-- One decision: the input to deliver now and all inputs that keep waiting. -/
structure Latched (α : Type) where
  held : Held α
  rest : List α

/-- Move forward to the newest reachable sample, in one pass over the skipped ones. -/
def newest (lim : Limits) (view : α → Option RawEvent) (h : Held α) : List α → Latched α
  | [] => ⟨h,[]⟩
  | b :: rest =>
    match h.absorb lim view b with
    | some next => newest lim view next rest
    | none => ⟨h,b :: rest⟩

/-- Choose the next input. Without permission this is the oldest one, as today. -/
def latch (lim : Limits) (ok : Bool) (view : α → Option RawEvent) : List α → Option (Latched α)
  | [] => none
  | a :: rest => some (if ok then newest lim view ⟨a,0⟩ rest else ⟨⟨a,0⟩,rest⟩)

/-- Whether an event that is received but not yet decoded could still replace
the held sample. False behind any barrier and once the budget is used. -/
def Latched.wants (lim : Limits) (view : α → Option RawEvent) (l : Latched α) : Bool :=
  l.rest.isEmpty && !barrier view l.held.event && decide (l.held.skipped + 1 < lim.eventQueue)

/-- Pointer position after a list of waiting inputs, as `Coalesce.track` defines it. -/
def position (view : α → Option RawEvent) (p : Option Point) (xs : List α) : Option Point :=
  xs.foldl (fun p a => match view a with
    | some e => Coalesce.track p ⟨e,false⟩
    | none => p) p

/-- Reference for a whole session. Each turn first receives new inputs, then
decides with its own permission. Returns the deliveries and what still waits. -/
def play (lim : Limits) (view : α → Option RawEvent) :
    List (Bool × List α) → List α → List α × List α
  | [], queue => ([],queue)
  | (ok,arrived) :: turns, queue =>
    match latch lim ok view (queue ++ arrived) with
    | none => play lim view turns []
    | some l =>
      let (delivered,left) := play lim view turns l.rest
      (l.held.event :: delivered,left)

/-! ## What one pass skips -/

/-- Both are motion, with the same modifiers and the same presence of a device clock. -/
theorem supersedes_iff {a b : α} : supersedes view a b = true ↔
    ∃ p q, move? view a = some p ∧ move? view b = some q ∧ p.modifiers = q.modifiers ∧
      p.gestureTimeMs.isSome = q.gestureTimeMs.isSome := by
  unfold supersedes
  cases move? view a <;> cases move? view b <;> simp

/-- Replacement is transitive, so a chain can be judged by its newest sample. -/
theorem supersedes_trans {a b c : α} (h : supersedes view a b) (k : supersedes view b c) :
    supersedes view a c := by
  obtain ⟨p,q,hp,hq,m,t⟩ := supersedes_iff.mp h
  obtain ⟨q',r,hq',hr,m',t'⟩ := supersedes_iff.mp k
  obtain rfl := Option.some.inj (hq.symm.trans hq')
  exact supersedes_iff.mpr ⟨p,r,hp,hr,m.trans m',t.trans t'⟩

/-- No barrier replaces or is replaced. -/
theorem supersedes_barrier {a b : α} (h : supersedes view a b) :
    barrier view a = false ∧ barrier view b = false := by
  obtain ⟨p,q,hp,hq,_⟩ := supersedes_iff.mp h
  simp [barrier,hp,hq]

/-- What `move?` reports is the viewed event itself. -/
theorem view_move {a : α} {p : PointerEvent} (h : move? view a = some p) :
    view a = some (.pointer p) ∧ p.action = .move := by
  unfold move? at h
  split at h
  · rename_i e
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨e,by assumption⟩
    · contradiction
  · contradiction

/-- An absorbed sample leaves room in the budget and is replaced by the next one. -/
theorem absorb_some {h next : Held α} {b : α} (e : h.absorb lim view b = some next) :
    h.skipped + 1 < lim.eventQueue ∧ supersedes view h.event b ∧ next = ⟨b,h.skipped+1⟩ := by
  unfold Held.absorb at e
  split at e
  · rename_i c
    simp only [Bool.and_eq_true,decide_eq_true_eq] at c
    exact ⟨c.1,c.2,(Option.some.inj e).symm⟩
  · contradiction

/-- The pass skips a prefix of samples, each of which the chosen one replaces. -/
theorem newest_split (h : Held α) (xs : List α) :
    let l := newest lim view h xs
    ∃ skipped, h.event :: xs = skipped ++ l.held.event :: l.rest ∧
      h.skipped + skipped.length = l.held.skipped ∧
      ∀ x ∈ skipped, supersedes view x l.held.event := by
  induction xs generalizing h with
  | nil => exact ⟨[],by simp [newest]⟩
  | cons b rest ih =>
    simp only [newest]
    split
    · rename_i next e
      obtain ⟨_,sup,rfl⟩ := absorb_some e
      obtain ⟨skipped,eq,len,all⟩ := ih ⟨b,h.skipped+1⟩
      refine ⟨h.event :: skipped,by simpa using eq,by simp at len ⊢; omega,?_⟩
      intro x mem
      rcases List.mem_cons.mp mem with rfl | mem
      · cases skipped with
        | nil =>
          have := (List.cons.inj eq).1
          simp only at this
          rwa [← this]
        | cons y ys =>
          have : b = y := (List.cons.inj eq).1
          subst this
          exact supersedes_trans sup (all _ List.mem_cons_self)
      · exact all x mem
    · exact ⟨[],by simp⟩

/-- The pass stays within one queue budget. -/
theorem newest_bound (h : Held α) (xs : List α)
    (ok : h.skipped + 1 ≤ max 1 lim.eventQueue) :
    (newest lim view h xs).held.skipped + 1 ≤ max 1 lim.eventQueue := by
  induction xs generalizing h with
  | nil => exact ok
  | cons b rest ih =>
    simp only [newest]
    split
    · rename_i next e
      obtain ⟨room,_,rfl⟩ := absorb_some e
      exact ih _ (by simp only; omega)
    · exact ok

end LeanGtk.Latency

namespace LeanGtk.Runtime.Latency
open LeanGtk.Latency
variable {σ μ ε ρ : Type} {lim : Limits}

/-- Only native events of this window can be motion samples. Clock readings,
completions and continuations are barriers. -/
def view : HostInput μ ρ → Option RawEvent
  | .native e => some e
  | _ => none

/-- Skipping needs the caller's promise, a presentation without secure or
path-sensitive targets, no gesture in progress, no held button and a pointer
that is already inside. A skipped sample then has no effect of its own. -/
def allowed (mode : Coalesce.Mode) (s : State σ μ lim) : Bool :=
  s.host.route.stream.inside && s.host.route.stream.held.isEmpty && Input.eligible mode s

/-- A secure dwell must not continue across samples that nobody observed. -/
def interrupt (s : State σ μ lim) : State σ μ lim := {s with host.route.gate := {}}

/-- The ordinary runtime step from an input that has already been routed. -/
def deliver (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (e : HostInput μ ρ)
    (incoming : Host.Output μ lim) (commands : List (Cmd μ ε)) : State σ μ lim × HostOutput μ ε :=
  let w := update mode p s incoming commands e
  finish incoming w (publish mode p incoming w)

/-- A genuine move that the validator accepts sets the pointer to its own position, whatever
else the input does. So the position after a skip needs no check at run time. -/
theorem move_pointer (p : Program σ μ ε ρ) (s : State σ μ lim) (q r : PointerEvent)
    (move : q.action = .move) (moving : s.host.route.stream.moving)
    (clamped : RawEvent.clamp lim (.pointer q) = .pointer r) :
    (receiveInput p s (.native (.pointer q))).state.route.pointer = some r.position :=
  Route.native_move (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route s.host.clock.now
    q r move moving clamped

/-- The host state and the waiting inputs after one frame. -/
structure Result (σ μ ε ρ : Type) (lim : Limits) where
  state : State σ μ lim
  output : HostOutput μ ε
  held : Held (HostInput μ ρ)
  rest : List (HostInput μ ρ)

/-- Deliver the oldest input alone, exactly as the ordinary host does. -/
def ordinary (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (a : HostInput μ ρ)
    (rest : List (HostInput μ ρ)) (commands : List (Cmd μ ε)) : Result σ μ ε ρ lim :=
  let (state,output) := stepWith mode p s a commands
  ⟨state,output,⟨a,0⟩,rest⟩

/-- Prepare one frame from the newest reachable sample. Finish continuations
first, as for any fresh input. The permission is only computed when a second
sample waits. By `move_pointer` the router ends at the chosen position. -/
def step (delivery : Coalesce.Mode) (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (queue : List (HostInput μ ρ)) (commands : List (Cmd μ ε) := []) :
    Option (Result σ μ ε ρ lim) :=
  match queue with
  | [] => none
  | [a] => some (ordinary mode p s a [] commands)
  | a :: b :: rest =>
    if supersedes view a b && allowed delivery s then
      let l := newest lim view ⟨a,0⟩ (b :: rest)
      if l.held.skipped = 0 then some (ordinary mode p s a (b :: rest) commands)
      else
        let t := interrupt s
        let incoming := receiveInput p t l.held.event
        let (state,output) := deliver mode p t l.held.event incoming commands
        some ⟨state,output,l.held,l.rest⟩
    else some (ordinary mode p s a (b :: rest) commands)

end LeanGtk.Runtime.Latency
