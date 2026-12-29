import LeanGtk.Event.Input

/-! # Pointer stream repair (Plan.md §4.6 H-3)

Held buttons form a duplicate-free list in reverse press order. At a loss of input
the validator emits the end of an open pinch, every missing release, then a missing
leave, before forwarding the lifecycle event. Synthetic releases never indicate a
completed click.

A pinch is repaired in the same way. A `changed`, `ended` or `cancelled` that belongs
to no gesture is dropped. A `began` during a gesture first cancels the open one, so
a system that forgets to end a gesture keeps none open beyond the next one. There is
no time limit, because fingers may rest. An open gesture withholds nothing from
anybody meanwhile. A `began` needs no pointer inside, as a press does not either: it
says its own place.
-/

namespace LeanGtk.Validator

/-- Per-window stream state. The most recent pointer coordinate is used for repairs. -/
structure State where
  held : List UInt8 := []
  inside : Bool := false
  last : Point := ⟨0,0⟩
  /-- The last place of the open pinch gesture, if there is one. -/
  pinch : Option Point := none
  deriving Inhabited, Repr, DecidableEq

/-- No button, pointer crossing or pinch remains open. -/
def State.idle (s : State) : Prop := s.held = [] ∧ s.inside = false ∧ s.pinch = none

/-- Motion is legal after enter, or under the implicit grab of a held button. -/
def State.moving (s : State) : Prop := s.inside = true ∨ s.held ≠ []

/-- Independent preconditions on each emitted event, including loss-of-input barriers. -/
def State.Allows (s : State) : RawEvent → Prop
  | .pointer p =>
    match p.action with
    | .down b => b ∉ s.held
    | .up b => b ∈ s.held
    | .enter => s.inside = false
    | .leave => s.inside = true
    | .move => s.moving
  | .scroll _ => s.moving
  | .magnify p => s.pinch.isSome = (p.phase != .began)
  | e => e.resets = true → s.idle

instance (s : State) (e : RawEvent) : Decidable (s.Allows e) := by
  cases e with
  | pointer p =>
    cases p with
    | mk a pos m _ => cases a <;> simp only [State.Allows, State.moving] <;> infer_instance
  | _ => simp only [State.Allows, State.moving, State.idle] <;> infer_instance

/-- Update the button and crossing state from a delivered event. Repairs carry the
last position but do not overwrite the record of the last actual input. -/
def State.advance (s : State) (e : Event) : State :=
  match e.raw with
  | .pointer p =>
    let t := if e.synthetic then s else { s with last := p.position }
    match p.action with
    | .down b => { t with held := b :: s.held }
    | .up b => { t with held := s.held.erase b }
    | .enter => { t with inside := true }
    | .leave => { t with inside := false }
    | .move => t
  | .magnify p => { s with pinch := if p.phase.last then none else some p.position }
  | _ => s

/-- Validated output of one step or a whole stream, in delivery order. -/
structure Batch where
  state : State
  events : List Event
  deriving Repr, DecidableEq

/-- A synthetic transition never inherits modifiers or the authority of a user press. -/
def repair (lim : Limits) (last : Point) (a : PointerAction) : Event :=
  ⟨RawEvent.clamp lim (.pointer ⟨a,last,{},none⟩), true⟩

/-- The end of an open pinch that the system did not report, at its last place. -/
def cancelPinch (lim : Limits) (s : State) : List Event :=
  s.pinch.toList.map fun p => ⟨RawEvent.clamp lim (.magnify {phase := .cancelled,position := p}), true⟩

/-- End an open pinch, release every held button exactly once, then leave if the pointer was inside. -/
def repairs (lim : Limits) (s : State) : List Event :=
  cancelPinch lim s ++ (s.held.map fun b => repair lim s.last (.up b)) ++
    if s.inside then [repair lim s.last .leave] else []

/-- What becomes of an input that is not permitted now: a `began` ends the open pinch first, and
everything else is dropped. -/
def State.refuse (lim : Limits) (s : State) (e : RawEvent) : Batch :=
  match e with
  | .magnify p =>
    if p.phase = .began then ⟨{ s with pinch := some p.position }, cancelPinch lim s ++ [⟨e,false⟩]⟩
    else ⟨s,[]⟩
  | _ => ⟨s,[]⟩

/-- An input that is not permitted moves neither the pointer nor a button. -/
theorem State.refuse_kept (lim : Limits) (s : State) (e : RawEvent) :
    (s.refuse lim e).state.inside = s.inside ∧ (s.refuse lim e).state.held = s.held := by
  unfold State.refuse
  repeat' split
  all_goals exact ⟨rfl,rfl⟩

/-- Validate a single input. Duplicate transitions and motion outside without
a grab are suppressed. Resets drain all outstanding transitions first. -/
def step (lim : Limits) (s : State) (raw : RawEvent) : Batch :=
  let e := raw.clamp lim
  if e.resets then
    ⟨{ s with held := [], inside := false, pinch := none }, repairs lim s ++ [⟨e,false⟩]⟩
  else if s.Allows e then ⟨s.advance ⟨e,false⟩, [⟨e,false⟩]⟩
  else State.refuse lim s e

private def loop (lim : Limits) (s : State) (rev : List Event) : List RawEvent → Batch
  | [] => ⟨s,rev.reverse⟩
  | e :: es =>
    let b := step lim s e
    loop lim b.state (b.events.reverseAux rev) es

/-- Validate a stream in order, allowing the resulting state to carry into the next batch. -/
def run (lim : Limits) (s : State) (raw : List RawEvent) : Batch := loop lim s [] raw

/-- Every emitted sample meets its preconditions in the state reached by all earlier
samples. The state after the final sample agrees with the returned state (H-3). -/
inductive Valid (lim : Limits) : State → List Event → State → Prop where
  | nil (s : State) : Valid lim s [] s
  | cons {s t : State} {e : Event} {es : List Event} :
    e.raw.InRange lim → s.Allows e.raw →
    Valid lim (s.advance e) es t → Valid lim s (e :: es) t

/-- The state at the end follows from the events alone. -/
theorem Valid.state {lim : Limits} {s t : State} {xs : List Event} (v : Valid lim s xs t) :
    xs.foldl State.advance s = t := by
  induction v with
  | nil => rfl
  | cons _ _ _ ih => exact ih

/-- Valid streams concatenate when the exit and entry states agree. -/
theorem Valid.append {lim : Limits} {s t u : State} {xs ys : List Event}
    (a : Valid lim s xs t) (b : Valid lim t ys u) : Valid lim s (xs ++ ys) u := by
  induction a with
  | nil => exact b
  | cons hr ha _ ih => exact .cons hr ha (ih b)

private theorem cancel_valid (lim : Limits) (s : State) :
    Valid lim s (cancelPinch lim s) { s with pinch := none } := by
  rcases s with ⟨held, inside, last, _ | p⟩
  · exact .nil _
  · exact .cons (RawEvent.clamp_ok lim (.magnify {phase := .cancelled,position := p})) rfl (.nil _)

/-- The repairs before a barrier are valid and leave nothing open. -/
theorem repairs_valid (lim : Limits) (s : State) :
    Valid lim s (repairs lim s) { s with held := [], inside := false, pinch := none } := by
  unfold repairs
  rw [List.append_assoc]
  refine (cancel_valid lim s).append ?_
  rcases s with ⟨held, inside, last, pinch⟩
  induction held with
  | nil =>
    cases inside
    · exact .nil _
    · exact .cons (RawEvent.clamp_ok lim (.pointer ⟨.leave,last,{},none⟩)) rfl (.nil _)
  | cons b bs ih =>
    apply Valid.cons (RawEvent.clamp_ok lim (.pointer ⟨.up b,last,{},none⟩)) (List.mem_cons_self)
    simpa [State.advance, repair, RawEvent.clamp] using ih

private theorem reset_ok (s : State) (e : RawEvent) (h : e.resets = true) :
    s.idle → s.Allows e ∧ s.advance ⟨e,false⟩ = s := by
  intro idle
  cases e <;> simp only [RawEvent.resets, Bool.false_eq_true] at h
  exact ⟨fun _ => idle, rfl⟩

private theorem refuse_valid (lim : Limits) (s : State) (e : RawEvent) (range : e.InRange lim) :
    Valid lim s (State.refuse lim s e).events (State.refuse lim s e).state := by
  unfold State.refuse
  split
  · rename_i p
    split
    · rename_i began
      refine (cancel_valid lim s).append (.cons range (by simp [State.Allows,began]) ?_)
      simp only [State.advance,began,MagnifyPhase.last,Bool.false_eq_true,↓reduceIte]
      exact .nil _
    · exact .nil _
  · exact .nil _

private theorem advance_unique (s : State) (e : Event) (hu : s.held.Nodup)
    (ha : s.Allows e.raw) : (s.advance e).held.Nodup := by
  rcases e with ⟨e,syn⟩
  cases e with
  | pointer p =>
    rcases p with ⟨a,pos,m,_⟩
    cases a <;> cases syn <;> simp only [State.advance, Bool.false_eq_true, ↓reduceIte,
      List.nodup_cons, hu, and_true] <;> first | exact ha | exact hu.erase _
  | _ => exact hu

/-- Every valid prefix preserves unique membership for each held button. -/
theorem Valid.unique {lim : Limits} {s t : State} {xs : List Event}
    (v : Valid lim s xs t) (hu : s.held.Nodup) : t.held.Nodup := by
  induction v with
  | nil => exact hu
  | cons _ ha _ ih => exact ih (advance_unique _ _ hu ha)

/-- A single raw event produces a valid batch from every state. -/
theorem step_valid (lim : Limits) (s : State) (raw : RawEvent) :
    Valid lim s (step lim s raw).events (step lim s raw).state := by
  unfold step
  dsimp only
  split
  · rename_i hr
    have h := reset_ok { s with held := [], inside := false, pinch := none } _ hr ⟨rfl,rfl,rfl⟩
    apply (repairs_valid lim s).append
    refine .cons (raw.clamp_ok lim) h.1 ?_
    rw [h.2]
    exact .nil _
  · split
    · exact .cons (raw.clamp_ok lim) (by assumption) (.nil _)
    · exact refuse_valid lim s _ (raw.clamp_ok lim)

private theorem loop_valid (lim : Limits) (raw : List RawEvent) (init s : State)
    (rev : List Event) (h : Valid lim init rev.reverse s) :
    Valid lim init (loop lim s rev raw).events (loop lim s rev raw).state := by
  induction raw generalizing s rev with
  | nil => exact h
  | cons e es ih =>
    rw [loop]
    apply ih
    simpa [List.reverseAux_eq] using h.append (step_valid lim s e)

/-- Arbitrary raw streams produce valid output (H-3). -/
theorem run_valid (lim : Limits) (s : State) (raw : List RawEvent) :
    Valid lim s (run lim s raw).events (run lim s raw).state :=
  loop_valid lim raw s s [] (.nil _)

/-- A stream is validated one input after the other. -/
theorem run_cons (lim : Limits) (s : State) (e : RawEvent) (es : List RawEvent) :
    run lim s (e :: es) = ⟨(run lim (step lim s e).state es).state,
      (step lim s e).events ++ (run lim (step lim s e).state es).events⟩ := by
  have go (raw : List RawEvent) : ∀ (s : State) (rev : List Event),
      loop lim s rev raw = ⟨(loop lim s [] raw).state,rev.reverse ++ (loop lim s [] raw).events⟩ := by
    induction raw with
    | nil => intro s rev; simp [loop]
    | cons e es ih =>
      intro s rev
      rw [loop,ih,loop,ih (rev := (step lim s e).events.reverseAux [])]
      simp [List.reverseAux_eq]
  unfold run
  rw [loop,go]
  simp [List.reverseAux_eq]

/-- Without input nothing happens. -/
theorem run_nil (lim : Limits) (s : State) : run lim s [] = ⟨s,[]⟩ := rfl

/-- A stream of one input is one step. -/
theorem run_one (lim : Limits) (s : State) (e : RawEvent) : run lim s [e] = step lim s e := by
  rw [run_cons,run_nil]
  simp

/-- An input that is no barrier and no pinch is delivered as it is or not at all. -/
theorem step_plain (lim : Limits) (s : State) (raw : RawEvent) (calm : raw.resets = false)
    (still : ∀ p, raw ≠ .magnify p) : step lim s raw =
      if s.Allows (raw.clamp lim) then ⟨s.advance ⟨raw.clamp lim,false⟩,[⟨raw.clamp lim,false⟩]⟩ else ⟨s,[]⟩ := by
  have calm : (raw.clamp lim).resets = false := by
    cases raw with
    | window w => cases w <;> simp_all [RawEvent.clamp,RawEvent.resets]
    | _ => rfl
  have refused : State.refuse lim s (raw.clamp lim) = ⟨s,[]⟩ := by
    cases raw with
    | magnify p => exact absurd rfl (still p)
    | window w => cases w <;> rfl
    | _ => rfl
  unfold step
  dsimp only
  rw [ite_eq_right (by simp [calm]),refused]

/-- So everything that is delivered of such inputs is one of them. -/
theorem run_plain (lim : Limits) {raw : List RawEvent} (calm : ∀ e ∈ raw, e.resets = false)
    (still : ∀ e ∈ raw, ∀ p, e ≠ .magnify p) (s : State) :
    ∀ e ∈ (run lim s raw).events, ∃ x ∈ raw, e = ⟨x.clamp lim,false⟩ := by
  induction raw generalizing s with
  | nil => intro e m; rw [run_nil] at m; cases m
  | cons x xs ih =>
    intro e m
    rw [run_cons,step_plain lim s x (calm x (.head _)) (still x (.head _))] at m
    rcases List.mem_append.mp m with m | m
    · split at m
      · exact ⟨x,.head _,by simpa using m⟩
      · cases m
    · obtain ⟨y,has,eq⟩ := ih (fun e m => calm e (.tail _ m)) (fun e m => still e (.tail _ m)) _ e m
      exact ⟨y,.tail _ has,eq⟩

/-- They deliver no more than they are. -/
theorem run_plain_length (lim : Limits) {raw : List RawEvent} (calm : ∀ e ∈ raw, e.resets = false)
    (still : ∀ e ∈ raw, ∀ p, e ≠ .magnify p) (s : State) : (run lim s raw).events.length ≤ raw.length := by
  induction raw generalizing s with
  | nil => rw [run_nil]; exact Nat.le_refl 0
  | cons x xs ih =>
    rw [run_cons,step_plain lim s x (calm x (.head _)) (still x (.head _))]
    have k := ih (fun e m => calm e (.tail _ m)) (fun e m => still e (.tail _ m))
    split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;>
      exact Nat.le_trans (Nat.add_le_add_left (k _) _) (by omega)

/-- Every repair is marked as one. -/
theorem repairs_synthetic (lim : Limits) (s : State) : ∀ e ∈ repairs lim s, e.synthetic = true := by
  intro e m
  simp only [repairs,cancelPinch,List.mem_append,List.mem_map] at m
  rcases m with (⟨_,_,rfl⟩ | ⟨_,_,rfl⟩) | m
  · rfl
  · rfl
  · split at m
    · cases List.mem_singleton.mp m; rfl
    · cases m

/-- The state after a whole stream is the fold of the single steps. -/
theorem run_state (lim : Limits) (s : State) (raw : List RawEvent) :
    (run lim s raw).state = raw.foldl (fun s e => (step lim s e).state) s := by
  have go (raw : List RawEvent) : ∀ (s : State) (rev : List Event),
      (loop lim s rev raw).state = raw.foldl (fun s e => (step lim s e).state) s := by
    induction raw with
    | nil => exact fun _ _ => rfl
    | cons e es ih => exact fun _ _ => ih _ _
  exact go raw s []

/-- Barriers deliver the complete ordered repair batch before the original event. -/
theorem step_reset (lim : Limits) (s : State) (raw : RawEvent) (h : raw.resets = true) :
    step lim s raw = ⟨{ s with held := [], inside := false, pinch := none },
      repairs lim s ++ [⟨raw,false⟩]⟩ := by
  have hc : raw.clamp lim = raw := by
    cases raw with
    | window w => cases w <;> simp [RawEvent.resets, RawEvent.clamp] at *
    | _ => contradiction
  simp [step, hc, h]

/-- Only an input of the pointer gives a genuine event of the pointer. What the validator makes up is
marked. -/
theorem step_pointer (lim : Limits) (s : State) (raw : RawEvent) (q : PointerEvent)
    (other : ∀ p, raw ≠ .pointer p) : (⟨.pointer q,false⟩ : Event) ∉ (step lim s raw).events := by
  intro mem
  cases calm : raw.resets with
  | true =>
    rw [step_reset lim s raw calm] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact Bool.noConfusion (repairs_synthetic lim s _ mem)
    · have eq := congrArg Event.raw (List.mem_singleton.mp mem)
      exact other q eq.symm
  | false =>
    have shape : ∀ p, raw.clamp lim ≠ .pointer p := by
      intro p eq
      cases raw with
      | pointer p => exact other p rfl
      | window w => cases w <;> cases eq
      | _ => cases eq
    have made : ∀ e ∈ cancelPinch lim s, e.synthetic = true := by
      intro e mem
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      rfl
    unfold step at mem
    dsimp only at mem
    generalize raw.clamp lim = e at mem shape
    have only : (⟨.pointer q,false⟩ : Event) ∉ ([⟨e,false⟩] : List Event) := fun mem =>
      shape q (congrArg Event.raw (List.mem_singleton.mp mem)).symm
    split at mem
    · rcases List.mem_append.mp mem with mem | mem
      · exact Bool.noConfusion (repairs_synthetic lim s _ mem)
      · exact only mem
    split at mem
    · exact only mem
    unfold State.refuse at mem
    split at mem
    · split at mem
      · rcases List.mem_append.mp mem with mem | mem
        · exact Bool.noConfusion (made _ mem)
        · exact only mem
      · cases mem
    · cases mem

/-- A channel whose events must alternate: one specific button, the window boundary or the pinch. -/
inductive Channel where
  | button (id : UInt8)
  | crossing
  | pinch

/-- Whether a channel currently has an outstanding press, enter or `began`. -/
def Channel.active (c : Channel) (s : State) : Bool :=
  match c with
  | .button b => decide (b ∈ s.held)
  | .crossing => s.inside
  | .pinch => s.pinch.isSome

/-- Project a stream to its transitions for a single channel. -/
def Channel.transition (c : Channel) (e : Event) : Option Bool :=
  match c, e.raw with
  | .button b, .pointer { action := .down k, .. } => if b = k then some true else none
  | .button b, .pointer { action := .up k, .. } => if b = k then some false else none
  | .crossing, .pointer { action := .enter, .. } => some true
  | .crossing, .pointer { action := .leave, .. } => some false
  | .pinch, .magnify { phase := .began, .. } => some true
  | .pinch, .magnify { phase := .ended, .. } => some false
  | .pinch, .magnify { phase := .cancelled, .. } => some false
  | _, _ => none

/-- A sequence of transitions, each of which must flip the previous state. -/
inductive Alternates : Bool → List Bool → Bool → Prop where
  | nil (b : Bool) : Alternates b [] b
  | cons {b t : Bool} {xs : List Bool} :
    Alternates (!b) xs t → Alternates b ((!b) :: xs) t

private theorem transition_ok (c : Channel) (s : State) (e : Event) (hu : s.held.Nodup)
    (ha : s.Allows e.raw) :
    match c.transition e with
    | none => c.active (s.advance e) = c.active s
    | some v => c.active (s.advance e) = v ∧ v = !c.active s := by
  rcases e with ⟨raw,syn⟩
  cases raw with
  | pointer p =>
    rcases p with ⟨a,pos,m,_⟩
    cases a <;> cases c <;> cases syn <;>
      simp [Channel.transition, Channel.active, State.advance, State.Allows,
        hu.mem_erase_iff] at *
    all_goals first | assumption | split <;> simp_all
  | magnify p =>
    rcases p with ⟨phase,pos,change⟩
    cases phase <;> cases c <;>
      simp_all [Channel.transition, Channel.active, State.advance, State.Allows, MagnifyPhase.last]
  | _ => cases c <;> rfl

/-- Presses and releases alternate independently for each button. The same theorem
for the crossing channel establishes alternating enters and leaves, and for the pinch
channel that each `began` has one end before the next (H-3). -/
theorem Valid.alternates {lim : Limits} {s t : State} {es : List Event}
    (v : Valid lim s es t) (hu : s.held.Nodup) (c : Channel) :
    Alternates (c.active s) (es.filterMap c.transition) (c.active t) := by
  induction v with
  | nil => exact .nil _
  | @cons s t e es _ ha _ ih =>
    have he := transition_ok c s e hu ha
    have tail := ih (advance_unique s e hu ha)
    rw [List.filterMap_cons]
    cases h : c.transition e with
    | none =>
      simp only [h] at he
      rw [he] at tail
      exact tail
    | some b =>
      simp only [h] at he
      rw [he.1, he.2] at tail
      rw [he.2]
      exact .cons tail

/-- Recover the exact state before any delivered event, for motion and range checks. -/
theorem Valid.before {lim : Limits} {s t : State} (pre : List Event) (e : Event)
    (post : List Event) (v : Valid lim s (pre ++ e :: post) t) :
    ∃ u, Valid lim s pre u ∧ e.raw.InRange lim ∧ u.Allows e.raw ∧
      Valid lim (u.advance e) post t := by
  induction pre generalizing s with
  | nil =>
    cases v with
    | cons hr ha tail => exact ⟨s,.nil _,hr,ha,tail⟩
  | cons a pre ih =>
    cases v with
    | cons hr ha tail =>
      obtain ⟨u,prev,ok⟩ := ih tail
      exact ⟨u,.cons hr ha prev,ok⟩

/-! ## Work (Plan.md §4.10 B-1) -/

/-- The charge of a step: the list of held buttons is searched, copied into repairs and shortened, each a
fixed number of times, and the events are put before the earlier ones. -/
def stepCost (lim : Limits) (s : State) (raw : RawEvent) : Nat :=
  8 * s.held.length + 32 + (step lim s raw).events.length

private def loopW (lim : Limits) (s : State) (rev : List Event) : List RawEvent → Batch × Nat
  | [] => (⟨s,rev.reverse⟩,rev.length + 1)
  | e :: es =>
    let b := step lim s e
    let x := loopW lim b.state (b.events.reverseAux rev) es
    (x.1,stepCost lim s e + x.2)

/-- `run` with a count, input by input. -/
def runW (lim : Limits) (s : State) (raw : List RawEvent) : Batch × Nat := loopW lim s [] raw

/-- The counted text gives what `run` gives. -/
theorem runW_result (lim : Limits) (s : State) (raw : List RawEvent) : (runW lim s raw).1 = run lim s raw := by
  have go (raw : List RawEvent) : ∀ (s : State) (rev : List Event),
      (loopW lim s rev raw).1 = loop lim s rev raw := by
    induction raw with
    | nil => exact fun _ _ => rfl
    | cons e es ih => exact fun _ _ => ih _ _
  exact go raw s []

/-- One input delivers at most the repairs and itself, and holds at most one button more. -/
theorem step_size (lim : Limits) (s : State) (raw : RawEvent) :
    (step lim s raw).events.length ≤ s.held.length + 3 ∧
    (step lim s raw).state.held.length ≤ s.held.length + 1 := by
  have pinch : (cancelPinch lim s).length ≤ 1 := by
    unfold cancelPinch; cases s.pinch <;> simp
  unfold step
  dsimp only
  split
  · simp only [repairs,List.length_append,List.length_map,List.length_cons,List.length_nil]
    split <;> simp only [List.length_cons,List.length_nil] <;> omega
  · split
    · refine ⟨by simp,?_⟩
      unfold State.advance
      have := List.length_erase_le (a := (0 : UInt8)) (l := s.held)
      repeat' split
      all_goals first
        | (simp only [List.length_cons]; omega)
        | exact Nat.le_trans (List.length_erase_le ..) (Nat.le_succ _)
    · rw [(State.refuse_kept ..).2]
      unfold State.refuse
      repeat' split
      all_goals simp only [List.length_append,List.length_cons,List.length_nil]; omega

/-- The events of a stream, and the buttons held after it. -/
theorem run_size (lim : Limits) (raw : List RawEvent) : ∀ s : State,
    (run lim s raw).events.length ≤ raw.length * (s.held.length + raw.length + 3) ∧
    (run lim s raw).state.held.length ≤ s.held.length + raw.length := by
  induction raw with
  | nil => intro s; simp [run_nil]
  | cons e es ih =>
    intro s
    obtain ⟨a,b⟩ := step_size lim s e
    obtain ⟨c,d⟩ := ih (step lim s e).state
    rw [run_cons]
    simp only [List.length_append,List.length_cons]
    refine ⟨?_,by omega⟩
    have more := Nat.mul_le_mul_left es.length
      (show (step lim s e).state.held.length + es.length + 3 ≤ s.held.length + (es.length + 1) + 3 by omega)
    rw [Nat.succ_mul]
    omega

/-- The count is explicit in the inputs and the held buttons. -/
theorem runW_cost (lim : Limits) (s : State) (raw : List RawEvent) :
    (runW lim s raw).2 ≤ raw.length * (10 * (s.held.length + raw.length) + 40) + 1 := by
  have go (raw : List RawEvent) : ∀ (s : State) (rev : List Event), (loopW lim s rev raw).2 ≤
      rev.length + raw.length * (10 * (s.held.length + raw.length) + 40) + 1 := by
    induction raw with
    | nil => intro s rev; simp [loopW]
    | cons e es ih =>
      intro s rev
      obtain ⟨a,b⟩ := step_size lim s e
      have k := ih (step lim s e).state ((step lim s e).events.reverseAux rev)
      have more := Nat.mul_le_mul_left es.length (show 10 * ((step lim s e).state.held.length + es.length) + 40 ≤
        10 * (s.held.length + (es.length + 1)) + 40 by omega)
      simp only [List.reverseAux_eq,List.length_append,List.length_reverse] at k
      have split : (es.length + 1) * (10 * (s.held.length + (es.length + 1)) + 40) = _ := Nat.succ_mul ..
      simp only [loopW,stepCost,List.length_cons,List.reverseAux_eq]
      omega
  have := go raw s []
  simpa [runW] using this

end LeanGtk.Validator
