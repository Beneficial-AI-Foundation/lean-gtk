import LeanGtk.Event.Grab

/-! # Secure press eligibility (Plan.md §4.6 H-8)

Sample every presented geometry and every pointer change, including stationary
pointer updates during animation. Losing the pointer or window supplies none.
The gate runs on down. Waiting until release cannot turn a denied press into a tap.
-/

namespace LeanGtk.SecureAction

variable {μ : Type} {lim : Limits}

/-- One presented state of a window and its pointer, in host nanoseconds. -/
structure Sample (μ : Type) (lim : Limits) where
  ctx : Grab.Context μ lim
  time : Nat
  point : Option Point

/-- A visible layer blocks a secure button underneath it even if the layer is
disabled, decorative, or has no input handlers. Clips apply to all descendants. -/
def visible (p : Point) (t : LaidOut μ lim) : Bool :=
  !t.style.hidden && !t.source.props.hidden && t.source.props.opacity != 0 &&
    (!t.box.clip || decide (t.frame.contains p)) && t.clip.all (fun r => decide (r.contains p))

/-- Conservatively count the whole visible frame as covering the point. -/
def covers (p : Point) (t : HitTarget μ lim) : Bool :=
  decide (t.node.frame.contains p) && visible p t.node && t.ancestors.all (visible p)

/-- Pick the foremost visible layer, then check eligibility and live identity.
Reject ambiguous identities rather than sharing dwell time between siblings. -/
def candidate (ctx : Grab.Context μ lim) (point : Option Point) : Option Lifecycle.Owner :=
  match point with
  | none => none
  | some p =>
    let layers := HitTarget.frontToBack ctx.root
    match layers.find? (covers p) with
    | none => none
    | some t =>
      if t.accepts ctx.accept p && EventDispatch.soundPath t &&
          layers.countP (fun x => x.id == t.id) == 1 then
        Lifecycle.owner? ctx.session t.id
      else none

/-- Dwell time belongs to one particular appearance, including its birth frame. -/
structure State where
  last : Nat := 0
  dwell : Option (Lifecycle.Owner × Nat) := none
  deriving DecidableEq, Repr

/-- A gap, replacement, or clock regression restarts the qualifying interval. -/
def observe (s : State) (ctx : Grab.Context μ lim) (time : Nat) (point : Option Point) : State :=
  match candidate ctx point with
  | none => ⟨time,none⟩
  | some o =>
    match s.dwell with
    | some (prev,start) =>
      if prev = o ∧ s.last ≤ time then ⟨time,some (o,start)⟩ else ⟨time,some (o,time)⟩
    | none => ⟨time,some (o,time)⟩

/-- Authorize the currently routed target only after checking its actual press
position and the current lifecycle session. Elapsed time cannot cross lifetimes. -/
def permit (s : State) (ctx : Grab.Context μ lim) (time : Nat)
    (target : HitTarget μ lim) (p : Point) : Bool :=
  match s.dwell with
  | none => false
  | some (o,start) =>
    decide (s.last ≤ time ∧ start + lim.secureDelay ≤ time) &&
      target.id == o.id && target.accepts ctx.accept p &&
      candidate ctx (some p) == some o

/-- Replay a chronological trace without retaining it in runtime state. -/
def run (xs : List (Sample μ lim)) : State :=
  xs.foldl (fun s x => observe s x.ctx x.time x.point) {}

/-- What a window tells its monitor. A sample is one presented state. A reset says that something was
not observed, or that the geometry changed, so that every dwell starts anew. -/
inductive Observation (μ : Type) (lim : Limits) where
  /-- The presented tree with the pointer at one time. -/
  | sample (x : Sample μ lim)
  /-- Whatever was seen before does not count any more. -/
  | reset

/-- One observation. -/
def Observation.next (s : State) : Observation μ lim → State
  | .sample x => observe s x.ctx x.time x.point
  | .reset => {}

/-- The monitor after these observations, from the oldest on. -/
def replay (xs : List (Observation μ lim)) : State := xs.foldl Observation.next {}

/-- The samples after the last reset. -/
def sinceReset (xs : List (Observation μ lim)) : List (Sample μ lim) :=
  xs.foldl (fun acc x => match x with
    | .sample x => acc ++ [x]
    | .reset => []) []

/-- One more sample is the last one. -/
theorem sinceReset_sample (xs : List (Observation μ lim)) (x : Sample μ lim) :
    sinceReset (xs ++ [.sample x]) = sinceReset xs ++ [x] := by
  simp only [sinceReset,List.foldl_append,List.foldl_cons,List.foldl_nil]

private theorem split_last {α : Type} (P : List α → Prop) (nil : P [])
    (snoc : ∀ xs x, P xs → P (xs ++ [x])) (xs : List α) : P xs := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => exact nil
  | cons y ys ih => rw [List.reverse_cons]; exact snoc _ _ ih

/-- A replay with resets is an ordinary run over the samples after the last one. -/
theorem replay_run (xs : List (Observation μ lim)) : replay xs = run (sinceReset xs) := by
  refine split_last (fun xs => replay xs = run (sinceReset xs)) rfl ?_ xs
  intro xs x ih
  cases x with
  | sample x =>
    rw [sinceReset_sample]
    simp only [replay,run,List.foldl_append,List.foldl_cons,List.foldl_nil,Observation.next] at ih ⊢
    rw [ih]
  | reset => simp [replay,run,sinceReset,Observation.next]

/-- The samples after the last reset are the end of the observations, in the same order. What is
before them is nothing or ends with a reset. -/
theorem sinceReset_suffix (xs : List (Observation μ lim)) :
    ∃ pre, xs = pre ++ (sinceReset xs).map .sample ∧ (pre = [] ∨ ∃ p, pre = p ++ [.reset]) := by
  refine split_last (fun xs => ∃ pre, xs = pre ++ (sinceReset xs).map .sample ∧
    (pre = [] ∨ ∃ p, pre = p ++ [.reset])) ⟨[],rfl,.inl rfl⟩ ?_ xs
  intro xs x ih
  cases x with
  | sample x =>
    obtain ⟨pre,eq,last⟩ := ih
    refine ⟨pre,?_,last⟩
    rw [sinceReset_sample,List.map_append,← List.append_assoc,← eq]
    rfl
  | reset => exact ⟨xs ++ [.reset],by simp [sinceReset],.inr ⟨xs,rfl⟩⟩

/-- The front view at a point does not depend on a private text (review/PLAN.md §4b). -/
theorem candidate_same {g : String → String} {a b : Grab.Context μ lim} (root : a.root.cover g = b.root.cover g)
    (session : a.session.Same b.session) (accept : a.accept = b.accept)
    (blind : ∀ r, b.accept (r.cover g) = b.accept r) (p : Option Point) : candidate a p = candidate b p := by
  cases p with
  | none => rfl
  | some p =>
    have seen (t : LaidOut μ lim) : visible p (t.cover g) = visible p t := by
      simp only [visible,LaidOut.cover_source,Retained.cover_props,LaidOut.cover_style,LaidOut.cover_clip,LaidOut.cover_frame,LaidOut.cover_box]
    have cover (t : HitTarget μ lim) : covers p (t.cover g) = covers p t := by
      simp only [covers,HitTarget.cover,seen,LaidOut.cover_frame,List.all_map,Function.comp_def]
    have name (t : HitTarget μ lim) : (t.cover g).id = t.id := LaidOut.cover_id ..
    have one (ctx : Grab.Context μ lim) (same : ctx.accept = b.accept) :
        candidate ctx (some p) = candidate {ctx with root := ctx.root.cover g} (some p) := by
      simp only [candidate,HitTarget.frontToBack_cover,List.find?_map,Function.comp_def,cover]
      cases (HitTarget.frontToBack ctx.root).find? (covers p) with
      | none => rfl
      | some t =>
        simp only [Option.map_some,same,HitTarget.accepts_cover g b.accept blind,EventDispatch.soundPath_cover,name,
          List.countP_map,Function.comp_def]
    rw [one a accept,one b rfl,root]
    simp only [candidate,accept,session.owner]

end LeanGtk.SecureAction
