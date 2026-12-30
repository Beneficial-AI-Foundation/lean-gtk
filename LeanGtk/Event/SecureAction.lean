import LeanGtk.Event.Grab

/-! # Secure press eligibility (Plan.md §4.6 H-8)

Sample every presented geometry and every pointer change, including stationary
pointer updates during animation. Losing the pointer or window supplies none.
The gate runs on down. Waiting until release cannot turn a denied press into a tap.
`clear` says whether another layer lies over a target. It is asked at the press and for every view that is
presented while the target is held.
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

/-- A view with this identity is on the screen and shows these texts. -/
def Says (root : LaidOut μ lim) (id : NodeId) (words : List String) : Prop :=
  ∃ t ∈ HitTarget.frontToBack root, t.id = id ∧ t.node.words = words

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

/-- The picture that was drawn with this tree shows the whole view (`Composition.shows`): its whole frame is inside the window and no view around it cuts off
a part, it and everything around it is opaque and in its place, and nothing that is painted later touches its frame, also no text that leaves the frame of its own view and
no view that is just leaving. A tree without a picture was not drawn by a window. For it only the frames count. No router of a run gets such a tree
(`Spec.screen_composed`). -/
def Pictured (root : LaidOut μ lim) (id : NodeId) : Prop := root.composition.all (·.shows id) = true

instance (root : LaidOut μ lim) (id : NodeId) : Decidable (Pictured root id) := inferInstanceAs (Decidable (_ = _))

/-- The view on which the pointer rests: the frontmost one at this place, if the picture shows it. -/
def rests (ctx : Grab.Context μ lim) (point : Option Point) : Option Lifecycle.Owner :=
  (candidate ctx point).filter fun o => decide (Pictured ctx.root o.id)

/-- A layer that is drawn at all. -/
private def drawn (t : LaidOut μ lim) : Bool :=
  !t.style.hidden && !t.source.props.hidden && t.source.props.opacity != 0

/-- What the clips of one layer leave of an area. -/
private def clipped (r : Rect) (t : LaidOut μ lim) : Rect :=
  let r := if t.box.clip then r ∩ t.frame else r
  match t.clip with
  | none => r
  | some c => r ∩ c

/-- The visible area of a layer meets this area. Like `covers`, it counts the whole frame of the layer. -/
def overlaps (r : Rect) (t : HitTarget μ lim) : Bool :=
  (t.node :: t.ancestors).all drawn &&
    !decide ((t.node :: t.ancestors).foldl clipped (r ∩ t.node.frame)).IsEmpty

/-- The view with this identity is in the tree once, and no other layer lies over any part of it. A layer
counts if it is painted later and `covers` some place of the visible frame, whether it takes input or not.
What is inside the view belongs to it and does not count. Besides, the picture on the screen shows the whole frame of
the view (`Pictured`), so no part of it is clipped away or outside the window. -/
def Uncovered (root : LaidOut μ lim) (id : NodeId) : Prop :=
  (∃ before t after, HitTarget.paintOrder root = before ++ t :: after ∧ t.id = id ∧
    (∀ x ∈ before ++ after, x.id ≠ id) ∧
    ∀ x ∈ after, (∃ a ∈ x.ancestors, a.id = id) ∨
      ∀ p, t.node.visibleFrame.contains p → covers p x = false) ∧
  Pictured root id

/-- The check of `Uncovered`, in one pass over the layers and one over the picture. -/
def clear (root : LaidOut μ lim) (id : NodeId) : Bool :=
  let layers := HitTarget.frontToBack root
  layers.countP (·.id == id) == 1 &&
    ((layers.find? (·.id == id)).any fun t => (layers.takeWhile (·.id != id)).all fun x =>
      x.ancestors.any (·.id == id) || !overlaps t.node.visibleFrame x) &&
    decide (Pictured root id)

private theorem visible_split (p : Point) (t : LaidOut μ lim) (r : Rect) :
    ((clipped r t).contains p ∧ drawn t = true) ↔ (r.contains p ∧ visible p t = true) := by
  unfold clipped visible drawn
  cases t.box.clip <;> cases t.clip <;>
    simp only [Bool.false_eq_true,↓reduceIte,GRect.contains_inter,Bool.and_eq_true,Bool.not_true,
      Bool.not_false,Bool.true_or,Bool.false_or,Option.all_none,Option.all_some,decide_eq_true_eq,
      and_true] <;> grind

/-- The areas meet exactly if `covers` holds at a point of both. -/
theorem overlaps_iff (r : Rect) (t : HitTarget μ lim) :
    overlaps r t = true ↔ ∃ p, r.contains p ∧ covers p t = true := by
  have fold (p : Point) (ts : List (LaidOut μ lim)) (r : Rect) :
      ((ts.foldl clipped r).contains p ∧ ts.all drawn = true) ↔
        (r.contains p ∧ ts.all (visible p) = true) := by
    induction ts generalizing r with
    | nil => simp
    | cons t ts ih =>
      have one := visible_split p t r
      have rest := ih (clipped r t)
      simp only [List.foldl_cons,List.all_cons,Bool.and_eq_true]
      grind
  have area (q : Rect) : ¬q.IsEmpty ↔ ∃ p, q.contains p := by
    rw [GRect.isEmpty_iff]
    exact Classical.not_forall_not
  have cover (p : Point) : covers p t = true ↔
      t.node.frame.contains p ∧ (t.node :: t.ancestors).all (visible p) = true := by
    simp only [covers,Bool.and_eq_true,decide_eq_true_eq,List.all_cons,and_assoc]
  simp only [overlaps,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,area]
  constructor
  · rintro ⟨shown,p,here⟩
    have both := (fold p _ _).mp ⟨here,shown⟩
    rw [GRect.contains_inter] at both
    exact ⟨p,both.1.1,(cover p).mpr ⟨both.1.2,both.2⟩⟩
  · rintro ⟨p,inside,over⟩
    have over := (cover p).mp over
    have both := (fold p (t.node :: t.ancestors) (r ∩ t.node.frame)).mpr
      ⟨(GRect.contains_inter ..).mpr ⟨inside,over.1⟩,over.2⟩
    exact ⟨both.2,p,both.1⟩

/-- What an approved press needs of every later view: nothing lies over the button, and it shows the texts of the press. -/
def Stands (root : LaidOut μ lim) (id : NodeId) (p : Grab.Press μ) : Prop := Uncovered root id ∧ Says root id p.words

/-- `clear` decides `Uncovered`. -/
theorem clear_iff (root : LaidOut μ lim) (id : NodeId) :
    clear root id = true ↔ Uncovered root id := by
  have order : HitTarget.paintOrder root = (HitTarget.frontToBack root).reverse := by
    rw [HitTarget.frontToBack_eq,List.reverse_reverse]
  unfold clear Uncovered
  dsimp only
  rw [Bool.and_eq_true,decide_eq_true_eq]
  refine and_congr_left fun _ => ?_
  rw [order]
  generalize HitTarget.frontToBack root = layers
  have none (xs : List (HitTarget μ lim)) (no : ∀ x ∈ xs, x.id ≠ id) :
      xs.countP (·.id == id) = 0 := by
    rw [List.countP_eq_zero]
    exact fun x mem => by simpa using no x mem
  have shape (front back : List (HitTarget μ lim)) (t : HitTarget μ lim) (own : t.id = id)
      (first : ∀ x ∈ front, x.id ≠ id) :
      (front ++ t :: back).find? (·.id == id) = some t ∧
        (front ++ t :: back).takeWhile (·.id != id) = front := by
    constructor
    · rw [List.find?_append,List.find?_eq_none.mpr fun x mem => by simpa using first x mem]
      simp [own]
    · rw [List.takeWhile_append_of_pos fun x mem => by simpa using first x mem]
      simp [own]
  have layer (t x : HitTarget μ lim) :
      (x.ancestors.any (·.id == id) || !overlaps t.node.visibleFrame x) = true ↔
        ((∃ a ∈ x.ancestors, a.id = id) ∨
          ∀ p, t.node.visibleFrame.contains p → covers p x = false) := by
    have no : overlaps t.node.visibleFrame x = false ↔
        ∀ p, t.node.visibleFrame.contains p → covers p x = false := by
      rw [← Bool.not_eq_true,overlaps_iff]
      simp only [not_exists,not_and,Bool.not_eq_true]
    rw [Bool.or_eq_true,Bool.not_eq_true',no]
    simp
  constructor
  · intro ok
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨once,ok⟩ := ok
    cases found : layers.find? (·.id == id) with
    | none => rw [found] at ok; cases ok
    | some t =>
      rw [found] at ok
      obtain ⟨own,front,back,rfl,first⟩ := List.find?_eq_some_iff_append.mp found
      have own : t.id = id := by simpa using own
      have first : ∀ x ∈ front, x.id ≠ id := fun x mem => by simpa using first x mem
      rw [(shape front back t own first).2,Option.any_some,List.all_eq_true] at ok
      rw [List.countP_append,List.countP_cons,none front first] at once
      have last : ∀ x ∈ back, x.id ≠ id := by
        have zero : back.countP (·.id == id) = 0 := by simp [own] at once; simpa using once
        exact fun x mem => by simpa using List.countP_eq_zero.mp zero x mem
      refine ⟨back.reverse,t,front.reverse,by simp,own,?_,?_⟩
      · intro x mem
        rcases List.mem_append.mp mem with mem | mem
        · exact last x (List.mem_reverse.mp mem)
        · exact first x (List.mem_reverse.mp mem)
      · exact fun x mem => (layer t x).mp (ok x (List.mem_reverse.mp mem))
  · rintro ⟨before,t,after,eq,own,others,over⟩
    have eq : layers = after.reverse ++ t :: before.reverse := by
      have := congrArg List.reverse eq
      simpa using this
    subst eq
    have first : ∀ x ∈ after.reverse, x.id ≠ id := fun x mem =>
      others x (List.mem_append_right _ (List.mem_reverse.mp mem))
    have last : ∀ x ∈ before.reverse, x.id ≠ id := fun x mem =>
      others x (List.mem_append_left _ (List.mem_reverse.mp mem))
    obtain ⟨a,b⟩ := shape after.reverse before.reverse t own first
    simp only [a,b,Option.any_some,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
    refine ⟨?_,fun x mem => (layer t x).mpr (over x (List.mem_reverse.mp mem))⟩
    rw [List.countP_append,List.countP_cons,none _ first,none _ last]
    simp [own]

/-- Dwell time belongs to one particular appearance, including its birth frame. -/
structure State where
  last : Nat := 0
  dwell : Option (Lifecycle.Owner × Nat) := none
  deriving DecidableEq, Repr

/-- A gap, replacement, or clock regression restarts the qualifying interval. -/
def observe (s : State) (ctx : Grab.Context μ lim) (time : Nat) (point : Option Point) : State :=
  match rests ctx point with
  | none => ⟨time,none⟩
  | some o =>
    match s.dwell with
    | some (prev,start) =>
      if prev = o ∧ s.last ≤ time then ⟨time,some (o,start)⟩ else ⟨time,some (o,time)⟩
    | none => ⟨time,some (o,time)⟩

/-- Authorize the currently routed target only after checking its actual press
position and the current lifecycle session. Elapsed time cannot cross lifetimes.
No other layer may lie over any part of the target, also away from the press. -/
def permit (s : State) (ctx : Grab.Context μ lim) (time : Nat)
    (target : HitTarget μ lim) (p : Point) : Bool :=
  match s.dwell with
  | none => false
  | some (o,start) =>
    decide (s.last ≤ time ∧ start + lim.secureDelay ≤ time) &&
      target.id == o.id && target.accepts ctx.accept p &&
      candidate ctx (some p) == some o && clear ctx.root target.id

/-- Nothing lies over a target whose press is permitted. -/
theorem permit_clear {s : State} {ctx : Grab.Context μ lim} {time : Nat} {target : HitTarget μ lim} {p : Point}
    (ok : permit s ctx time target p = true) : Uncovered ctx.root target.id := by
  unfold permit at ok
  split at ok
  · cases ok
  · exact (clear_iff ..).mp (Bool.and_eq_true_iff.mp ok).2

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

private theorem pictured_same {a b : LaidOut μ lim} (same : a.composition = b.composition) (id : NodeId) :
    decide (Pictured a id) = decide (Pictured b id) := decide_eq_decide.mpr (by simp only [Pictured,same])

/-- Whether something lies over a view does not depend on a private text (review/PLAN.md §4b). -/
theorem clear_cover (g : String → String) (root : LaidOut μ lim) (id : NodeId) : clear (root.cover g) id = clear root id := by
  have name (t : HitTarget μ lim) : (t.cover g).id = t.id := LaidOut.cover_id ..
  have area (r : Rect) (t : HitTarget μ lim) : overlaps r (t.cover g) = overlaps r t := by
    have drawn_same (t : LaidOut μ lim) : drawn (t.cover g) = drawn t := by
      simp only [drawn,LaidOut.cover_style,LaidOut.cover_source,Retained.cover_props]
    have clipped_same (r : Rect) (t : LaidOut μ lim) : clipped r (t.cover g) = clipped r t := by
      simp only [clipped,LaidOut.cover_box,LaidOut.cover_frame,LaidOut.cover_clip]
    simp only [overlaps,HitTarget.cover,← List.map_cons (f := LaidOut.cover g),List.all_map,List.foldl_map,
      Function.comp_def,drawn_same,clipped_same,LaidOut.cover_frame]
  simp only [clear,pictured_same (root.cover_composition g),HitTarget.frontToBack_cover,List.countP_map,List.find?_map,List.takeWhile_map,Function.comp_def,name,
    Option.any_map,List.all_map,area]
  simp only [HitTarget.cover,List.any_map,Function.comp_def,LaidOut.cover_id,LaidOut.cover_visibleFrame]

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

/-- Where the pointer rests does not depend on a private text. -/
theorem rests_same {g : String → String} {a b : Grab.Context μ lim} (root : a.root.cover g = b.root.cover g)
    (session : a.session.Same b.session) (accept : a.accept = b.accept)
    (blind : ∀ r, b.accept (r.cover g) = b.accept r) (p : Option Point) : rests a p = rests b p := by
  have drawn : a.root.composition = b.root.composition := by
    rw [← LaidOut.cover_composition g a.root,root,LaidOut.cover_composition]
  simp only [rests,candidate_same root session accept blind,pictured_same drawn]

/-- A press on a protected view is permitted or not, whatever the private texts are. -/
theorem permit_same {g : String → String} {a b : Grab.Context μ lim} (root : a.root.cover g = b.root.cover g)
    (session : a.session.Same b.session) (accept : a.accept = b.accept)
    (blind : ∀ r, b.accept (r.cover g) = b.accept r) (s : State) (time : Nat) (p : Point) {t u : HitTarget μ lim}
    (target : t.cover g = u.cover g) : permit s a time t p = permit s b time u p := by
  have id : t.id = u.id := by
    have name (t : HitTarget μ lim) : (t.cover g).id = t.id := LaidOut.cover_id ..
    rw [← name t,target,name]
  have fits : t.accepts a.accept p = u.accepts b.accept p := by
    rw [accept,← HitTarget.accepts_cover g b.accept blind,target,HitTarget.accepts_cover g b.accept blind]
  have open_ : clear a.root u.id = clear b.root u.id := by
    rw [← clear_cover g a.root,root,clear_cover]
  simp only [permit,candidate_same root session accept blind,fits,id,open_]

end LeanGtk.SecureAction
