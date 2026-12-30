import LeanGtk.Event.Grab

/-! # Which view gets a pinch (Plan.md §4.6 H-1, H-3, H-4; issue #45)

The view is chosen once, when the gesture begins: the innermost one at that place that has
`.onMagnify`. It gets every later event of the gesture, wherever the pointer is then. After each new
presentation it is looked up again by identity and lifetime. If it is gone, hidden, disabled or
without its handler, it is told `cancelled` through the handler it had, and the rest of the gesture
goes to nobody.

A pinch has nothing to do with the grab of a mouse button. It takes no click, hover, focus or scroll
from another view, and none of these ends it.
-/

namespace LeanGtk.Magnify

variable {μ : Type} {lim : Limits}

/-- The view itself handles a pinch. -/
def names (r : Retained μ) : Bool := r.handlers.onMagnify.isSome

/-- The innermost view with a handler among `t` and the views around it, if its frame contains the
place. -/
def climb (p : Point) (t : LaidOut μ lim) : List (LaidOut μ lim) → Option (HitTarget μ lim)
  | [] => if names t.source ∧ t.frame.contains p then some ⟨t,[]⟩ else none
  | a :: as => if names t.source ∧ t.frame.contains p then some ⟨t,a :: as⟩ else climb p a as

/-- The view for a gesture that begins at `p`. The hit test finds the front view among those that take
input and those that handle a pinch. So a control in front covers what lies behind it, as for a click.
From there the question goes outwards. -/
def pick (ctx : Grab.Context μ lim) (p : Point) : Option (Grab.Recipient μ lim) := do
  let front ← hitTest ctx.root p fun r => ctx.accept r || names r
  let t ← climb p front.node front.ancestors
  guard (EventDispatch.soundPath t)
  let o ← Lifecycle.owner? ctx.session t.id
  return {target := t,birth := o.birth}

/-- An open gesture that a view follows: the view as last presented, and the last place. -/
structure Held (μ : Type) (lim : Limits) where
  /-- The view, with its lifetime. -/
  recipient : Grab.Recipient μ lim
  /-- The last place, in the window. -/
  last : Point

/-- The view that follows the open gesture. `none` without a gesture, and also if nobody follows it. -/
abbrev State (μ : Type) (lim : Limits) := Option (Held μ lim)

/-- The identity and lifetime of the view. -/
def owner (s : State μ lim) : Option Lifecycle.Owner := s.map (·.recipient.owner)

/-- One event for one view, with the place in the window. -/
structure Delivery (μ : Type) (lim : Limits) where
  /-- The view that gets it. -/
  recipient : Grab.Recipient μ lim
  /-- What happened. -/
  event : MagnifyEvent

/-- What the handler of the view says. It is asked with the place relative to the view. -/
def Delivery.message (d : Delivery μ lim) : Option μ :=
  d.recipient.target.handlers.onMagnify.map fun f =>
    f {d.event with position := d.event.position - d.recipient.target.node.origin}

/-- The messages in order. -/
def messages (ds : List (Delivery μ lim)) : List μ := ds.filterMap Delivery.message

/-- Break the gesture off for the view that follows it. -/
def finish (s : State μ lim) : List (Delivery μ lim) :=
  s.toList.map fun h => ⟨h.recipient,{phase := .cancelled,position := h.last}⟩

/-- Look the view up in a new presentation. -/
def repair (ctx : Grab.Context μ lim) (s : State μ lim) : State μ lim × List (Delivery μ lim) :=
  match s with
  | none => (none,[])
  | some h =>
    match Grab.refresh {ctx with accept := names} h.recipient with
    | some r => (some {h with recipient := r},[])
    | none => (none,finish s)

/-- One validated event. `choose` is asked only when a gesture begins. -/
def step (choose : Point → Option (Grab.Recipient μ lim)) (s : State μ lim) (e : MagnifyEvent) :
    State μ lim × List (Delivery μ lim) :=
  match e.phase with
  | .began =>
    match choose e.position with
    | some r => (some ⟨r,e.position⟩,finish s ++ [⟨r,e⟩])
    | none => (none,finish s)
  | .changed => (s.map ({· with last := e.position}),s.toList.map fun h => ⟨h.recipient,e⟩)
  | .ended | .cancelled => (none,s.toList.map fun h => ⟨h.recipient,e⟩)

/-- Several validated events in order. -/
def run (choose : Point → Option (Grab.Recipient μ lim)) (s : State μ lim) :
    List MagnifyEvent → State μ lim × List (Delivery μ lim)
  | [] => (s,[])
  | e :: es =>
    let one := step choose s e
    let rest := run choose one.1 es
    (rest.1,one.2 ++ rest.2)

/-- The grammar of what views are told, between two owners of the gesture. Only without an owner can a
gesture begin. Everything after it goes to the same lifetime of the same view, until one event ends
it. -/
inductive Told : Option Lifecycle.Owner → List (Delivery μ lim) → Option Lifecycle.Owner → Prop where
  | nil (s) : Told s [] s
  | began {r : Grab.Recipient μ lim} {e : MagnifyEvent} {ds final} : e.phase = .began →
      Told (some r.owner) ds final → Told none (⟨r,e⟩ :: ds) final
  | changed {r : Grab.Recipient μ lim} {e : MagnifyEvent} {ds final} : e.phase = .changed →
      Told (some r.owner) ds final → Told (some r.owner) (⟨r,e⟩ :: ds) final
  | last {r : Grab.Recipient μ lim} {e : MagnifyEvent} {ds final} : e.phase.last = true →
      Told none ds final → Told (some r.owner) (⟨r,e⟩ :: ds) final

/-- Two pieces of a history join. -/
theorem Told.append {a b c : Option Lifecycle.Owner} {xs ys : List (Delivery μ lim)}
    (x : Told a xs b) (y : Told b ys c) : Told a (xs ++ ys) c := by
  induction x with
  | nil => exact y
  | began p _ ih => exact .began p (ih y)
  | changed p _ ih => exact .changed p (ih y)
  | last p _ ih => exact .last p (ih y)

/-- Breaking off is the last event of the gesture. -/
theorem finish_told (s : State μ lim) : Told (owner s) (finish s) none := by
  cases s with
  | none => exact .nil _
  | some h => exact .last (r := h.recipient) rfl (.nil _)

/-- One event continues the history, whoever is chosen. -/
theorem step_told (choose : Point → Option (Grab.Recipient μ lim)) (s : State μ lim)
    (e : MagnifyEvent) : Told (owner s) (step choose s e).2 (owner (step choose s e).1) := by
  unfold step
  split
  · rename_i began
    split
    · exact (finish_told s).append (.began began (.nil _))
    · exact finish_told s
  · rename_i changed
    cases s with
    | none => exact .nil _
    | some h => exact .changed (r := h.recipient) changed (.nil _)
  all_goals
    rename_i ends
    cases s with
    | none => exact .nil _
    | some h => exact .last (r := h.recipient) (by rw [ends]; rfl) (.nil _)

/-- After an event somebody follows the gesture only if it is still open. -/
theorem step_open (choose : Point → Option (Grab.Recipient μ lim)) (s : State μ lim)
    (e : MagnifyEvent) (h : (step choose s e).1.isSome = true) : e.phase.last = false := by
  unfold step at h
  split at h
  all_goals first
    | (rename_i eq; rw [eq]; rfl)
    | cases h

/-- Nobody is told anything while nobody follows the gesture and nobody is chosen. -/
theorem run_silent (choose : Point → Option (Grab.Recipient μ lim)) (none : ∀ p, choose p = none)
    (es : List MagnifyEvent) : run choose Option.none es = (Option.none,[]) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have one : step choose Option.none e = (Option.none,[]) := by
      unfold step
      split <;> simp [none,finish]
    simp only [run,one,ih,List.append_nil]

/-- A new presentation never hands the gesture to another view. -/
theorem repair_told (ctx : Grab.Context μ lim) (s : State μ lim) :
    Told (owner s) (repair ctx s).2 (owner (repair ctx s).1) := by
  cases s with
  | none => exact .nil _
  | some h =>
    unfold repair
    dsimp only
    split
    · rename_i r found
      simp only [owner,Option.map_some,Grab.refresh_owner _ _ _ found]
      exact .nil _
    · exact finish_told (some h)

/-- After a new presentation the view that follows the gesture is one of the new tree, visible,
enabled and with a handler, and it is the same one as before. -/
theorem repair_live (ctx : Grab.Context μ lim) (s : State μ lim) (h : Held μ lim)
    (kept : (repair ctx s).1 = some h) :
    owner s = some h.recipient.owner ∧ h.recipient.target ∈ HitTarget.frontToBack ctx.root ∧
      ∃ p, h.recipient.target.Eligible names p := by
  cases s with
  | none => simp [repair] at kept
  | some old =>
    unfold repair at kept
    dsimp only at kept
    split at kept
    · rename_i r found
      cases kept
      refine ⟨by simp [owner,Grab.refresh_owner _ _ _ found],?_,?_⟩
      · exact (Grab.refresh_live _ _ _ found).1
      · exact (Grab.refresh_live _ _ _ found).2
    · cases kept

private theorem climb_some {root : LaidOut μ lim} (p : Point) (t : LaidOut μ lim)
    (as : List (LaidOut μ lim)) (r : HitTarget.Route root t as) (n : HitTarget μ lim)
    (h : climb p t as = some n) :
    HitTarget.Route root n.node n.ancestors ∧ names n.node.source ∧ n.node.frame.contains p ∧
      ∃ inner, t :: as = inner ++ n.node :: n.ancestors ∧
        ∀ i ∈ inner, ¬(names i.source = true ∧ i.frame.contains p) := by
  induction as generalizing t with
  | nil =>
    simp only [climb] at h
    split at h
    · rename_i ok
      cases h
      exact ⟨r,ok.1,ok.2,[],rfl,by simp⟩
    · cases h
  | cons a as ih =>
    simp only [climb] at h
    split at h
    · rename_i ok
      cases h
      exact ⟨r,ok.1,ok.2,[],rfl,by simp⟩
    · rename_i no
      cases r with
      | child up mem =>
        obtain ⟨route,named,inside,inner,eq,none⟩ := ih a up h
        exact ⟨route,named,inside,t :: inner,by rw [eq]; rfl,List.forall_mem_cons.mpr ⟨no,none⟩⟩

private theorem climb_none (p : Point) (t : LaidOut μ lim) (as : List (LaidOut μ lim))
    (h : ∀ i ∈ t :: as, names i.source = false) : climb p t as = none := by
  induction as generalizing t with
  | nil => simp [climb,h t]
  | cons a as ih => simp [climb,h t,ih a fun i mem => h i (List.mem_cons_of_mem _ mem)]

/-- The view that is chosen has a handler and contains the place, and a hit test for the views with a
handler accepts it. It is on the path of the front view, and those further inside do not handle a
pinch there. -/
theorem pick_some (ctx : Grab.Context μ lim) (p : Point) (r : Grab.Recipient μ lim)
    (h : pick ctx p = some r) :
    HitTarget.Route ctx.root r.target.node r.target.ancestors ∧ r.target.Eligible names p ∧
      Lifecycle.owner? ctx.session r.target.id = some r.owner ∧
      ∃ front, hitTest ctx.root p (fun x => ctx.accept x || names x) = some front ∧
        ∃ inner, front.node :: front.ancestors = inner ++ r.target.node :: r.target.ancestors ∧
          ∀ i ∈ inner, ¬(names i.source = true ∧ i.frame.contains p) := by
  simp only [pick,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨front,hit,t,found,_,_,o,live,eq⟩ := h
  cases eq
  obtain ⟨route,named,inside,inner,path,none⟩ :=
    climb_some p _ _ (HitTarget.route _ _ _ _ hit) _ found
  obtain ⟨_,_,allowed,above⟩ := ((HitTarget.hit_iff _ _ _ _).mp hit).1
  have all : ∀ a ∈ inner ++ t.node :: t.ancestors, HitTarget.Allows a p := by
    rw [← path]
    exact List.forall_mem_cons.mpr ⟨allowed,above⟩
  refine ⟨route,⟨named,inside,all _ (by simp),fun a mem => all a (by simp [mem])⟩,?_,
    front,hit,inner,path,none⟩
  have same : o.id = t.id := by
    unfold Lifecycle.owner? at live
    split at live
    · cases live; rfl
    · cases live
  rw [live]
  exact congrArg some (by cases o; cases same; rfl)

/-! What holds for every target of the tree and for the view that follows a pinch holds for every view that is told
something. -/

/-- The view that follows the gesture has the property. -/
def Holds (R : HitTarget μ lim → Prop) (s : State μ lim) : Prop := ∀ h, s = some h → R h.recipient.target

theorem finish_tells {R : HitTarget μ lim → Prop} {s : State μ lim} (held : Holds R s) :
    ∀ d ∈ finish s, R d.recipient.target := by
  cases s with
  | none => simp [finish]
  | some h => simpa [finish] using held h rfl

theorem step_tells {R : HitTarget μ lim → Prop} {choose : Point → Option (Grab.Recipient μ lim)}
    (chosen : ∀ p r, choose p = some r → R r.target) {s : State μ lim} (held : Holds R s) (e : MagnifyEvent) :
    Holds R (step choose s e).1 ∧ ∀ d ∈ (step choose s e).2, R d.recipient.target := by
  have nobody : Holds R (none : State μ lim) := fun _ no => nomatch no
  have same : ∀ d ∈ s.toList.map fun h => (⟨h.recipient,e⟩ : Delivery μ lim), R d.recipient.target := by
    cases s with
    | none => simp
    | some h => simpa using held h rfl
  unfold step
  split
  · split
    · rename_i r found
      have own := chosen _ r found
      refine ⟨fun h eq => by cases eq; exact own,fun d mem => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact finish_tells held d mem
      · cases List.mem_singleton.mp mem; exact own
    · exact ⟨nobody,finish_tells held⟩
  · refine ⟨fun h eq => ?_,same⟩
    obtain ⟨old,found,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact held old found
  all_goals exact ⟨nobody,same⟩

theorem repair_tells {R : HitTarget μ lim → Prop} (ctx : Grab.Context μ lim)
    (tree : ∀ t ∈ HitTarget.frontToBack ctx.root, R t) {s : State μ lim} (held : Holds R s) :
    Holds R (repair ctx s).1 ∧ ∀ d ∈ (repair ctx s).2, R d.recipient.target := by
  refine ⟨fun h kept => tree _ (repair_live ctx s h kept).2.1,?_⟩
  cases s with
  | none => simp [repair]
  | some h =>
    unfold repair
    dsimp only
    split
    · simp
    · exact finish_tells held

/-- Nobody is chosen in a tree without a handler. -/
theorem pick_silent (ctx : Grab.Context μ lim) (p : Point)
    (none : ∀ n ∈ HitTarget.paintOrder ctx.root, names n.node.source = false) :
    pick ctx p = Option.none := by
  cases found : pick ctx p with
  | none => rfl
  | some r =>
    obtain ⟨route,ok,_⟩ := pick_some ctx p r found
    have mem : ∀ {t as}, HitTarget.Route ctx.root t as →
        HitTarget.mk t as ∈ HitTarget.paintOrder ctx.root := HitTarget.mem_route
    have := none _ (mem route)
    rw [ok.1] at this
    cases this

end LeanGtk.Magnify
