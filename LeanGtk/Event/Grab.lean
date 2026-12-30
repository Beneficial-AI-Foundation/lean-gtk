import LeanGtk.Event.Dispatch
import LeanGtk.Event.Validate
import LeanGtk.Event.Gesture.Press
import LeanGtk.Tree.Lifecycle

/-! # Lifetime-aware implicit pointer grabs (Plan.md §4.6 H-4, §3.3)

One window pointer owns one press. Other button transitions during that press
are chord observations. A target delivery is distinct from its capture/bubble
observers. Stopping propagation cannot suppress the owner's terminal delivery.
A synthetic release is cancellation and never a click. A press on a control is a
click if it ends over that control. The time and movement limits of the tap
gesture are for the other views with a tap handler (H-6).
-/

namespace LeanGtk.Grab

open EventDispatch

variable {μ : Type} {lim : Limits}

/-- Use the same presentation and lifecycle session for all inputs in a batch. -/
structure Context (μ : Type) (lim : Limits) where
  root : LaidOut μ lim
  session : Lifecycle.Session μ
  accept : Retained μ → Bool := HitTarget.defaultAccept
  primary : UInt8 := 1
  /-- How far the pointer may move during a tap on a view that is no control, in 1/64 pixel. -/
  slop : Nat := 8 * 64
  /-- How long a tap on a view that is no control may last, in nanoseconds. -/
  tapLimit : Nat := 250000000

/-- What an approved press on a protected view keeps of it. The release sends this message, and a new view that shows other
texts in the button ends the press. -/
structure Press (μ : Type) where
  /-- The texts that the view showed (`LaidOut.words`). A secret is in them as bullets. -/
  words : List String
  /-- The message of a tap with its animation, from the view itself or the nearest view around it that has one. -/
  tap : Option (μ × Option Animation) := none
  /-- The stamp of the display on the press, if it had one. -/
  stamp : Option UInt32 := none

/-- The stamps of the display say that a press on a protected view lasted `Limits.secureHold` or longer. They count whole
milliseconds and wrap after 2³². If the later one is behind the earlier one by up to half a turn, then the clock of the display
went back, and the stamps say nothing. They say nothing either if one is missing or if the limit is zero, which means no limit. -/
def tooLong (lim : Limits) (first last : Option UInt32) : Bool :=
  match first, last with
  | some a, some b =>
    let d := (b - a).toNat
    decide (d < 2147483648 ∧ 0 < lim.secureHold ∧ lim.secureHold ≤ d * 1000000)
  | _, _ => false

/-- Two equal stamps are no time apart. -/
theorem tooLong_same (a : Option UInt32) : tooLong lim a a = false := by
  cases a <;> simp [tooLong] <;> omega

/-- The texts that a view and the views in it draw, in order, and their accessible names and values. A view that is not
drawn has none. The text of a password field is its bullets. Pictures, colours and what a view paints itself are no texts. -/
def _root_.LeanGtk.LaidOut.words (t : LaidOut μ lim) : List String :=
  let p := t.source.props
  if t.style.hidden || p.hidden || p.opacity == 0 then [] else
    p.text :: p.label :: (p.accessibilityLabel.toList ++ p.accessibilityValue.toList ++
      t.children.toList.attach.flatMap fun c => LaidOut.words c.val)
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp c.property)
  cases t
  simp at h ⊢
  omega

/-- The message of a tap on this view with its animation: that of the view itself, else of the nearest view around it. -/
def tapOf (t : HitTarget μ lim) : Option (μ × Option Animation) :=
  (t.node :: t.ancestors).findSome? fun n => n.source.handlers.onTap.map (·,n.source.props.tapAnimation)

/-- The command that such a tap chooses. -/
def commandOf (t : HitTarget μ lim) : Option CommandRef :=
  ((t.node :: t.ancestors).find? (·.source.handlers.onTap.isSome)).bind (·.source.props.command)

/-- What a press on this view with this stamp keeps. -/
def Press.of (t : HitTarget μ lim) (stamp : Option UInt32 := none) : Press μ := {words := t.node.words,tap := tapOf t,stamp}

/-- A target with the birth frame of this particular appearance. -/
structure Recipient (μ : Type) (lim : Limits) where
  target : HitTarget μ lim
  birth : Nat
  /-- What the approved press kept, only for the holder of the grab and only if it is protected. It holds a message of the
  program. It is gone as soon as nothing holds the pointer: after the release, after every cancellation (the time, a cover,
  other texts, a lost focus, a new scale), when the view is withdrawn and when the window ends. So a message of a session that
  has ended is here only as long as the user still holds the button. An unprotected holder keeps nothing
  (`secure_press_kept`), and a view under the pointer or in a gesture gets none (`pick`, `hoverAt`). -/
  press : Option (Press μ) := none
  /-- A backend that keeps the stamps of the display to itself found by them that this press is too long (`spend`). -/
  spent : Bool := false

/-- The owner includes the lifetime, so rebuilding an old address cannot steal a grab. -/
def Recipient.owner (r : Recipient μ lim) : Lifecycle.Owner := ⟨r.target.id,r.birth⟩

/-- Its approved press and this release are too far apart by their stamps, or a backend has said so. Only a protected holder
has an approved press. -/
def Recipient.overheld (r : Recipient μ lim) (p : PointerEvent) : Bool :=
  r.press.any fun k => r.spent || tooLong lim k.stamp p.gestureTimeMs

/-- A terminal event must match both the lifetime and the physical button. -/
structure Token where
  owner : Lifecycle.Owner
  button : UInt8
  deriving DecidableEq, Repr

/-- A press retains the last valid route for cancellation, including on removal. -/
structure Held (μ : Type) (lim : Limits) where
  recipient : Recipient μ lim
  button : UInt8
  gesture : Gesture.Press.State
  /-- Device counter on the initiating press, preserved across route repairs. -/
  downTimeMs : Option UInt32 := none

/-- The only persistent press state. Clear it by release, repair or shutdown. -/
abbrev State (μ : Type) (lim : Limits) := Option (Held μ lim)

/-- The holder keeps this from its press. -/
def keep (s : State μ lim) (p : Press μ) : State μ lim :=
  s.map fun h => {h with recipient := {h.recipient with press := some p}}

/-- Identify the outstanding obligation. -/
def token (s : State μ lim) : Option Token :=
  s.map fun h => ⟨h.recipient.owner,h.button⟩

/-- That does not change who holds the pointer. -/
theorem token_keep (s : State μ lim) (p : Press μ) : token (keep s p) = token s := by cases s <;> rfl

/-- If `late`, a release ends this hold with a cancellation, provided that the holder is protected. A backend whose events have
no stamps says so just before the release, by the stamps that it has beside them. -/
def spend : Bool → State μ lim → State μ lim
  | true, s => s.map fun h => {h with recipient := {h.recipient with spent := true}}
  | false, s => s

/-- That does not change who holds the pointer. -/
theorem token_spend (late : Bool) (s : State μ lim) : token (spend late s) = token s := by cases late <;> cases s <;> rfl

/-- What is held after it is held with the same button, and it is marked if `late`. -/
theorem spend_held {late : Bool} {s : State μ lim} {h : Held μ lim} (held : spend late s = some h) :
    (∃ k, s = some k ∧ h.button = k.button ∧ h.recipient.target = k.recipient.target) ∧ (late = true → h.recipient.spent = true) := by
  cases s with
  | none => cases late <;> cases held
  | some k => cases late <;> cases held <;> exact ⟨⟨_,rfl,rfl,rfl⟩,by simp⟩

/-- An event delivered to one node, even if it has no application handler. -/
structure Delivery (μ : Type) (lim : Limits) where
  recipient : Recipient μ lim
  signal : Signal

/-- Capture and bubble for this target delivery. -/
def Delivery.calls (d : Delivery μ lim) (h : Handler μ lim := controls) : List (Call μ lim) :=
  EventDispatch.run d.recipient.target d.signal h

/-- Non-pairing observations cannot open or close a press. -/
def observation : Signal → Bool
  | .input _ | .chord _ | .hover _ => true
  | _ => false

/-- The target trace grammar. Only idle pointers can begin a press. While held,
all observations and the unique terminal go to that same owner. Traces may end
with a pending obligation, carried across batches until completion. -/
inductive Paired : Option Token → List (Delivery μ lim) → Option Token → Prop where
  | nil (s) : Paired s [] s
  | down {r : Recipient μ lim} {b p ds final} :
      Paired (some ⟨r.owner,b⟩) ds final → Paired none (⟨r,.down b p⟩ :: ds) final
  | up {r : Recipient μ lim} {b p tap ds final} :
      Paired none ds final → Paired (some ⟨r.owner,b⟩) (⟨r,.up b p tap⟩ :: ds) final
  | cancel {r : Recipient μ lim} {b ds final} :
      Paired none ds final → Paired (some ⟨r.owner,b⟩) (⟨r,.cancel b⟩ :: ds) final
  | observe {r : Recipient μ lim} {sig ds s final} :
      observation sig → (∀ k, s = some k → k.owner = r.owner) →
      Paired s ds final → Paired s (⟨r,sig⟩ :: ds) final

/-- Traces join precisely at the outstanding owner and button. -/
theorem Paired.append {a b c : Option Token} {xs ys : List (Delivery μ lim)}
    (hx : Paired a xs b) (hy : Paired b ys c) : Paired a (xs ++ ys) c := by
  induction hx with
  | nil => exact hy
  | down _ ih => exact .down (ih hy)
  | up _ ih => exact .up (ih hy)
  | cancel _ ih => exact .cancel (ih hy)
  | observe obs same _ ih => exact .observe obs same (ih hy)

/-- A checked routing result. The proof is erased, leaving the next grab and
the concrete deliveries in order, before messages are applied. -/
structure Batch (μ : Type) (lim : Limits) (initial : Option Token) where
  state : State μ lim
  deliveries : List (Delivery μ lim)
  paired : Paired initial deliveries (token state)

/-- Ordered observer messages, produced once per handler slot and delivery. -/
def Batch.messages {start : Option Token} (b : Batch μ lim start)
    (h : Handler μ lim := controls) : List μ :=
  b.deliveries.flatMap fun d => EventDispatch.messages (d.calls h)

/-- Bind two stages without losing a cancellation emitted by the first one. -/
def Batch.thenDo {start : Option Token} (b : Batch μ lim start)
    (next : (s : State μ lim) → Batch μ lim (token s)) : Batch μ lim start :=
  let c := next b.state
  ⟨c.state,b.deliveries ++ c.deliveries,b.paired.append c.paired⟩

private def idle (s : State μ lim) : Batch μ lim (token s) := ⟨s,[],.nil _⟩

/-- Release a live grab on close, loss of input or explicit cancellation. -/
def finish (s : State μ lim) : Batch μ lim (token s) :=
  match s with
  | none => idle none
  | some h => ⟨none,[⟨h.recipient,.cancel h.button⟩],.cancel (.nil _)⟩

/-- Resolve the topmost eligible owner with the current birth frame. -/
def pick (ctx : Context μ lim) (p : Point) : Option (Recipient μ lim) := do
  let t ← hitTest ctx.root p ctx.accept
  guard (soundPath t)
  let o ← Lifecycle.owner? ctx.session t.id
  return {target := t,birth := o.birth}

/-- Nobody has said anything about it yet. -/
theorem pick_spent {ctx : Context μ lim} {p : Point} {r : Recipient μ lim} (h : pick ctx p = some r) : r.spent = false := by
  simp only [pick,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,eq⟩ := h
  cases eq
  rfl

private def live (ctx : Context μ lim) (id : NodeId) (n : HitTarget μ lim) : Bool :=
  let v := n.node.visibleFrame
  n.id == id && soundPath n && n.accepts ctx.accept ⟨v.x0,v.y0⟩

/-- A moved node retains ownership while it is eligible somewhere. The
current pointer can be entirely outside the window. -/
def refresh (ctx : Context μ lim) (r : Recipient μ lim) : Option (Recipient μ lim) :=
  if Lifecycle.owner? ctx.session r.target.id = some r.owner then
    ((HitTarget.frontToBack ctx.root).find? (live ctx r.target.id)).map fun t => {r with target := t}
  else none

/-- A refreshed route cannot silently change owners. -/
theorem refresh_owner (ctx : Context μ lim) (r q : Recipient μ lim)
    (h : refresh ctx r = some q) : q.owner = r.owner := by
  unfold refresh at h
  split at h
  · obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
    have hl := List.find?_some ht
    simp only [live, Bool.and_eq_true, beq_iff_eq] at hl
    simp [Recipient.owner,hl.1.1]
  · contradiction

/-- What the press kept stays. -/
theorem refresh_press (ctx : Context μ lim) (r q : Recipient μ lim) (h : refresh ctx r = some q) : q.press = r.press := by
  unfold refresh at h
  split at h
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  · contradiction

/-- What a backend has said about it stays too. -/
theorem refresh_spent (ctx : Context μ lim) (r q : Recipient μ lim) (h : refresh ctx r = some q) : q.spent = r.spent := by
  unfold refresh at h
  split at h
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  · contradiction

private theorem refresh_with (ctx : Context μ lim) (r : Recipient μ lim) (press : Option (Press μ)) :
    refresh ctx {r with press} = (refresh ctx r).map fun q => {q with press} := by
  unfold refresh
  change (if Lifecycle.owner? ctx.session r.target.id = some r.owner then _ else _) = _
  split
  · simp only [Option.map_map]; rfl
  · rfl

/-- The path to a refreshed view has each view once, so its handlers run. -/
theorem refresh_sound (ctx : Context μ lim) (r q : Recipient μ lim) (h : refresh ctx r = some q) : soundPath q.target = true := by
  unfold refresh at h
  split at h
  · obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
    have hl := List.find?_some ht
    simp only [live, Bool.and_eq_true] at hl
    exact hl.1.2
  · contradiction

/-- A refreshed route is a view of the presented tree, and eligible at some place. -/
theorem refresh_live (ctx : Context μ lim) (r q : Recipient μ lim) (h : refresh ctx r = some q) :
    q.target ∈ HitTarget.frontToBack ctx.root ∧ ∃ p, q.target.Eligible ctx.accept p := by
  unfold refresh at h
  split at h
  · obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
    have hl := List.find?_some ht
    simp only [live, Bool.and_eq_true, HitTarget.accepts_iff] at hl
    exact ⟨List.mem_of_find?_eq_some ht,_,hl.2⟩
  · contradiction

/-- The view that keeps a grab does not depend on a private text (review/PLAN.md §4b). -/
theorem refresh_same {g : String → String} {a b : Context μ lim} (root : a.root.cover g = b.root.cover g)
    (session : a.session.Same b.session) (accept : a.accept = b.accept) (blind : ∀ r, b.accept (r.cover g) = b.accept r)
    {r q : Recipient μ lim} (target : r.target.cover g = q.target.cover g) (birth : r.birth = q.birth)
    (press : r.press = q.press) (spent : r.spent = q.spent) :
    (refresh a r).map (fun r => {r with target := r.target.cover g}) =
      (refresh b q).map fun r => {r with target := r.target.cover g} := by
  have name (t : HitTarget μ lim) : (t.cover g).id = t.id := LaidOut.cover_id ..
  have id : r.target.id = q.target.id := by rw [← name,target,name]
  have owner : r.owner = q.owner := by simp only [Recipient.owner,id,birth]
  have fits (c : Context μ lim) (same : c.accept = b.accept) (i : NodeId) (t : HitTarget μ lim) :
      live c i (t.cover g) = live c i t := by
    have blind : ∀ r, c.accept (r.cover g) = c.accept r := same ▸ blind
    simp only [live,name,EventDispatch.soundPath_cover,HitTarget.accepts_cover g c.accept blind,
      show (t.cover g).node = t.node.cover g from rfl,LaidOut.cover_visibleFrame]
  have found (c : Context μ lim) (same : c.accept = b.accept) (i : NodeId) :
      ((HitTarget.frontToBack c.root).find? (live c i)).map (HitTarget.cover g) =
        (HitTarget.frontToBack (c.root.cover g)).find? (live b i) := by
    have : live c i = (live b i : HitTarget μ lim → Bool) := by funext t; simp only [live,same]
    rw [HitTarget.frontToBack_cover,List.find?_map,this]
    exact congrArg (Option.map _) (congrArg (List.find? · _) (funext fun t => (fits b rfl i t).symm))
  unfold refresh
  rw [session.owner,id,owner]
  split
  · have := (found a accept q.target.id).trans ((congrArg (fun t => (HitTarget.frontToBack t).find? _) root).trans
      (found b rfl q.target.id).symm)
    have := congrArg (Option.map fun t => ({q with target := t} : Recipient μ lim)) this
    simpa only [Option.map_map,Function.comp_def,birth,press,spent] using this
  · rfl

/-- Run immediately after every committed presentation, even with no new input. -/
def repair (ctx : Context μ lim) (s : State μ lim) : Batch μ lim (token s) :=
  match s with
  | none => idle none
  | some h =>
    match he : refresh ctx h.recipient with
    | none => finish (some h)
    | some q =>
      ⟨some { h with recipient := q },[],by
        simp only [token, Option.map_some, refresh_owner ctx _ _ he]
        exact .nil _⟩


/-- Buttons, switches, checkboxes, segments, steppers, links and the rows of lists and menus all have
this kind. A press on one is a click, not a gesture. -/
def control (t : HitTarget μ lim) : Bool := t.node.source.kind == .button

private def config (ctx : Context μ lim) : Gesture.Press.Config :=
  { kind := .tap, button := ctx.primary, slop := ctx.slop, tapLimit := ctx.tapLimit }

private def observeIdle (ctx : Context μ lim) (p : Point) (e : Event) :
    Batch μ lim none :=
  match pick ctx p with
  | none => idle none
  | some r => ⟨none,[⟨r,.input e⟩],.observe rfl (by simp) (.nil _)⟩

private def start (ctx : Context μ lim) (now : Nat) (p : PointerEvent) (button : UInt8) :
    Batch μ lim none :=
  match pick ctx p.position with
  | none => idle none
  | some r =>
    let g := Gesture.Press.step (config ctx) .waiting (.event now ⟨.pointer p,false⟩)
    ⟨some ⟨r,button,g.1,p.gestureTimeMs⟩,[⟨r,.down button p⟩],.down (.nil _)⟩

private def track (h : Held μ lim) (next : Gesture.Press.State) (sig : Signal)
    (obs : observation sig) : Batch μ lim (token (some h)) :=
  ⟨some { h with gesture := next },[⟨h.recipient,sig⟩],
    .observe obs (by intro k hk; cases hk; rfl) (.nil _)⟩

@[noinline] private def counterPeriodNs : Nat := 2 ^ 32 * 1000000

-- Keep the recognizer's origin in host nanoseconds. Only the displacement
-- from that origin uses the wrapping millisecond counter. A backwards
-- sample outside the wrap window produces a large delta, failing the tap.
-- Host times spanning a complete counter cycle are ambiguous, so retain
-- the host duration in that case. No derived value leaves the recognizer.
private def tapTime (h : Held μ lim) (now : Nat) (stamp : Option UInt32) : Nat :=
  match h.gesture, h.downTimeMs, stamp with
  | .held stroke _, some first, some current =>
    if now ≥ stroke.start.time + counterPeriodNs then now
    else stroke.start.time + (current - first).toNat * 1000000
  | _, _, _ => now

-- A wheel has no pointer timestamp. Preserve its movement contribution
-- without advancing a stamped stroke to the (potentially delayed) host time.
private def scrollTime (h : Held μ lim) (now : Nat) : Nat :=
  match h.gesture, h.downTimeMs with
  | .held stroke _, some _ => stroke.last.time
  | _, _ => now

private def heldPointer (ctx : Context μ lim) (h : Held μ lim) (now : Nat)
    (p : PointerEvent) (synthetic : Bool) : Batch μ lim (token (some h)) :=
  let e := Event.mk (.pointer p) synthetic
  let result := Gesture.Press.step (config ctx) h.gesture (.event (tapTime h now p.gestureTimeMs) e)
  match p.action with
  | .up b =>
    if h.button ≠ b then track h result.1 (.chord p) rfl
    else if synthetic || h.recipient.overheld p then finish (some h)
    else
      let same := (pick ctx p.position).map Recipient.owner == some h.recipient.owner
      let tap := b == ctx.primary && same && (control h.recipient.target || result.2.isSome)
      ⟨none,[⟨h.recipient,.up h.button p tap⟩],.up (.nil _)⟩
  | .down _ => track h result.1 (.chord p) rfl
  | _ => track h result.1 (.input e) rfl

private def route (ctx : Context μ lim) (now : Nat) (e : Event) (s : State μ lim) :
    Batch μ lim (token s) :=
  if e.raw.resets then finish s else
  match e.raw with
  | .pointer p =>
    match s with
    | some h => heldPointer ctx h now p e.synthetic
    | none =>
      match p.action with
      | .down b => if e.synthetic then idle none else start ctx now p b
      | .up _ => idle none
      | _ => observeIdle ctx p.position e
  | .scroll p =>
    match s with
    | some h =>
      let result := Gesture.Press.step (config ctx) h.gesture (.event (scrollTime h now) e)
      track h result.1 (.input e) rfl
    | none => observeIdle ctx p.position e
  | _ => idle s

/-- Route a validated event at a monotonic host timestamp. A stale lifetime
is cancelled on its old route before processing this event. Non-pointer input
other than a reset is left for focus, shortcut and text routing. -/
def step (ctx : Context μ lim) (s : State μ lim) (now : Nat) (e : Event) :
    Batch μ lim (token s) :=
  (repair ctx s).thenDo (route ctx now e)

private def loop (ctx : Context μ lim) (now : Nat) {initial : Option Token}
    (s : State μ lim) (rev : List (Delivery μ lim)) (h : Paired initial rev.reverse (token s)) :
    List Event → Batch μ lim initial
  | [] => ⟨s,rev.reverse,h⟩
  | e :: es =>
    let b := step ctx s now e
    loop ctx now b.state (b.deliveries.reverseAux rev)
      (by simpa [List.reverseAux_eq_append] using h.append b.paired) es

/-- The view under the pointer is one of the drawn views. -/
theorem pick_mem (ctx : Context μ lim) (p : Point) (r : Recipient μ lim)
    (h : pick ctx p = some r) : r.target ∈ HitTarget.frontToBack ctx.root := by
  simp only [pick,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨t,hit,_,_,_,_,eq⟩ := h
  cases eq
  exact List.mem_of_find?_eq_some hit

/-- After an event the owner of the grab is a view of the tree that the event was routed in. -/
theorem step_target (ctx : Context μ lim) (s : State μ lim) (now : Nat) (e : Event)
    (h : Held μ lim) (kept : (step ctx s now e).state = some h) :
    h.recipient.target ∈ HitTarget.frontToBack ctx.root := by
  have pressed (p : PointerEvent) (b : UInt8) (x : Held μ lim)
      (eq : (start ctx now p b).state = some x) :
      x.recipient.target ∈ HitTarget.frontToBack ctx.root := by
    unfold start at eq
    split at eq
    · cases eq
    · rename_i found
      cases eq
      exact pick_mem ctx _ _ found
  have still (p : Point) (e : Event) : (observeIdle ctx p e).state = none := by
    unfold observeIdle
    split <;> rfl
  have routed (t : State μ lim)
      (ok : ∀ x, t = some x → x.recipient.target ∈ HitTarget.frontToBack ctx.root) :
      ∀ x, (route ctx now e t).state = some x → x.recipient.target ∈ HitTarget.frontToBack ctx.root := by
    intro x
    unfold route
    split
    · cases t <;> (intro eq; cases eq)
    obtain ⟨raw,synthetic⟩ := e
    cases t with
    | some y =>
      have own := ok y rfl
      cases raw with
      | pointer p =>
        dsimp only
        unfold heldPointer
        dsimp only
        repeat' split
        all_goals intro eq; cases eq
        all_goals exact own
      | _ => intro eq; cases eq; exact own
    | none =>
      cases raw with
      | pointer p =>
        obtain ⟨action,_,_,_⟩ := p
        cases action with
        | down b =>
          cases synthetic with
          | true => intro eq; cases eq
          | false => exact pressed _ _ x
        | up b => intro eq; cases eq
        | _ => intro eq; cases (still ..).symm.trans eq
      | scroll _ => intro eq; cases (still ..).symm.trans eq
      | _ => intro eq; cases eq
  refine routed (repair ctx s).state ?_ h kept
  intro x
  cases s with
  | none => simp [repair,idle]
  | some y =>
    simp only [repair]
    split
    · simp [finish]
    · rename_i q found
      intro eq
      cases eq
      unfold refresh at found
      split at found
      · obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp found
        exact List.mem_of_find?_eq_some ht
      · contradiction

/-- A grab that survives a new presentation is held by a view of the new tree. -/
theorem repair_target (ctx : Context μ lim) (s : State μ lim) (h : Held μ lim)
    (kept : (repair ctx s).state = some h) :
    h.recipient.target ∈ HitTarget.frontToBack ctx.root :=
  -- Text is not routed here, so this step is the repair alone.
  step_target ctx s 0 ⟨.text (.commit ""),false⟩ h (by
    simpa only [step,Batch.thenDo,route,RawEvent.resets,Bool.false_eq_true,↓reduceIte,idle] using kept)

/-! What holds for every target of the tree and for the owner of the grab holds for every target that is told
something. -/

/-- The view has the property, and what its press kept is from a view with the property. -/
def Recipient.Has (R : HitTarget μ lim → Prop) (r : Recipient μ lim) : Prop :=
  R r.target ∧ ∀ p, r.press = some p → ∃ t stamp, R t ∧ p = .of t stamp

/-- The owner of the grab has the property. -/
def Holds (R : HitTarget μ lim → Prop) (s : State μ lim) : Prop := ∀ h, s = some h → h.recipient.Has R

/-- An approved press on the holder keeps the property. -/
theorem Holds.keep {R : HitTarget μ lim → Prop} {s : State μ lim} (held : Holds R s) {t : HitTarget μ lim} (own : R t) (stamp : Option UInt32) :
    Holds R (keep s (.of t stamp)) := by
  intro h eq
  obtain ⟨g,was,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨(held g was).1,fun p eq => ⟨t,stamp,own,(Option.some.inj eq).symm⟩⟩

/-- The owner after a step, and everybody who was told something in it. -/
def Batch.Tells (R : HitTarget μ lim → Prop) {start : Option Token} (b : Batch μ lim start) : Prop :=
  Holds R b.state ∧ ∀ d ∈ b.deliveries, d.recipient.Has R

theorem finish_tells {R : HitTarget μ lim → Prop} {s : State μ lim} (held : Holds R s) : (finish s).Tells R := by
  cases s with
  | none => exact ⟨held,by simp [finish,idle]⟩
  | some h =>
    refine ⟨fun _ no => (nomatch no),?_⟩
    simpa [finish] using held h rfl

/-- **One event gives at most one press.** First a holder that is gone hears that its press is cancelled. Then the event itself
has at most one target. -/
theorem step_once (ctx : Context μ lim) (s : State μ lim) (now : Nat) (e : Event) : ∃ xs ys,
    (step ctx s now e).deliveries = xs ++ ys ∧ (∀ d ∈ xs, ∃ b, d.signal = .cancel b) ∧ ys.length ≤ 1 := by
  refine ⟨(repair ctx s).deliveries,(route ctx now e (repair ctx s).state).deliveries,rfl,?_,?_⟩
  · cases s with
    | none => simp [repair,idle]
    | some h =>
      unfold repair
      dsimp only
      split
      · simp [finish]
      · simp
  · have idles (p : Point) (e : Event) : (observeIdle ctx p e).deliveries.length ≤ 1 := by
      unfold observeIdle; split <;> simp [idle]
    have ends (t : State μ lim) : (finish t).deliveries.length ≤ 1 := by cases t <;> simp [finish,idle]
    have pick (c : Prop) [Decidable c] {t : Option Token} {a b : Batch μ lim t} (x : a.deliveries.length ≤ 1)
        (y : b.deliveries.length ≤ 1) : (if c then a else b).deliveries.length ≤ 1 := by split <;> assumption
    generalize (repair ctx s).state = t
    unfold route
    refine pick _ (ends t) ?_
    cases t with
    | none =>
      have starts (p : PointerEvent) (b : UInt8) : (start ctx now p b).deliveries.length ≤ 1 := by
        unfold start
        split
        · exact Nat.zero_le 1
        · exact Nat.le_refl 1
      cases e.raw with
      | pointer p =>
        dsimp only
        cases p.action with
        | down b => exact pick _ (Nat.zero_le 1) (starts _ _)
        | up => exact Nat.zero_le 1
        | _ => exact idles _ _
      | scroll p => exact idles _ _
      | _ => exact Nat.zero_le 1
    | some h =>
      have held (p : PointerEvent) (y : Bool) : (heldPointer ctx h now p y).deliveries.length ≤ 1 := by
        unfold heldPointer
        extract_lets
        cases p.action with
        | up => exact pick _ (Nat.le_refl 1) (pick _ (ends _) (Nat.le_refl 1))
        | _ => exact Nat.le_refl 1
      cases e.raw with
      | pointer p => exact held _ _
      | scroll p => exact Nat.le_refl 1
      | _ => exact Nat.zero_le 1

/-- **Only a press presses.** A step whose event is not one of a button that goes down gives no press. -/
theorem step_lifted (ctx : Context μ lim) (s : State μ lim) (now : Nat) (e : Event)
    (no : ∀ p b, e.raw = .pointer p → p.action ≠ .down b) : ∀ d ∈ (step ctx s now e).deliveries, ∀ b p, d.signal ≠ .down b p := by
  have idles (p : Point) (e : Event) : ∀ d ∈ (observeIdle ctx p e).deliveries, ∀ b p, d.signal ≠ .down b p := by
    unfold observeIdle; split <;> simp [idle]
  have ends (t : State μ lim) : ∀ d ∈ (finish t).deliveries, ∀ b p, d.signal ≠ .down b p := by
    cases t <;> simp [finish,idle]
  have pick (c : Prop) [Decidable c] {t : Option Token} {a b : Batch μ lim t}
      (x : ∀ d ∈ a.deliveries, ∀ b p, d.signal ≠ .down b p) (y : ∀ d ∈ b.deliveries, ∀ b p, d.signal ≠ .down b p) :
      ∀ d ∈ (if c then a else b).deliveries, ∀ b p, d.signal ≠ .down b p := by split <;> assumption
  have one {t : Held μ lim} {sig : Signal} (h : ∀ b p, sig ≠ .down b p) :
      ∀ d ∈ [(⟨t.recipient,sig⟩ : Delivery μ lim)], ∀ b p, d.signal ≠ .down b p := by simpa using h
  intro d mem
  rcases List.mem_append.mp (show d ∈ (repair ctx s).deliveries ++ (route ctx now e (repair ctx s).state).deliveries from mem)
    with mem | mem
  · cases s with
    | none => simp [repair,idle] at mem
    | some h =>
      unfold repair at mem
      dsimp only at mem
      split at mem
      · exact ends _ d mem
      · simp at mem
  · revert d
    suffices ∀ d ∈ (route ctx now e (repair ctx s).state).deliveries, ∀ b p, d.signal ≠ .down b p from fun d _ mem => this d mem
    generalize (repair ctx s).state = t
    unfold route
    refine pick _ (ends t) ?_
    cases t with
    | none =>
      cases kind : e.raw with
      | pointer p =>
        dsimp only
        cases act : p.action with
        | down b => exact absurd act (no p b kind)
        | up => exact fun _ no => (nomatch no)
        | _ => exact idles _ _
      | scroll p => exact idles _ _
      | _ => exact fun _ no => (nomatch no)
    | some h =>
      have held (p : PointerEvent) (y : Bool) : ∀ d ∈ (heldPointer ctx h now p y).deliveries, ∀ b p, d.signal ≠ .down b p := by
        unfold heldPointer
        extract_lets
        cases p.action with
        | up => exact pick _ (one (by simp)) (pick _ (ends _) (one (by simp)))
        | _ => exact one (by simp)
      cases e.raw with
      | pointer p => exact held _ _
      | scroll p => exact one (by simp)
      | _ => exact fun _ no => (nomatch no)

theorem repair_tells {R : HitTarget μ lim → Prop} (ctx : Context μ lim)
    (tree : ∀ t ∈ HitTarget.frontToBack ctx.root, R t) {s : State μ lim} (held : Holds R s) :
    (repair ctx s).Tells R := by
  cases s with
  | none => exact ⟨held,by simp [repair,idle]⟩
  | some h =>
    simp only [repair]
    split
    · exact finish_tells held
    · rename_i q found
      refine ⟨fun x eq => ?_,by simp⟩
      cases eq
      exact ⟨tree _ (refresh_live _ _ _ found).1,by rw [refresh_press _ _ _ found]; exact (held h rfl).2⟩

/-- The view under the pointer is one of the tree. -/
theorem pick_from {R : HitTarget μ lim → Prop} (ctx : Context μ lim)
    (tree : ∀ t ∈ HitTarget.frontToBack ctx.root, R t) {p : Point} {r : Recipient μ lim}
    (h : pick ctx p = some r) : R r.target := tree _ (pick_mem ctx p r h)

/-- It has not been pressed yet. -/
theorem pick_press (ctx : Context μ lim) (p : Point) (r : Recipient μ lim) (h : pick ctx p = some r) : r.press = none := by
  simp only [pick,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,eq⟩ := h
  cases eq; rfl

theorem step_tells {R : HitTarget μ lim → Prop} (ctx : Context μ lim)
    (tree : ∀ t ∈ HitTarget.frontToBack ctx.root, R t) {s : State μ lim} (held : Holds R s) (now : Nat)
    (e : Event) : (step ctx s now e).Tells R := by
  have nobody : Holds R (none : State μ lim) := fun _ no => nomatch no
  have still (p : Point) (e : Event) : (observeIdle ctx p e).Tells R := by
    unfold observeIdle
    split
    · exact ⟨nobody,by simp [idle]⟩
    · rename_i found
      have own : Recipient.Has R _ := ⟨pick_from ctx tree found,by simp [pick_press ctx _ _ found]⟩
      exact ⟨nobody,by simpa using own⟩
  have routed {t : State μ lim} (held : Holds R t) : (route ctx now e t).Tells R := by
    have silent : (idle t).Tells R := ⟨held,by simp [idle]⟩
    unfold route
    split
    · exact finish_tells held
    obtain ⟨raw,synthetic⟩ := e
    cases t with
    | some h =>
      have own := held h rfl
      have told (g : Gesture.Press.State) (sig : Signal) (obs : observation sig) : (track h g sig obs).Tells R := by
        refine ⟨fun x eq => ?_,by simpa [track] using own⟩
        cases eq
        exact own
      cases raw with
      | pointer p =>
        dsimp only
        unfold heldPointer
        dsimp only
        repeat' split
        all_goals first
          | exact told ..
          | exact finish_tells held
          | (refine ⟨nobody,?_⟩; simpa using own)
      | scroll p => exact told ..
      | _ => exact silent
    | none =>
      cases raw with
      | pointer p =>
        obtain ⟨action,_,_,_⟩ := p
        cases action with
        | down b =>
          cases synthetic with
          | true => exact silent
          | false =>
            simp only [Bool.false_eq_true,↓reduceIte]
            unfold start
            split
            · exact silent
            · rename_i found
              have own : Recipient.Has R _ := ⟨pick_from ctx tree found,by simp [pick_press ctx _ _ found]⟩
              refine ⟨fun x eq => ?_,by simpa using own⟩
              cases eq
              exact own
        | up b => exact silent
        | _ => exact still ..
      | scroll _ => exact still ..
      | _ => exact silent
  have first := repair_tells ctx tree held
  have second := routed first.1
  refine ⟨second.1,fun d mem => ?_⟩
  exact (List.mem_append.mp mem).elim (first.2 d) (second.2 d)

/-- **Where the holder has its press from.** Either it held the pointer before the event, with what its press kept, and the
event is no press. Or the event is its press, and nothing is kept yet. -/
theorem step_press (ctx : Context μ lim) (s : State μ lim) (now : Nat) (e : Event) (g : Held μ lim)
    (h : (step ctx s now e).state = some g) :
    (∃ k, s = some k ∧ g.recipient.press = k.recipient.press ∧
      ∀ d ∈ (step ctx s now e).deliveries, ∀ b p, d.signal ≠ .down b p) ∨
    g.recipient.press = none ∧ ∃ d ∈ (step ctx s now e).deliveries, ∃ b p, d.signal = .down b p := by
  have first : (∃ k, s = some k ∧ (repair ctx s).deliveries = [] ∧
      ∃ q, (repair ctx s).state = some q ∧ q.recipient.press = k.recipient.press) ∨ (repair ctx s).state = none := by
    cases s with
    | none => exact .inr rfl
    | some k =>
      unfold repair
      dsimp only
      split
      · exact .inr rfl
      · rename_i q found
        exact .inl ⟨k,rfl,rfl,_,rfl,refresh_press _ _ _ found⟩
  have deliveries : (step ctx s now e).deliveries =
      (repair ctx s).deliveries ++ (route ctx now e (repair ctx s).state).deliveries := rfl
  have state : (step ctx s now e).state = (route ctx now e (repair ctx s).state).state := rfl
  have idles (p : Point) : (observeIdle ctx p e).state ≠ some g := by
    unfold observeIdle; split <;> exact nofun
  rw [state] at h
  rcases first with ⟨k,rfl,quiet,q,was,same⟩ | free
  · refine .inl ⟨k,rfl,?_⟩
    rw [deliveries,quiet,List.nil_append]
    rw [was] at h ⊢
    have one (st : Gesture.Press.State) (sig : Signal) (obs : observation sig) (eq : (track q st sig obs).state = some g)
        (no : ∀ b p, sig ≠ .down b p) : g.recipient.press = k.recipient.press ∧
          ∀ d ∈ (track q st sig obs).deliveries, ∀ b p, d.signal ≠ .down b p := by
      cases eq
      exact ⟨same,by simpa [track] using no⟩
    unfold route at h ⊢
    split at h
    · cases h
    rename_i calm
    rw [ite_eq_right calm]
    obtain ⟨raw,synthetic⟩ := e
    cases raw with
    | pointer p =>
      dsimp only at h ⊢
      unfold heldPointer at h ⊢
      dsimp only at h ⊢
      cases act : p.action with
      | up b =>
        simp only [act] at h ⊢
        repeat' split at h
        all_goals first
          | cases h; done
          | skip
        rename_i a
        rw [ite_eq_left a]
        exact one _ _ _ h (by simp)
      | _ => simp only [act] at h ⊢; exact one _ _ _ h (by simp)
    | scroll p => exact one _ _ _ h (by simp)
    | _ => cases h; exact ⟨same,by simp [idle]⟩
  · right
    rw [deliveries]
    rw [free] at h ⊢
    unfold route at h ⊢
    split at h
    · cases h
    rename_i calm
    rw [ite_eq_right calm]
    obtain ⟨raw,synthetic⟩ := e
    cases raw with
    | pointer p =>
      obtain ⟨action,at',mods,stamp⟩ := p
      cases action with
      | down b =>
        dsimp only at h ⊢
        cases synthetic with
        | true => cases h
        | false =>
        simp only [Bool.false_eq_true,↓reduceIte] at h ⊢
        unfold start at h ⊢
        split at h
        · cases h
        · rename_i r found
          cases h
          exact ⟨pick_press _ _ _ found,⟨r,.down b ⟨.down b,at',mods,stamp⟩⟩,List.mem_append_right _ (.head _),b,_,rfl⟩
      | up b => cases h
      | _ => exact absurd h (idles _)
    | scroll p => exact absurd h (idles _)
    | _ => cases h

/-- Route a validated batch in order. A presentation change is repaired even
when the validator suppressed every event in the batch. -/
def run (ctx : Context μ lim) (s : State μ lim) (now : Nat) (es : List Event) :
    Batch μ lim (token s) :=
  let b := repair ctx s
  loop ctx now b.state b.deliveries.reverse (by simpa using b.paired) es

/-- Validate one raw input and dispatch all emitted repairs before the event.
Retain both the stream validator and the grab for the next input. -/
def raw (ctx : Context μ lim) (v : Validator.State) (s : State μ lim) (now : Nat)
    (e : RawEvent) : Validator.State × Batch μ lim (token s) :=
  let b := Validator.step lim v e
  (b.state, run ctx s now b.events)

/-- End a window or input stream after routing its final batch. -/
def Batch.close {initial : Option Token} (b : Batch μ lim initial) : Batch μ lim initial :=
  b.thenDo finish

/-- Shutdown settles all outstanding presses, including a stream ending mid-drag. -/
theorem close_state {initial : Option Token} (b : Batch μ lim initial) :
    b.close.state = none := by
  simp only [Batch.close, Batch.thenDo]
  cases b.state <;> rfl

/-- A stale lifetime is cancelled once, to the last valid route. -/
theorem repair_lost (ctx : Context μ lim) (h : Held μ lim)
    (lost : refresh ctx h.recipient = none) :
    (repair ctx (some h)).state = none ∧
    (repair ctx (some h)).deliveries = [⟨h.recipient,.cancel h.button⟩] := by
  simp only [repair]
  split
  · exact ⟨rfl,rfl⟩
  · grind

/-- A stale birth frame can never transfer a grab to a new owner at the same address. -/
theorem lost_lifetime (ctx : Context μ lim) (r : Recipient μ lim)
    (lost : Lifecycle.owner? ctx.session r.target.id ≠ some r.owner) :
    refresh ctx r = none := by simp [refresh,lost]

/-- No enabled, visible target in this frame means no surviving grab. -/
theorem lost_target (ctx : Context μ lim) (r : Recipient μ lim)
    (lost : ∀ n ∈ HitTarget.frontToBack ctx.root, n.id = r.target.id →
      ¬n.Eligible ctx.accept ⟨n.node.visibleFrame.x0,n.node.visibleFrame.y0⟩) :
    refresh ctx r = none := by
  have hf : (HitTarget.frontToBack ctx.root).find? (live ctx r.target.id) = none := by
    rw [List.find?_eq_none]
    intro n hn h
    simp only [live, Bool.and_eq_true, beq_iff_eq, HitTarget.accepts_iff] at h
    exact lost n hn h.1.1 h.2
  simp [refresh,hf]


/-- The outstanding press ends by a matching release or cancellation. -/
def Terminal (k : Token) (d : Delivery μ lim) : Prop :=
  d.recipient.owner = k.owner ∧
    (d.signal = .cancel k.button ∨ ∃ p tap, d.signal = .up k.button p tap)

/-- In any completed continuation of a press, the first non-observation
settles that exact obligation. The remaining trace starts idle. -/
theorem terminal {k : Token} {ds : List (Delivery μ lim)} (h : Paired (some k) ds none) :
    ∃ before d after, ds = before ++ d :: after ∧
      (∀ m ∈ before, observation m.signal ∧ m.recipient.owner = k.owner) ∧
      Terminal k d ∧ Paired none after none := by
  induction ds with
  | nil => cases h
  | cons d ds ih =>
    cases h with
    | up rest => exact ⟨[],_,_,rfl,by simp,⟨rfl,Or.inr ⟨_,_,rfl⟩⟩,rest⟩
    | cancel rest => exact ⟨[],_,_,rfl,by simp,⟨rfl,Or.inl rfl⟩,rest⟩
    | observe obs same rest =>
      obtain ⟨before,last,after,eq,valid,term,tail⟩ := ih rest
      refine ⟨_ :: before,last,after,by rw [eq]; rfl,?_,term,tail⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨obs,(same k rfl).symm⟩
      · exact valid m hm

/-- Any occurrence of a down in a complete trace splits the trace into a
settled prefix and a continuation obligated to that recipient and button. -/
theorem after_down {initial : Option Token} (pre rest : List (Delivery μ lim))
    (r : Recipient μ lim) (b : UInt8) (p : PointerEvent)
    (h : Paired initial (pre ++ ⟨r,.down b p⟩ :: rest) none) :
    Paired initial pre none ∧ Paired (some ⟨r.owner,b⟩) rest none := by
  induction pre generalizing initial with
  | nil =>
    simp only [List.nil_append] at h
    cases h with
    | down tail => exact ⟨.nil _,tail⟩
    | observe obs _ _ => contradiction
  | cons d pre ih =>
    rw [List.cons_append] at h
    cases h with
    | down t => exact ⟨.down (ih t).1,(ih t).2⟩
    | up t => exact ⟨.up (ih t).1,(ih t).2⟩
    | cancel t => exact ⟨.cancel (ih t).1,(ih t).2⟩
    | observe o eq t => exact ⟨.observe o eq (ih t).1,(ih t).2⟩

/-- Project a completed batch to a trace with no remaining obligations. -/
theorem close_paired {initial : Option Token} (b : Batch μ lim initial) :
    Paired initial b.close.deliveries none := by
  have h := b.close.paired
  rw [close_state] at h
  exact h

/-- A matching synthetic release yields one cancellation and no tap, even if
the original owner has gone away since the preceding sample. -/
theorem synthetic_release (ctx : Context μ lim) (h : Held μ lim) (now : Nat)
    (p : Point) (mods : Modifiers) (stamp : Option UInt32) :
    let b := step ctx (some h) now ⟨.pointer ⟨.up h.button,p,mods,stamp⟩,true⟩
    b.state = none ∧ ∃ r, r.owner = h.recipient.owner ∧
      b.deliveries = [Delivery.mk r (.cancel h.button)] := by
  simp only [step, Batch.thenDo, repair]
  split
  · exact ⟨rfl,h.recipient,rfl,rfl⟩
  · next q eq =>
    refine ⟨?_,q,refresh_owner ctx _ _ eq,?_⟩ <;>
      simp [route, RawEvent.resets, heldPointer, finish]

/-- Reevaluate pointer containment for hover. A grab restricts tracking to
the held owner even if the cursor passes over another control. -/
def hoverAt (ctx : Context μ lim) (s : State μ lim) (p : Point) :
    Option (Recipient μ lim) := do
  let r ← match s with
    | none => pick ctx p
    | some h => refresh ctx h.recipient
  guard (r.target.accepts ctx.accept p)
  return {r with press := none}

/-- Hover state is independent of press ownership. Supply none on leave or
reset. A move within the same owner refreshes its handlers without reentering. -/
def hoverChange (old next : Option (Recipient μ lim)) : List (Delivery μ lim) :=
  if old.map Recipient.owner == next.map Recipient.owner then []
  else (old.toList.map fun r => ⟨r,.hover false⟩) ++
       (next.toList.map fun r => ⟨r,.hover true⟩)

/-- The view that the pointer is over is one of the tree. -/
theorem hoverAt_from {R : HitTarget μ lim → Prop} (ctx : Context μ lim)
    (tree : ∀ t ∈ HitTarget.frontToBack ctx.root, R t) (s : State μ lim) {p : Point} {r : Recipient μ lim}
    (h : hoverAt ctx s p = some r) : R r.target := by
  unfold hoverAt at h
  cases s with
  | none =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨q,found,_,_,eq⟩ := h
    cases eq
    exact (pick_from ctx tree found : R q.target)
  | some old =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨q,found,_,_,eq⟩ := h
    cases eq
    exact tree _ (refresh_live _ _ _ found).1

/-- A genuine down on a live target starts a grab and delivers exactly one down. -/
theorem starts (ctx : Context μ lim) (now : Nat) (b : UInt8) (p : Point)
    (mods : Modifiers) (stamp : Option UInt32) (r : Recipient μ lim) (pickOk : pick ctx p = some r) :
    let out := step ctx none now ⟨.pointer ⟨.down b,p,mods,stamp⟩,false⟩
    token out.state = some ⟨r.owner,b⟩ ∧
    out.deliveries = [⟨r,.down b ⟨.down b,p,mods,stamp⟩⟩] := by
  simp [step, Batch.thenDo, repair, idle, route, RawEvent.resets, start, pickOk, token]

/-- A genuine down without a live target starts none. -/
theorem misses (ctx : Context μ lim) (now : Nat) (b : UInt8) (p : Point)
    (mods : Modifiers) (stamp : Option UInt32) (pickNone : pick ctx p = none) :
    (step ctx none now ⟨.pointer ⟨.down b,p,mods,stamp⟩,false⟩).state = none := by
  simp [step, Batch.thenDo, repair, idle, route, RawEvent.resets, start, pickNone]

/-- Motion goes to the live grab owner, independently of hit testing at this point. -/
theorem motion (ctx : Context μ lim) (h : Held μ lim) (now : Nat) (p : Point)
    (mods : Modifiers) (stamp : Option UInt32) (q : Recipient μ lim)
    (liveRoute : refresh ctx h.recipient = some q) :
    let e := Event.mk (.pointer ⟨.move,p,mods,stamp⟩) false
    let out := step ctx (some h) now e
    token out.state = token (some h) ∧ out.deliveries = [⟨q,.input e⟩] := by
  simp only [step, Batch.thenDo, repair]
  split
  · grind
  · next r eq =>
    have hr := refresh_owner ctx _ _ eq
    have same : r = q := Option.some.inj (eq.symm.trans liveRoute)
    simp [route, RawEvent.resets, heldPointer, track, token, ← same, hr]

/-- A matching genuine release closes a live grab even outside the window. -/
theorem releases (ctx : Context μ lim) (h : Held μ lim) (now : Nat) (p : Point)
    (mods : Modifiers) (stamp : Option UInt32) (q : Recipient μ lim)
    (liveRoute : refresh ctx h.recipient = some q) :
    let sample := PointerEvent.mk (.up h.button) p mods stamp
    let out := step ctx (some h) now ⟨.pointer sample,false⟩
    out.state = none ∧ if q.overheld sample then out.deliveries = [⟨q,.cancel h.button⟩]
      else ∃ tap, out.deliveries = [⟨q,.up h.button sample tap⟩] := by
  simp only [step, Batch.thenDo, repair]
  split
  · grind
  · next r eq =>
    have same : r = q := Option.some.inj (eq.symm.trans liveRoute)
    cases late : q.overheld ⟨.up h.button,p,mods,stamp⟩ <;> simp [route, RawEvent.resets, heldPointer, same, late, finish]

/-- A matching genuine release always ends the grab, also when the owner is gone. Its
deliveries are releases and cancellations only. -/
theorem release_ends (ctx : Context μ lim) (h : Held μ lim) (now : Nat) (p : Point)
    (mods : Modifiers) (stamp : Option UInt32) :
    let out := step ctx (some h) now ⟨.pointer ⟨.up h.button,p,mods,stamp⟩,false⟩
    out.state = none ∧ ∀ d ∈ out.deliveries,
      (∃ b, d.signal = .cancel b) ∨ ∃ b q tap, d.signal = .up b q tap := by
  simp only [step, Batch.thenDo, repair]
  split
  · refine ⟨rfl,?_⟩
    intro d hd
    simp [finish, route, idle, RawEvent.resets] at hd
    exact .inl ⟨_,by rw [hd]⟩
  · simp only [route, RawEvent.resets, heldPointer, Bool.false_eq_true, ↓reduceIte, ne_eq,
      not_true_eq_false, List.nil_append, Bool.false_or]
    split
    · refine ⟨rfl,fun d mem => .inl ⟨h.button,?_⟩⟩
      rw [List.mem_singleton.mp mem]
    · refine ⟨rfl,fun d mem => ?_⟩
      cases List.mem_singleton.mp mem
      exact .inr ⟨_,_,_,rfl⟩

/-- Generated releases and departures cancel or observe. They never press or activate. -/
theorem repair_deliveries (ctx : Context μ lim) (s : State μ lim) (now : Nat) (q : PointerEvent)
    (kind : (∃ b, q.action = .up b) ∨ q.action = .leave) :
    ∀ d ∈ (step ctx s now ⟨.pointer q,true⟩).deliveries,
      (∃ b, d.signal = .cancel b) ∨ (∃ p, d.signal = .chord p) ∨
        ∃ p : PointerEvent, d.signal = .input ⟨.pointer p,true⟩ := by
  have routed (t : State μ lim) : ∀ d ∈ (route ctx now ⟨.pointer q,true⟩ t).deliveries,
      (∃ b, d.signal = .cancel b) ∨ (∃ p, d.signal = .chord p) ∨
        ∃ p : PointerEvent, d.signal = .input ⟨.pointer p,true⟩ := by
    intro d
    rcases kind with ⟨b,up⟩ | up <;> cases t <;>
      simp only [route,RawEvent.resets,Bool.false_eq_true,↓reduceIte,up,heldPointer,observeIdle,Bool.true_or]
    all_goals
      repeat' split
      all_goals
        simp only [idle,finish,track,List.not_mem_nil,List.mem_singleton,false_implies]
        try (rintro rfl; simp)
  intro d hd
  simp only [step,Batch.thenDo,List.mem_append] at hd
  rcases hd with hd | hd
  · cases s with
    | none => simp [repair,idle] at hd
    | some h =>
      simp only [repair] at hd
      split at hd
      · simp only [finish,List.mem_singleton] at hd
        exact .inl ⟨_,by rw [hd]⟩
      · simp at hd
  · exact routed _ d hd

/-- A grab that survives a generated release is an earlier one, held by another button. -/
theorem repair_up (ctx : Context μ lim) (s : State μ lim) (now : Nat) (last : Point) (b : UInt8)
    (lim' : Limits) (x : Held μ lim)
    (kept : (step ctx s now (Validator.repair lim' last (.up b))).state = some x) :
    ∃ y, s = some y ∧ y.button = x.button ∧ x.button ≠ b := by
  cases s with
  | none => simp [step,Batch.thenDo,repair,idle,route,Validator.repair,RawEvent.clamp,
      RawEvent.resets] at kept
  | some h =>
    refine ⟨h,rfl,?_⟩
    simp only [step,Batch.thenDo,repair] at kept
    split at kept
    · simp [finish,idle,route,Validator.repair,RawEvent.clamp,RawEvent.resets] at kept
    · simp only [route,Validator.repair,RawEvent.clamp,RawEvent.resets,Bool.false_eq_true,
        ↓reduceIte,heldPointer] at kept
      split at kept
      · rename_i other
        cases kept
        exact ⟨rfl,other⟩
      · simp [finish] at kept

/-- A generated departure starts nothing. -/
theorem repair_leave (ctx : Context μ lim) (now : Nat) (last : Point) (lim' : Limits) :
    (step ctx none now (Validator.repair lim' last .leave)).state = none := by
  simp only [step,Batch.thenDo,repair,idle,route,Validator.repair,RawEvent.clamp,RawEvent.resets,
    Bool.false_eq_true,↓reduceIte,observeIdle]
  split <;> rfl

/-- A release of the primary button is a tap on a control exactly if it is over the owner of the press,
unless the stamps say that a protected owner was held too long.
Neither the time nor the way of the pointer matters. -/
theorem control_tap (ctx : Context μ lim) (h : Held μ lim) (now : Nat)
    (p : Point) (mods : Modifiers) (stamp : Option UInt32) (q : Recipient μ lim)
    (liveRoute : refresh ctx h.recipient = some q) (isControl : control q.target = true)
    (primary : h.button = ctx.primary) (soon : q.overheld ⟨.up h.button,p,mods,stamp⟩ = false) :
    let sample := PointerEvent.mk (.up h.button) p mods stamp
    (step ctx (some h) now ⟨.pointer sample,false⟩).deliveries =
      [⟨q,.up h.button sample ((pick ctx p).map Recipient.owner == some q.owner)⟩] := by
  simp only [step, Batch.thenDo, repair]
  split
  · grind
  · next r eq =>
    have same : r = q := Option.some.inj (eq.symm.trans liveRoute)
    rw [primary] at soon
    simp [route, RawEvent.resets, heldPointer, same, isControl, primary, soon]

/-- Every tap is a release of the primary button over the owner of the press. On a view that is no
control it also bounds the whole recorded excursion and the release
position. Two device readings also bound the wrapping elapsed milliseconds
by the original nanosecond limit. Missing readings use host time. -/
theorem tap_bounds (ctx : Context μ lim) (h : Held μ lim) (now : Nat)
    (p : Point) (mods : Modifiers) (stamp : Option UInt32) (q : Recipient μ lim) :
    let sample := PointerEvent.mk (.up h.button) p mods stamp
    (step ctx (some h) now ⟨.pointer sample,false⟩).deliveries =
      [⟨q,.up h.button sample true⟩] →
    h.button = ctx.primary ∧ (pick ctx p).map Recipient.owner = some h.recipient.owner ∧
    (control q.target = false → ∃ stroke first, h.gesture = .held stroke first ∧
      stroke.peak ≤ ctx.slop ^ 2 ∧ Gesture.Press.distSq stroke.start.pos p ≤ ctx.slop ^ 2 ∧
      match h.downTimeMs, stamp with
      | some start, some stop => (stop - start).toNat * 1000000 ≤ ctx.tapLimit
      | _, _ => now ≤ stroke.start.time + ctx.tapLimit) := by
  intro sample ok
  simp only [sample,step,Batch.thenDo,repair] at ok
  split at ok
  · simp [finish] at ok
  next r found =>
    simp only [route,RawEvent.resets,Bool.false_eq_true,↓reduceIte,heldPointer,ne_eq,not_true_eq_false,Bool.false_or] at ok
    split at ok
    · simp [finish] at ok
    rename_i early
    simp at ok
    obtain ⟨rfl,⟨primary,front,picked,over⟩,counts⟩ := ok
    refine ⟨primary,by simp [picked,over,refresh_owner ctx _ _ found],fun view => ?_⟩
    simp only [view,Bool.false_eq_true,false_or] at counts
    obtain ⟨result,hit⟩ := Option.isSome_iff_exists.mp counts
    have valid := (Gesture.Press.sound _ _ _ _ hit).1
    cases result with
    | longPress | doubleTap => simp [Gesture.Press.Valid,config] at valid
    | tap s =>
      obtain ⟨t,f,a,held,up,rfl⟩ := Gesture.Press.tap_release _ _ _ _ hit
      simp [Gesture.Press.observe,config,RawEvent.resets,primary] at up
      subst a
      have bound := valid.2.2.1
      have peak := valid.2.2.2.1
      simp only [Gesture.Press.record,config,Nat.max_le] at peak bound
      refine ⟨t,f,held,peak.1,peak.2,?_⟩
      cases dev : h.downTimeMs <;> cases stamp <;>
        simp [tapTime,counterPeriodNs,held,dev] at bound ⊢ <;> try exact bound
      rename_i start stop
      have maxDelta := UInt32.toNat_lt (stop - start)
      split at bound <;> omega

/-- The end of an input stream tells the holder once, and nobody if nothing is held. -/
theorem finish_deliveries (s : State μ lim) :
    (finish s).deliveries = s.toList.map fun h => ⟨h.recipient,.cancel h.button⟩ := by
  cases s <;> rfl

/-! ## What one step does to a grab (Plan.md §4.6 H-4) -/

/-- A grab whose owner is still there survives a presentation with the current route, and nobody hears
of it. -/
theorem repair_kept (ctx : Context μ lim) (h : Held μ lim) (q : Recipient μ lim)
    (live : refresh ctx h.recipient = some q) :
    (repair ctx (some h)).state = some {h with recipient := q} ∧
      (repair ctx (some h)).deliveries = [] := by
  simp only [repair]
  split
  · grind
  · rename_i r eq
    cases Option.some.inj (eq.symm.trans live)
    exact ⟨rfl,rfl⟩

/-- A live owner gets the event, wherever the pointer is and whatever lies under it. The release of the
button of the press ends the grab. A generated one cancels it, and so does one that is too late by its stamp on a protected
owner. Everything else is an observation
that keeps it. Nobody else is in the trace. A release is a tap only if the front target at its place is
the owner. -/
theorem held_step (ctx : Context μ lim) (h : Held μ lim) (now : Nat) (e : Event)
    (q : Recipient μ lim) (live : refresh ctx h.recipient = some q) (calm : e.raw.resets = false) :
    let out := step ctx (some h) now e
    match e.raw with
    | .pointer p =>
      if p.action = .up h.button then
        out.state = none ∧
          if e.synthetic || q.overheld p then out.deliveries = [⟨q,.cancel h.button⟩]
          else ∃ tap, out.deliveries = [⟨q,.up h.button p tap⟩] ∧
            (tap = true → (pick ctx p.position).map Recipient.owner = some h.recipient.owner)
      else token out.state = token (some h) ∧
        (out.deliveries = [⟨q,.input e⟩] ∨ out.deliveries = [⟨q,.chord p⟩])
    | .scroll _ => token out.state = token (some h) ∧ out.deliveries = [⟨q,.input e⟩]
    | _ => token out.state = token (some h) ∧ out.deliveries = [] := by
  have owner := refresh_owner ctx _ _ live
  obtain ⟨a,b⟩ := repair_kept ctx h q live
  obtain ⟨raw,synthetic⟩ := e
  dsimp only at calm ⊢
  simp only [step,Batch.thenDo,b,List.nil_append]
  generalize repair ctx (some h) = c at a
  obtain ⟨s,ds,paired⟩ := c
  cases a
  cases raw with
  | pointer p =>
    dsimp only
    split
    · rename_i up
      cases synthetic with
      | true => simp [route,calm,heldPointer,up,finish]
      | false =>
        simp only [route,calm,heldPointer,up,Bool.false_eq_true,↓reduceIte,ne_eq,not_true_eq_false,Bool.false_or]
        split
        · exact ⟨rfl,rfl⟩
        refine ⟨rfl,?_⟩
        refine ⟨_,rfl,fun tap => ?_⟩
        simp only [Bool.and_eq_true,beq_iff_eq] at tap
        exact tap.1.2.trans (congrArg some owner)
    · rename_i other
      simp only [route,calm,heldPointer,Bool.false_eq_true,↓reduceIte]
      split
      · rename_i b up
        have ne : h.button ≠ b := fun eq => other (by rw [up,eq])
        simp [ne,track,token,owner]
      · simp [track,token,owner]
      · simp [track,token,owner]
  | scroll p => simp [route,calm,track,token,owner]
  | _ => simp_all [route,idle,token]

/-- An owner that is no longer in the tree gets one cancellation on its old route, before anything else.
What comes after it is what the same event does while nothing is held. -/
theorem lost_step (ctx : Context μ lim) (h : Held μ lim) (now : Nat) (e : Event)
    (lost : refresh ctx h.recipient = none) :
    (step ctx (some h) now e).state = (step ctx none now e).state ∧
      (step ctx (some h) now e).deliveries =
        ⟨h.recipient,.cancel h.button⟩ :: (step ctx none now e).deliveries := by
  obtain ⟨a,b⟩ := repair_lost ctx h lost
  simp only [step,Batch.thenDo,b]
  generalize repair ctx (some h) = c at a
  obtain ⟨s,ds,paired⟩ := c
  cases a
  exact ⟨rfl,rfl⟩

/-- While nothing is held, an event is one press of the front target at its place, or at most one
observation. A press on nothing is neither. This is the converse of `starts`. -/
theorem idle_step (ctx : Context μ lim) (now : Nat) (e : Event) :
    let out := step ctx none now e
    (∃ r b p, e = ⟨.pointer p,false⟩ ∧ p.action = .down b ∧ pick ctx p.position = some r ∧
      token out.state = some ⟨r.owner,b⟩ ∧ out.deliveries = [⟨r,.down b p⟩]) ∨
    (out.state = none ∧ ∀ d ∈ out.deliveries, d.signal = .input e) := by
  have still (p : Point) (e : Event) : (observeIdle ctx p e).state = none ∧
      ∀ d ∈ (observeIdle ctx p e).deliveries, d.signal = .input e := by
    unfold observeIdle
    split <;> simp [idle]
  obtain ⟨raw,synthetic⟩ := e
  simp only [step,Batch.thenDo,repair,idle,List.nil_append,route]
  split
  · exact .inr (by simp [finish,idle])
  cases raw with
  | pointer p =>
    obtain ⟨action,at',mods,stamp⟩ := p
    cases action with
    | down b =>
      cases synthetic with
      | true => exact .inr (by simp)
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte,start]
        split
        · exact .inr (by simp [idle])
        · rename_i r hit
          exact .inl ⟨r,b,_,rfl,rfl,hit,rfl,rfl⟩
    | up _ => exact .inr (by simp)
    | _ => exact .inr (still ..)
  | scroll p => exact .inr (still ..)
  | _ => exact .inr (by simp)

/-- A route that was refreshed once is still the same in the same tree. So input alone never ends a grab
that a presentation has kept. -/
theorem refresh_again (ctx : Context μ lim) (r q : Recipient μ lim) (h : refresh ctx r = some q) :
    refresh ctx q = some q := by
  have owner := refresh_owner ctx r q h
  have id : q.target.id = r.target.id := congrArg Lifecycle.Owner.id owner
  have birth : q.birth = r.birth := congrArg Lifecycle.Owner.birth owner
  have press := refresh_press ctx r q h
  have spent := refresh_spent ctx r q h
  unfold refresh at h ⊢
  rw [id,owner]
  split at h
  · rename_i here
    rw [ite_eq_left here]
    have same : (fun t => {q with target := t} : HitTarget μ lim → Recipient μ lim) = fun t => {r with target := t} := by
      funext t; simp only [birth,press,spent]
    rw [same]
    exact h
  · contradiction

/-- A press that is still open, with the rest of its trace: only observations of its owner so far. -/
theorem pending {k t : Token} {ds : List (Delivery μ lim)} (h : Paired (some k) ds (some t)) :
    (t = k ∧ ∀ m ∈ ds, observation m.signal ∧ m.recipient.owner = k.owner) ∨
    ∃ before d after, ds = before ++ d :: after ∧
      (∀ m ∈ before, observation m.signal ∧ m.recipient.owner = k.owner) ∧
      Terminal k d ∧ Paired none after (some t) := by
  induction ds with
  | nil => cases h; exact .inl ⟨rfl,by simp⟩
  | cons d ds ih =>
    cases h with
    | up rest => exact .inr ⟨[],_,_,rfl,by simp,⟨rfl,.inr ⟨_,_,rfl⟩⟩,rest⟩
    | cancel rest => exact .inr ⟨[],_,_,rfl,by simp,⟨rfl,.inl rfl⟩,rest⟩
    | observe obs same rest =>
      have own := (same k rfl).symm
      rcases ih rest with ⟨eq,all⟩ | ⟨before,last,after,eq,valid,term,tail⟩
      · exact .inl ⟨eq,by simpa using ⟨⟨obs,own⟩,all⟩⟩
      · exact .inr ⟨_ :: before,last,after,by rw [eq]; rfl,by simpa using ⟨⟨obs,own⟩,valid⟩,term,tail⟩

/-- A trace can be cut anywhere. -/
theorem Paired.split {a c : Option Token} (xs ys : List (Delivery μ lim)) (h : Paired a (xs ++ ys) c) :
    ∃ b, Paired a xs b ∧ Paired b ys c := by
  induction xs generalizing a with
  | nil => exact ⟨a,.nil _,h⟩
  | cons x xs ih =>
    rw [List.cons_append] at h
    cases h with
    | down t => obtain ⟨b,l,r⟩ := ih t; exact ⟨b,.down l,r⟩
    | up t => obtain ⟨b,l,r⟩ := ih t; exact ⟨b,.up l,r⟩
    | cancel t => obtain ⟨b,l,r⟩ := ih t; exact ⟨b,.cancel l,r⟩
    | observe o eq t => obtain ⟨b,l,r⟩ := ih t; exact ⟨b,.observe o eq l,r⟩

/-- An open press is the last press of its trace, and everything after it went to its owner. The other
case is a trace that began with this press already open. -/
theorem Paired.opened {k : Token} {a : Option Token} {ds : List (Delivery μ lim)}
    (h : Paired a ds (some k)) :
    (a = some k ∧ ∀ m ∈ ds, observation m.signal ∧ m.recipient.owner = k.owner) ∨
    ∃ pre r p mid, ds = pre ++ ⟨r,.down k.button p⟩ :: mid ∧ r.owner = k.owner ∧
      Paired a pre none ∧ ∀ m ∈ mid, observation m.signal ∧ m.recipient.owner = k.owner := by
  induction ds generalizing a with
  | nil => cases h; exact .inl ⟨rfl,by simp⟩
  | cons d ds ih =>
    cases h with
    | down rest =>
      rcases ih rest with ⟨eq,all⟩ | ⟨pre,r,p,mid,rfl,own,left,all⟩
      · cases eq
        exact .inr ⟨[],_,_,ds,rfl,rfl,.nil _,all⟩
      · exact .inr ⟨_ :: pre,r,p,mid,rfl,own,.down left,all⟩
    | up rest =>
      rcases ih rest with ⟨eq,_⟩ | ⟨pre,r,p,mid,rfl,own,left,all⟩
      · cases eq
      · exact .inr ⟨_ :: pre,r,p,mid,rfl,own,.up left,all⟩
    | cancel rest =>
      rcases ih rest with ⟨eq,_⟩ | ⟨pre,r,p,mid,rfl,own,left,all⟩
      · cases eq
      · exact .inr ⟨_ :: pre,r,p,mid,rfl,own,.cancel left,all⟩
    | observe obs same rest =>
      rcases ih rest with ⟨eq,all⟩ | ⟨pre,r,p,mid,rfl,own,left,all⟩
      · refine .inl ⟨eq,fun m mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨obs,(same k eq).symm⟩
        · exact all m mem
      · exact .inr ⟨_ :: pre,r,p,mid,rfl,own,.observe obs same left,all⟩

/-- A release or a cancellation in a trace that began with nothing held ends a press of the same trace,
by the same button and for the same owner. Between the two only this owner heard anything. -/
theorem Paired.pressed {c : Option Token} {pre rest : List (Delivery μ lim)} {d : Delivery μ lim}
    {b : UInt8} (h : Paired none (pre ++ d :: rest) c)
    (last : d.signal = .cancel b ∨ ∃ p tap, d.signal = .up b p tap) :
    ∃ before r p mid, pre = before ++ ⟨r,.down b p⟩ :: mid ∧ r.owner = d.recipient.owner ∧
      Paired none before none ∧
      ∀ m ∈ mid, observation m.signal ∧ m.recipient.owner = d.recipient.owner := by
  obtain ⟨x,left,right⟩ := Paired.split _ _ h
  have open' : x = some ⟨d.recipient.owner,b⟩ := by
    cases right with
    | down _ => simp at last
    | up _ | cancel _ => simp at last; rw [last]
    | observe obs _ _ => rcases last with eq | ⟨_,_,eq⟩ <;> simp only at eq <;> rw [eq] at obs <;> contradiction
  subst open'
  rcases Paired.opened left with ⟨eq,_⟩ | found
  · cases eq
  · exact found

/-- The press of a step is its last delivery, of a genuine press event, for the front target at its
place. What was held before it had lost its owner. -/
theorem step_shape (ctx : Context μ lim) (s : State μ lim) (now : Nat) (e : Event)
    (calm : e.raw.resets = false) :
    (∀ d ∈ (step ctx s now e).deliveries, ∀ b p, d.signal ≠ .down b p) ∨
    ∃ pre r b p, (step ctx s now e).deliveries = pre ++ [⟨r,.down b p⟩] ∧
      (∀ d ∈ pre, ∀ b p, d.signal ≠ .down b p) ∧ e = ⟨.pointer p,false⟩ ∧ p.action = .down b ∧
      pick ctx p.position = some r ∧
      (s = none ∨ ∃ h, s = some h ∧ refresh ctx h.recipient = none) := by
  have idle : (∀ d ∈ (step ctx none now e).deliveries, ∀ b p, d.signal ≠ .down b p) ∨
      ∃ r b p, (step ctx none now e).deliveries = [⟨r,.down b p⟩] ∧ e = ⟨.pointer p,false⟩ ∧
        p.action = .down b ∧ pick ctx p.position = some r := by
    rcases idle_step ctx now e with ⟨r,b,p,eq,down,hit,_,ds⟩ | ⟨_,all⟩
    · exact .inr ⟨r,b,p,ds,eq,down,hit⟩
    · exact .inl fun d mem b p eq => by rw [all d mem] at eq; cases eq
  cases s with
  | none =>
    exact idle.imp id fun ⟨r,b,p,ds,eq,down,hit⟩ => ⟨[],r,b,p,ds,by simp,eq,down,hit,.inl rfl⟩
  | some h =>
    cases live : refresh ctx h.recipient with
    | none =>
      rw [(lost_step ctx h now e live).2]
      rcases idle with all | ⟨r,b,p,ds,eq,down,hit⟩
      · left
        intro d mem b p
        rcases List.mem_cons.mp mem with rfl | mem
        · exact nofun
        · exact all d mem b p
      · exact .inr ⟨[⟨h.recipient,.cancel h.button⟩],r,b,p,by rw [ds]; rfl,by simp,eq,down,hit,
          .inr ⟨h,rfl,live⟩⟩
    | some q =>
      left
      have := held_step ctx h now e q live calm
      dsimp only at this
      intro d mem b p eq
      split at this
      · split at this
        · obtain ⟨_,this⟩ := this
          split at this
          · rw [this] at mem; simp at mem; rw [mem] at eq; cases eq
          · obtain ⟨tap,this,_⟩ := this
            rw [this] at mem; simp at mem; rw [mem] at eq; cases eq
        · rcases this.2 with this | this <;>
            (rw [this] at mem; simp at mem; rw [mem] at eq; cases eq)
      · rw [this.2] at mem; simp at mem; rw [mem] at eq; cases eq
      · rw [this.2] at mem; simp at mem

/-- A press and a release of the primary button on the same view are a tap, if the release comes in time
and near the press. The display gave both the same time stamp, or none. `live` says that the view is
eligible at the corner of its own visible frame, which is how a grab is followed. What the press kept (`press`) goes to the
release and changes nothing else. -/
theorem click (ctx : Context μ lim) (r : Recipient μ lim) (press : Option (Press μ)) (now later : Nat) (p q : Point)
    (mods mods' : Modifiers) (stamp : Option UInt32) (hit : pick ctx p = some r)
    (back : pick ctx q = some r) (live : refresh ctx r = some r) (after : now ≤ later)
    (soon : later ≤ now + ctx.tapLimit) (near : Gesture.Press.distSq p q ≤ ctx.slop ^ 2)
    (short : ({r with press} : Recipient μ lim).overheld ⟨.up ctx.primary,q,mods',stamp⟩ = false) :
    let held := (step ctx none now ⟨.pointer ⟨.down ctx.primary,p,mods,stamp⟩,false⟩).state.map fun h =>
      {h with recipient := {h.recipient with press}}
    (step ctx held later ⟨.pointer ⟨.up ctx.primary,q,mods',stamp⟩,false⟩).deliveries =
      [⟨{r with press},.up ctx.primary ⟨.up ctx.primary,q,mods',stamp⟩ true⟩] := by
  intro held
  have live : refresh ctx {r with press} = some {r with press} := by rw [refresh_with,live]; rfl
  have tap (t : Nat) (lower : now ≤ t) (upper : t ≤ now + ctx.tapLimit) :=
    Gesture.Press.tap_click (config ctx) rfl now t ⟨.down ctx.primary,p,mods,stamp⟩
      ⟨.up ctx.primary,q,mods',stamp⟩ rfl rfl lower upper near
  obtain ⟨g,eq,pressed⟩ : ∃ g, held = some ⟨{r with press},ctx.primary,g,stamp⟩ ∧
      g = .held ⟨⟨now,p⟩,⟨now,p⟩,0⟩ none := by
    refine ⟨_,?_,(tap later after soon).1⟩
    simp [held,step,Batch.thenDo,repair,idle,route,RawEvent.resets,start,hit]
  subst pressed
  rw [eq]
  obtain ⟨a,b⟩ := repair_kept ctx ⟨{r with press},ctx.primary,.held ⟨⟨now,p⟩,⟨now,p⟩,0⟩ none,stamp⟩ _ live
  simp only [step,Batch.thenDo,b,List.nil_append]
  generalize repair ctx (some _) = c at a
  obtain ⟨s,ds,paired⟩ := c
  cases a
  have time : ∃ t, tapTime (μ := μ) (lim := lim)
      ⟨{r with press},ctx.primary,.held ⟨⟨now,p⟩,⟨now,p⟩,0⟩ none,stamp⟩ later stamp = t ∧ now ≤ t ∧
        t ≤ now + ctx.tapLimit := by
    refine ⟨_,rfl,?_⟩
    cases stamp with
    | none => exact ⟨after,soon⟩
    | some x =>
      simp only [tapTime]
      split
      · exact ⟨after,soon⟩
      · simp
  obtain ⟨t,time,lower,upper⟩ := time
  simp only [route,RawEvent.resets,Bool.false_eq_true,↓reduceIte,heldPointer,time,ne_eq,short,Bool.or_false,
    not_true_eq_false,back,Option.map_some,show r.owner = ({r with press} : Recipient μ lim).owner from rfl,BEq.rfl,
    Bool.true_and]
  have ok := (tap t lower upper).2
  simp only [Gesture.Press.beginStroke] at ok
  rw [ok,Bool.or_true]

/-- Exactly when a held view is lost: its lifetime is over, or no view of the tree with its identity and a
sound path is eligible at the corner of its own visible frame. That another view lies over it is not
asked. -/
theorem refresh_none (ctx : Context μ lim) (r : Recipient μ lim) : refresh ctx r = none ↔
    Lifecycle.owner? ctx.session r.target.id ≠ some r.owner ∨
      ∀ n ∈ HitTarget.frontToBack ctx.root, n.id = r.target.id → soundPath n = true →
        ¬n.Eligible ctx.accept ⟨n.node.visibleFrame.x0,n.node.visibleFrame.y0⟩ := by
  unfold refresh
  split
  · rename_i here
    simp only [Option.map_eq_none_iff,List.find?_eq_none,here,ne_eq,not_true_eq_false,false_or]
    refine forall_congr' fun n => forall_congr' fun _ => ?_
    simp only [live,Bool.and_eq_true,beq_iff_eq,HitTarget.accepts_iff,not_and]
    exact ⟨fun h a b => h ⟨a,b⟩,fun h a => h a.1 a.2⟩
  · rename_i gone
    exact ⟨fun _ => .inl gone,fun _ => rfl⟩

/-! ## No private text decides who gets the pointer (review/PLAN.md §4b) -/

private theorem words_eq (t : LaidOut μ lim) : t.words =
    if t.style.hidden || t.source.props.hidden || t.source.props.opacity == 0 then [] else
      t.source.props.text :: t.source.props.label :: (t.source.props.accessibilityLabel.toList ++
        t.source.props.accessibilityValue.toList ++ t.children.toList.flatMap LaidOut.words) := by
  rw [LaidOut.words]
  simp

/-- A cover changes no text that a view shows. -/
theorem _root_.LeanGtk.LaidOut.words_cover (g : String → String) (t : LaidOut μ lim) : (t.cover g).words = t.words := by
  rw [words_eq,words_eq t]
  simp only [LaidOut.cover_source,Retained.cover_props,LaidOut.cover_style,LaidOut.cover_children,Array.toList_map,
    List.flatMap_map]
  have same : t.children.toList.flatMap (fun c => (c.cover g).words) = t.children.toList.flatMap LaidOut.words := by
    simp only [List.flatMap_def]
    congr 1
    exact List.map_congr_left fun c mem => LaidOut.words_cover g c
  rw [same]
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp mem)
  cases t
  simp at h ⊢
  omega

/-- A press on a covered view keeps the same. -/
theorem Press.of_cover (g : String → String) (t : HitTarget μ lim) (stamp : Option UInt32) :
    Press.of (t.cover g) stamp = Press.of t stamp := by
  have tap : tapOf (t.cover g) = tapOf t := by
    unfold tapOf HitTarget.cover
    rw [← List.map_cons (f := LaidOut.cover g),List.findSome?_map]
    congr 1
    funext n
    simp only [Function.comp,LaidOut.cover_source,Retained.cover_handlers,Handlers.cover_onTap,Retained.cover_props]
  simp only [Press.of,tap,show (t.cover g).node = t.node.cover g from rfl,LaidOut.words_cover]

/-- It chooses the same command. -/
theorem commandOf_cover (g : String → String) (t : HitTarget μ lim) : commandOf (t.cover g) = commandOf t := by
  unfold commandOf HitTarget.cover
  rw [← List.map_cons (f := LaidOut.cover g),List.find?_map]
  have same : (fun n : LaidOut μ lim => n.source.handlers.onTap.isSome) ∘ LaidOut.cover g = (·.source.handlers.onTap.isSome) := by
    funext n
    simp only [Function.comp,LaidOut.cover_source,Retained.cover_handlers,Handlers.cover_onTap]
  rw [same]
  cases List.find? _ (t.node :: t.ancestors) with
  | none => rfl
  | some n => simp only [Option.map_some,Option.bind_some,LaidOut.cover_source,Retained.cover_props]

/-- Another private text in a view that gets events. -/
def Recipient.cover (g : String → String) (r : Recipient μ lim) : Recipient μ lim := {r with target := r.target.cover g}

/-- The same in a press. -/
def Held.cover (g : String → String) (h : Held μ lim) : Held μ lim := {h with recipient := h.recipient.cover g}

/-- The same in a delivery. -/
def Delivery.cover (g : String → String) (d : Delivery μ lim) : Delivery μ lim := {d with recipient := d.recipient.cover g}

/-- Two contexts that differ in private texts alone, and in nothing that decides about a press. -/
structure Context.Same (g : String → String) (a b : Context μ lim) : Prop where
  root : a.root.cover g = b.root.cover g
  session : a.session.Same b.session
  accept : a.accept = b.accept
  blind : ∀ r, b.accept (r.cover g) = b.accept r
  primary : a.primary = b.primary
  slop : a.slop = b.slop
  tapLimit : a.tapLimit = b.tapLimit

/-- Two results that differ in private texts alone. -/
structure Batch.Same (g : String → String) {i j : Option Token} (a : Batch μ lim i) (b : Batch μ lim j) : Prop where
  state : a.state.map (Held.cover g) = b.state.map (Held.cover g)
  deliveries : a.deliveries.map (Delivery.cover g) = b.deliveries.map (Delivery.cover g)

section
variable {g : String → String} {a b : Context μ lim}

private theorem owner_same {r q : Recipient μ lim} (same : r.cover g = q.cover g) : r.owner = q.owner := by
  have name (r : Recipient μ lim) : (r.cover g).owner = r.owner :=
    congrArg (Lifecycle.Owner.mk · r.birth) (LaidOut.cover_id ..)
  rw [← name r,same,name]

/-- The front view for a press. -/
theorem pick_same (same : a.Same g b) (p : Point) : (pick a p).map (Recipient.cover g) = (pick b p).map (Recipient.cover g) := by
  have one (c : Context μ lim) (left : c.accept = b.accept) : (pick c p).map (Recipient.cover g) =
      (hitTest (c.root.cover g) p b.accept).bind fun t =>
        if soundPath t then (Lifecycle.owner? c.session t.id).map fun o => {target := t,birth := o.birth} else none := by
    rw [hitTest_cover g _ _ _ same.blind]
    unfold pick
    rw [left]
    cases hitTest c.root p b.accept with
    | none => rfl
    | some t =>
      simp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,EventDispatch.soundPath_cover,
        show (t.cover g).id = t.id from LaidOut.cover_id ..]
      cases soundPath t <;> cases Lifecycle.owner? c.session t.id <;> rfl
  rw [one a same.accept,one b rfl,same.root]
  simp only [same.session.owner]

private theorem idle_same {s t : State μ lim} (same : s.map (Held.cover g) = t.map (Held.cover g)) :
    (idle s).Same g (idle t) := ⟨same,rfl⟩

theorem finish_same {s t : State μ lim} (same : s.map (Held.cover g) = t.map (Held.cover g)) :
    (finish s).Same g (finish t) := by
  cases s <;> cases t <;> simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at same
  · exact ⟨rfl,rfl⟩
  · have views : _ = _ := congrArg (·.recipient) same
    have button : _ = _ := congrArg (·.button) same
    dsimp only [Held.cover] at views button
    exact ⟨rfl,by simp only [finish,List.map_cons,List.map_nil,Delivery.cover,views,button]⟩

theorem repair_same (same : a.Same g b) {s t : State μ lim} (held : s.map (Held.cover g) = t.map (Held.cover g)) :
    (repair a s).Same g (repair b t) := by
  cases s <;> cases t <;> simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at held
  · exact ⟨rfl,rfl⟩
  rename_i h k
  have views : h.recipient.cover g = k.recipient.cover g := congrArg (·.recipient) held
  have found : (refresh a h.recipient).map (Recipient.cover g) = (refresh b k.recipient).map (Recipient.cover g) :=
    refresh_same same.root same.session same.accept same.blind (congrArg (·.target) views) (congrArg (·.birth) views)
      (congrArg (·.press) views) (congrArg (·.spent) views)
  have one (c : Context μ lim) (h : Held μ lim) (o) (is : refresh c h.recipient = o) :
      (repair c (some h)).state = o.map (fun r => {h with recipient := r}) ∧
        (repair c (some h)).deliveries = match o with | some _ => [] | none => [⟨h.recipient,.cancel h.button⟩] := by
    unfold repair
    dsimp only
    split <;> rename_i found <;> cases found.symm.trans is <;> exact ⟨rfl,rfl⟩
  cases x : refresh a h.recipient <;> cases y : refresh b k.recipient <;> rw [x,y] at found <;>
    simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at found
  · have ended := finish_same (g := g) (s := some h) (t := some k) (congrArg some held)
    exact ⟨by rw [(one a h _ x).1,(one b k _ y).1]; rfl,by rw [(one a h _ x).2,(one b k _ y).2]; exact ended.deliveries⟩
  · rename_i u v
    refine ⟨?_,by rw [(one a h _ x).2,(one b k _ y).2]⟩
    rw [(one a h _ x).1,(one b k _ y).1]
    have next := congrArg (fun x : Held μ lim => some {x with recipient := v.cover g}) held
    simp only [Option.map_some,Held.cover,found] at next ⊢
    exact next

private theorem config_same (same : a.Same g b) : config a = config b := by
  simp only [config,same.primary,same.slop,same.tapLimit]

private theorem observe_same (same : a.Same g b) (p : Point) (e : Event) :
    (observeIdle a p e).Same g (observeIdle b p e) := by
  have found := pick_same same p
  unfold observeIdle
  split <;> split <;> first
    | (rename_i x _ y; rw [x,y] at found)
    | (rename_i x _ _ y; rw [x,y] at found)
  all_goals simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at found
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,by simp only [List.map_cons,List.map_nil,Delivery.cover,found]⟩

private theorem start_same (same : a.Same g b) (now : Nat) (p : PointerEvent) (n : UInt8) :
    (start a now p n).Same g (start b now p n) := by
  have found := pick_same same p.position
  unfold start
  split <;> split <;> first
    | (rename_i x _ y; rw [x,y] at found)
    | (rename_i x _ _ y; rw [x,y] at found)
  all_goals simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at found
  · exact ⟨rfl,rfl⟩
  · exact ⟨by simp only [Option.map_some,Held.cover,found,config_same same],
      by simp only [List.map_cons,List.map_nil,Delivery.cover,found]⟩

private theorem track_same {h k : Held μ lim} (held : h.cover g = k.cover g) (next : Gesture.Press.State) (sig : Signal)
    (obs : observation sig) : (track h next sig obs).Same g (track k next sig obs) := by
  have views : h.recipient.cover g = k.recipient.cover g := congrArg (·.recipient) held
  refine ⟨?_,by simp only [track,List.map_cons,List.map_nil,Delivery.cover,views]⟩
  exact congrArg (fun x : Held μ lim => some {x with gesture := next}) held

private theorem pointer_same (same : a.Same g b) {h k : Held μ lim} (held : h.cover g = k.cover g) (now : Nat)
    (p : PointerEvent) (y : Bool) : (heldPointer a h now p y).Same g (heldPointer b k now p y) := by
  have views : h.recipient.cover g = k.recipient.cover g := congrArg (·.recipient) held
  have button : h.button = k.button := congrArg (·.button) held
  have gesture : h.gesture = k.gesture := congrArg (·.gesture) held
  have stamp : h.downTimeMs = k.downTimeMs := congrArg (·.downTimeMs) held
  have late : h.recipient.overheld p = k.recipient.overheld p := by
    have : h.recipient.press = k.recipient.press := congrArg (·.press) views
    simp only [Recipient.overheld,this,show h.recipient.spent = k.recipient.spent from congrArg (·.spent) views]
  have over : (pick a p.position).map Recipient.owner = (pick b p.position).map Recipient.owner := by
    have found := pick_same same p.position
    cases x : pick a p.position <;> cases y : pick b p.position <;> rw [x,y] at found <;>
      simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at found
    exact congrArg some (owner_same found)
  have click : control h.recipient.target = control k.recipient.target := by
    have one (t : HitTarget μ lim) : control (t.cover g) = control t := by
      simp only [control,HitTarget.cover,LaidOut.cover_source,Retained.cover_kind]
    rw [← one h.recipient.target,← one k.recipient.target]
    exact congrArg (fun r : Recipient μ lim => control r.target) views
  have time : tapTime h now p.gestureTimeMs = tapTime k now p.gestureTimeMs := by simp only [tapTime,gesture,stamp]
  unfold heldPointer
  dsimp only
  simp only [time,config_same same,same.primary,gesture,button,over,owner_same views,click,late]
  cases p.action with
  | up n =>
    dsimp only
    split
    · exact track_same held ..
    split
    · exact finish_same (s := some h) (t := some k) (congrArg some held)
    · exact ⟨rfl,by simp only [List.map_cons,List.map_nil,Delivery.cover,views]⟩
  | _ => exact track_same held ..

private theorem route_same (same : a.Same g b) (now : Nat) (e : Event) {s t : State μ lim}
    (held : s.map (Held.cover g) = t.map (Held.cover g)) : (route a now e s).Same g (route b now e t) := by
  unfold route
  split
  · exact finish_same held
  cases s <;> cases t <;> simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at held
  · cases e.raw with
    | pointer p =>
      dsimp only
      cases p.action with
      | down n =>
        dsimp only
        by_cases made : e.synthetic = true
        · simp only [made,↓reduceIte]; exact idle_same rfl
        · simp only [made]; exact start_same same ..
      | up => exact idle_same rfl
      | _ => exact observe_same same ..
    | scroll p => exact observe_same same ..
    | _ => exact idle_same rfl
  · rename_i h k
    cases e.raw with
    | pointer p => exact pointer_same same held ..
    | scroll p =>
      have gesture : h.gesture = k.gesture := congrArg (·.gesture) held
      have stamp : h.downTimeMs = k.downTimeMs := congrArg (·.downTimeMs) held
      have time : scrollTime h now = scrollTime k now := by simp only [scrollTime,gesture,stamp]
      dsimp only
      rw [time,config_same same,gesture]
      exact track_same held ..
    | _ => exact idle_same (congrArg some held)

/-- **One event goes to the same views**, whatever the private texts are, and the press after it is the same. -/
theorem step_same (same : a.Same g b) {s t : State μ lim} (held : s.map (Held.cover g) = t.map (Held.cover g)) (now : Nat)
    (e : Event) : (step a s now e).Same g (step b t now e) := by
  have first := repair_same same held
  have next := route_same same now e first.state
  exact ⟨next.state,by simp only [step,Batch.thenDo,List.map_append,first.deliveries,next.deliveries]⟩

end

end LeanGtk.Grab
