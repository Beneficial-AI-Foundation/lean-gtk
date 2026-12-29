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

/-- A target with the birth frame of this particular appearance. -/
structure Recipient (μ : Type) (lim : Limits) where
  target : HitTarget μ lim
  birth : Nat

/-- The owner includes the lifetime, so rebuilding an old address cannot steal a grab. -/
def Recipient.owner (r : Recipient μ lim) : Lifecycle.Owner := ⟨r.target.id,r.birth⟩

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

/-- Identify the outstanding obligation. -/
def token (s : State μ lim) : Option Token :=
  s.map fun h => ⟨h.recipient.owner,h.button⟩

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
  return ⟨t,o.birth⟩

private def live (ctx : Context μ lim) (id : NodeId) (n : HitTarget μ lim) : Bool :=
  let v := n.node.visibleFrame
  n.id == id && soundPath n && n.accepts ctx.accept ⟨v.x0,v.y0⟩

/-- A moved node retains ownership while it is eligible somewhere. The
current pointer can be entirely outside the window. -/
def refresh (ctx : Context μ lim) (r : Recipient μ lim) : Option (Recipient μ lim) :=
  if Lifecycle.owner? ctx.session r.target.id = some r.owner then
    ((HitTarget.frontToBack ctx.root).find? (live ctx r.target.id)).map fun t => ⟨t,r.birth⟩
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
    else if synthetic then finish (some h)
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

private theorem pick_mem (ctx : Context μ lim) (p : Point) (r : Recipient μ lim)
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
  return r

/-- Hover state is independent of press ownership. Supply none on leave or
reset. A move within the same owner refreshes its handlers without reentering. -/
def hoverChange (old next : Option (Recipient μ lim)) : List (Delivery μ lim) :=
  if old.map Recipient.owner == next.map Recipient.owner then []
  else (old.toList.map fun r => ⟨r,.hover false⟩) ++
       (next.toList.map fun r => ⟨r,.hover true⟩)

/-- A genuine down on a live target starts a grab and delivers exactly one down. -/
theorem starts (ctx : Context μ lim) (now : Nat) (b : UInt8) (p : Point)
    (mods : Modifiers) (stamp : Option UInt32) (r : Recipient μ lim) (pickOk : pick ctx p = some r) :
    let out := step ctx none now ⟨.pointer ⟨.down b,p,mods,stamp⟩,false⟩
    token out.state = some ⟨r.owner,b⟩ ∧
    out.deliveries = [⟨r,.down b ⟨.down b,p,mods,stamp⟩⟩] := by
  simp [step, Batch.thenDo, repair, idle, route, RawEvent.resets, start, pickOk, token]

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
    out.state = none ∧ ∃ tap, out.deliveries = [⟨q,.up h.button sample tap⟩] := by
  simp only [step, Batch.thenDo, repair]
  split
  · grind
  · next r eq =>
    have same : r = q := Option.some.inj (eq.symm.trans liveRoute)
    simp [route, RawEvent.resets, heldPointer, same]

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
      not_true_eq_false, List.nil_append, List.mem_singleton, true_and]
    rintro d rfl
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
      simp only [route,RawEvent.resets,Bool.false_eq_true,↓reduceIte,up,heldPointer,observeIdle]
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

/-- A release of the primary button is a tap on a control exactly if it is over the owner of the press.
Neither the time nor the way of the pointer matters. -/
theorem control_tap (ctx : Context μ lim) (h : Held μ lim) (now : Nat)
    (p : Point) (mods : Modifiers) (stamp : Option UInt32) (q : Recipient μ lim)
    (liveRoute : refresh ctx h.recipient = some q) (isControl : control q.target = true)
    (primary : h.button = ctx.primary) :
    let sample := PointerEvent.mk (.up h.button) p mods stamp
    (step ctx (some h) now ⟨.pointer sample,false⟩).deliveries =
      [⟨q,.up h.button sample ((pick ctx p).map Recipient.owner == some q.owner)⟩] := by
  simp only [step, Batch.thenDo, repair]
  split
  · grind
  · next r eq =>
    have same : r = q := Option.some.inj (eq.symm.trans liveRoute)
    simp [route, RawEvent.resets, heldPointer, same, isControl, primary]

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
    simp [route,RawEvent.resets,heldPointer] at ok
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

end LeanGtk.Grab
