import LeanGtk.Event.HitTest
import LeanGtk.Event.Input

/-! # Two-phase event routing (Plan.md §4.6 H-2, §5.7)

The route is fixed before any handler runs. Each node has one capture slot and
one bubble slot. The handler returns a message and a propagation decision.
Messages are collected in visit order for a later application update.
-/

namespace LeanGtk.EventDispatch

variable {μ : Type} {lim : Limits}

/-- Target notifications. A cancellation has no authority to activate a control.
Other buttons during an implicit grab are observations of the held pointer. -/
inductive Signal where
  | down (button : UInt8) (sample : PointerEvent)
  | up (button : UInt8) (sample : PointerEvent) (tap : Bool)
  | cancel (button : UInt8)
  | chord (sample : PointerEvent)
  | hover (inside : Bool)
  | changed (value : String)
  | input (event : Event)
  deriving DecidableEq, Repr

/-- Distinct registrations for the two directions of propagation. -/
inductive Phase where
  | capture
  | bubble
  deriving DecidableEq, Repr

/-- One registration on the presented path, including the current handlers. -/
structure Slot (μ : Type) (lim : Limits) where
  phase : Phase
  node : LaidOut μ lim

/-- Registration identity is stable under changes of model and layout. -/
def Slot.key (slot : Slot μ lim) : Phase × NodeId := (slot.phase, slot.node.id)

/-- Emitting a message and consuming propagation are independent. -/
structure Reply (μ : Type) where
  message : Option μ := none
  consumed : Bool := false
  animation : Option Animation := none

/-- A request can travel only with a message from this exact handler call. -/
def Reply.emission (reply : Reply μ) : Option (μ × Option Animation) :=
  reply.message.map fun m => (m,reply.animation)

/-- A handler observes the target identity, the delivered signal and its own slot. -/
abbrev Handler (μ : Type) (lim : Limits) := NodeId → Signal → Slot μ lim → Reply μ

/-- Dispatch one typed adjustment, declining unsupported operations. -/
def adjust (node : LaidOut μ lim) (a : Adjustment) : Reply μ :=
  let m := node.source.handlers.onAdjust.bind (· a)
  {message := m, consumed := m.isSome}

/-- Pointer positions become local only after hit-testing or capture. -/
def adjustPoint (node : LaidOut μ lim) (p : Point) : Reply μ :=
  adjust node (.point (p - node.origin) node.box.size)

/-- The discrete adjustment bindings, after text and shortcut arbitration. -/
def keyAdjustment : LogicalKey → Option Adjustment
  | .right | .up => some .increment
  | .left | .down => some .decrement
  | .home => some .minimum
  | .end => some .maximum
  | .pageUp => some .pageUp
  | .pageDown => some .pageDown
  | _ => none

private def adjustKey (node : LaidOut μ lim) (k : KeyEvent) : Reply μ :=
  if !k.down || k.modifiers.control || k.modifiers.alt || k.modifiers.meta then {} else
  ((keyAdjustment k.logical).map (adjust node)).getD {}

/-- Default bubbling sends an accepted tap to the nearest tap handler. Hover
and edit notifications are local to the target. Only an unmodified, genuine
Enter or Space press activates a focused tap handler after shortcut arbitration. -/
def controls : Handler μ lim := fun target signal slot =>
  if slot.phase == .capture then {} else
  match signal with
  | .down 1 p => if slot.node.id == target then adjustPoint slot.node p.position else {}
  | .input ⟨.scroll s,false⟩ => adjust slot.node (.wheel s.delta)
  | .up _ _ true =>
    let m := slot.node.source.handlers.onTap
    { message := m, consumed := m.isSome, animation := slot.node.source.props.tapAnimation }
  | .input ⟨.key k,false⟩ =>
    if slot.node.id == target && k.down && !k.repeat &&
        !k.modifiers.shift && !k.modifiers.control && !k.modifiers.alt && !k.modifiers.meta &&
        (k.logical == .enter || k.logical == .space) then
      let m := slot.node.source.handlers.onTap
      { message := m, consumed := m.isSome, animation := slot.node.source.props.tapAnimation }
    else if slot.node.id == target then adjustKey slot.node k else {}
  | .changed value =>
    if slot.node.id == target then
      let m := slot.node.source.handlers.onChange.map (· value)
      { message := m, consumed := m.isSome }
    else {}
  | .hover inside =>
    if slot.node.id == target then
      { message := slot.node.source.handlers.onHover.map (· inside) }
    else {}
  | _ => {}

/-- One executed handler and the result obtained from that call. -/
structure Call (μ : Type) (lim : Limits) where
  slot : Slot μ lim
  reply : Reply μ

/-- Root to target, then target to root. -/
def plan (t : HitTarget μ lim) : List (Slot μ lim) :=
  t.path.map (Slot.mk .capture) ++ t.path.reverse.map (Slot.mk .bubble)

/-- A malformed path that repeats a registration cannot run any handler. -/
def soundPath (t : HitTarget μ lim) : Bool := decide ((plan t).map Slot.key).Nodup

/-- A path with distinct owner identities always dispatches. -/
theorem soundPath_of_distinct (t : HitTarget μ lim) (hd : (t.path.map LaidOut.id).Nodup) :
    soundPath t := by
  simp only [soundPath, decide_eq_true_eq, plan, List.map_append, List.map_map, List.nodup_append]
  simp only [List.Nodup, List.pairwise_map, List.pairwise_reverse, Function.comp_def,
    Slot.key, ne_eq, Prod.mk.injEq, true_and, List.mem_map] at *
  grind

/-- Independent specification of the complete execution prefix. A consuming
reply is always the final call. Only exhaustion may stop a non-consuming path. -/
inductive Runs (h : Slot μ lim → Reply μ) :
    List (Slot μ lim) → List (Call μ lim) → Prop where
  | done : Runs h [] []
  | stop {v vs} : (h v).consumed = true → Runs h (v :: vs) [⟨v,h v⟩]
  | more {v vs cs} : (h v).consumed = false → Runs h vs cs →
      Runs h (v :: vs) (⟨v,h v⟩ :: cs)

/-- Every trace is a prefix of the original capture and bubble path. -/
theorem Runs.prefix {h : Slot μ lim → Reply μ} {slots : List (Slot μ lim)}
    {calls : List (Call μ lim)} (r : Runs h slots calls) :
    calls.map Call.slot <+: slots := by
  induction r with
  | done => exact ⟨[],rfl⟩
  | @stop _ rest _ => exact ⟨rest,rfl⟩
  | more _ _ ih =>
    obtain ⟨rest,hr⟩ := ih
    exact ⟨rest, by simp [hr]⟩

private def visit (h : Slot μ lim → Reply μ) (rev : List (Call μ lim)) :
    List (Slot μ lim) → List (Call μ lim)
  | [] => rev.reverse
  | v :: vs =>
    let reply := h v
    let acc := Call.mk v reply :: rev
    if reply.consumed then acc.reverse else visit h acc vs

private theorem visit_runs (h : Slot μ lim → Reply μ) (rev : List (Call μ lim))
    (vs : List (Slot μ lim)) :
    ∃ cs, visit h rev vs = rev.reverse ++ cs ∧ Runs h vs cs := by
  induction vs generalizing rev with
  | nil => exact ⟨[],by simp [visit],.done⟩
  | cons v vs ih =>
    cases hc : (h v).consumed with
    | true => exact ⟨_,by simp [visit,hc],.stop hc⟩
    | false =>
      obtain ⟨cs,eq,r⟩ := ih (⟨v,h v⟩ :: rev)
      exact ⟨_, by simp [visit,hc,eq],.more hc r⟩

/-- Dispatch on a single immutable target. A registration runs at most once.
An invalid route returns an empty trace and can be diagnosed with soundPath. -/
def run (t : HitTarget μ lim) (signal : Signal) (handler : Handler μ lim := controls) :
    List (Call μ lim) :=
  if soundPath t then visit (handler t.id signal) [] (plan t) else []

/-- Extract messages in order without recomputing handlers. -/
def messages (calls : List (Call μ lim)) : List μ := calls.filterMap (·.reply.message)

/-- Animated messages in registration order. A silent call contributes nothing. -/
def emissions (calls : List (Call μ lim)) : List (μ × Option Animation) :=
  calls.filterMap (·.reply.emission)

/-- Discarding transaction metadata recovers the original ordered messages. -/
theorem emission_messages (calls : List (Call μ lim)) :
    (emissions calls).map Prod.fst = messages calls := by
  simp [emissions,messages,List.map_filterMap,Reply.emission,Function.comp_def]

/-- Winning keyboard handler, before projecting its plain application message. -/
def widgetReply (target : HitTarget μ lim) (k : KeyEvent) : Option (Reply μ) :=
  ((run target (.input ⟨.key k,false⟩)).find? (·.reply.consumed)).map Call.reply

/-- Widget branch of shortcut arbitration, after text input and shortcuts decline. -/
def widget (target : HitTarget μ lim) (k : KeyEvent) : Option (Option μ) :=
  ((run target (.input ⟨.key k,false⟩)).find? (·.reply.consumed)).map (·.reply.message)

private def capture (n : LaidOut μ lim) : Call μ lim := ⟨⟨.capture,n⟩,{}⟩

private theorem visit_target (t : HitTarget μ lim) (h : Slot μ lim → Reply μ) (m : μ)
    (a : Option Animation) (quiet : ∀ x, h ⟨.capture,x⟩ = {})
    (fires : h ⟨.bubble,t.node⟩ = ⟨some m,true,a⟩)
    (xs : List (LaidOut μ lim)) (rev : List (Call μ lim)) (rest : List (Slot μ lim)) :
    visit h rev (xs.map (Slot.mk .capture) ++ ⟨.bubble,t.node⟩ :: rest) =
      rev.reverse ++ xs.map capture ++ [⟨⟨.bubble,t.node⟩,⟨some m,true,a⟩⟩] := by
  induction xs generalizing rev with
  | nil => simp [visit,fires]
  | cons x xs ih =>
    simp only [List.map_cons,List.cons_append,visit,quiet,Bool.false_eq_true,ite_false,ih,
      List.reverse_cons,List.append_assoc,List.nil_append,capture]

/-- If the capture phase is silent and the target answers and consumes, its answer is the only one on
every valid path, whatever the handler is. -/
theorem handler_emission (t : HitTarget μ lim) (s : Signal) (h : Handler μ lim) (m : μ)
    (a : Option Animation) (ok : soundPath t) (quiet : ∀ x, h t.id s ⟨.capture,x⟩ = {})
    (fires : h t.id s ⟨.bubble,t.node⟩ = ⟨some m,true,a⟩) :
    emissions (run t s h) = [(m,a)] ∧
    ((run t s h).find? (·.reply.consumed)).map Call.reply = some ⟨some m,true,a⟩ := by
  have rev : t.path.reverse = t.node :: t.ancestors := List.reverse_reverse _
  have trace : run t s h = t.path.map capture ++ [⟨⟨.bubble,t.node⟩,⟨some m,true,a⟩⟩] := by
    simp only [run,ok,ite_true,plan,rev,List.map_cons,visit_target t (h t.id s) m a quiet fires,
      List.reverse_nil,List.nil_append]
  have silent (xs : List (LaidOut μ lim)) : emissions (xs.map capture) = [] ∧
      ((xs.map capture).find? (·.reply.consumed)) = none := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih => exact ih
  rw [trace,List.find?_append,(silent _).2]
  exact ⟨by rw [emissions,List.filterMap_append,← emissions,(silent _).1]; rfl,rfl⟩

/-- A consuming target emits one message on every valid path. Captures
remain silent and no ancestor can also activate in the bubble phase. -/
theorem target_emission (t : HitTarget μ lim) (s : Signal) (m : μ) (a : Option Animation)
    (ok : soundPath t) (fires : controls t.id s ⟨.bubble,t.node⟩ = ⟨some m,true,a⟩) :
    emissions (run t s) = [(m,a)] ∧
    ((run t s).find? (·.reply.consumed)).map Call.reply = some ⟨some m,true,a⟩ :=
  handler_emission t s controls m a ok (fun _ => rfl) fires

/-- The unanimated control projection used by edit and adjustment handlers. -/
theorem target_message (t : HitTarget μ lim) (s : Signal) (m : μ)
    (ok : soundPath t) (fires : controls t.id s ⟨.bubble,t.node⟩ = ⟨some m,true,none⟩) :
    messages (run t s) = [m] ∧
    ((run t s).find? (·.reply.consumed)).map (·.reply.message) = some (some m) := by
  obtain ⟨ms,reply⟩ := target_emission t s m none ok fires
  rw [← emission_messages,ms]
  exact ⟨rfl,by simpa using congrArg (Option.map Reply.message) reply⟩

/-- The observed trace follows the route exactly up to and including consumption. -/
theorem runs (t : HitTarget μ lim) (s : Signal) (h : Handler μ lim) (ok : soundPath t) :
    Runs (h t.id s) (plan t) (run t s h) := by
  obtain ⟨cs,eq,hr⟩ := visit_runs (h t.id s) [] (plan t)
  simpa [run, ok, eq] using hr

/-- Number of handler steps in the two phases, with the root at depth one. -/
theorem bounded (t : HitTarget μ lim) (s : Signal) (h : Handler μ lim) :
    (((run t s h).map Call.slot).map Slot.key).Nodup ∧
    (run t s h).length ≤ 2 * t.path.length := by
  by_cases ok : soundPath t
  · have pre := (runs t s h ok).prefix
    have hn : ((plan t).map Slot.key).Nodup := by simpa [soundPath] using ok
    refine ⟨hn.sublist (pre.map Slot.key).sublist, ?_⟩
    simpa [plan, Nat.two_mul] using pre.length_le
  · simp [run,ok]

/-- An unmodified key press used at the widget dispatch boundary. -/
def press (physical : UInt32) (k : LogicalKey) : KeyEvent :=
  {physical,logical := k,down := true}

/-- An accepted pointer or keyboard tap retains the target declaration's
transaction, independently of every other message value. -/
theorem tap_animation (t : HitTarget μ lim) (m : μ) (ok : soundPath t)
    (tap : t.node.source.handlers.onTap = some m)
    (button : UInt8) (sample : PointerEvent) (code : UInt32) :
    let a := t.node.source.props.tapAnimation
    emissions (run t (.up button sample true)) = [(m,a)] ∧
    widgetReply t (press code .enter) = some ⟨some m,true,a⟩ ∧
    widgetReply t (press code .space) = some ⟨some m,true,a⟩ := by
  refine ⟨(target_emission t _ m _ ok ?_).1,
    (target_emission t (.input ⟨.key (press code .enter),false⟩) m _ ok ?_).2,
    (target_emission t (.input ⟨.key (press code .space),false⟩) m _ ok ?_).2⟩
  all_goals simp [controls,press,HitTarget.id,tap]

/-- Accepted pointer activation and both keyboard shortcuts reach the
same handler. The keyboard result is what shortcut arbitration receives. -/
theorem tap_parity (t : HitTarget μ lim) (m : μ) (ok : soundPath t)
    (tap : t.node.source.handlers.onTap = some m)
    (button : UInt8) (sample : PointerEvent) (code : UInt32) :
    messages (run t (.up button sample true)) = [m] ∧
    widget t (press code .enter) = some (some m) ∧
    widget t (press code .space) = some (some m) := by
  obtain ⟨ptr,enter,space⟩ := tap_animation t m ok tap button sample code
  rw [← emission_messages,ptr]
  refine ⟨rfl,?_,?_⟩
  · simpa [widget,widgetReply] using congrArg (Option.map Reply.message) enter
  · simpa [widget,widgetReply] using congrArg (Option.map Reply.message) space

/-- A keyboard adjustment consumes the same reply as the control's
adjustment handler on this presentation. -/
theorem key_parity (t : HitTarget μ lim) (m : μ) (ok : soundPath t)
    (code : UInt32) (k : LogicalKey) (a : Adjustment) (key : keyAdjustment k = some a)
    (change : t.node.source.handlers.onAdjust.bind (· a) = some m) :
    widget t (press code k) = some (some m) := by
  refine (target_message t (.input ⟨.key (press code k),false⟩) m ok ?_).2
  cases k <;> simp [keyAdjustment] at key
  all_goals subst a; simp [controls,HitTarget.id,press,adjustKey,keyAdjustment,adjust,change]

/-- Whether a path is sound does not depend on a private text (review/PLAN.md §4b). -/
theorem soundPath_cover (g : String → String) (t : HitTarget μ lim) : soundPath (t.cover g) = soundPath t := by
  have path : (t.cover g).path.map LaidOut.id = t.path.map LaidOut.id := by
    simp only [HitTarget.path,HitTarget.cover,List.map_reverse,List.map_cons,List.map_map,Function.comp_def,
      LaidOut.cover_id]
  have keys (u : HitTarget μ lim) : (plan u).map Slot.key =
      (u.path.map LaidOut.id).map (.capture,·) ++ (u.path.map LaidOut.id).reverse.map (.bubble,·) := by
    simp [plan,Slot.key,Function.comp_def,List.map_reverse]
  simp only [soundPath,keys,path]

private theorem one_key {α β : Type} (f : α → β) {xs : List α} (once : (xs.map f).Nodup) {a b : α} (left : a ∈ xs)
    (right : b ∈ xs) (same : f a = f b) : a = b := by
  induction xs with
  | nil => cases left
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at once
    rcases List.mem_cons.mp left with rfl | p <;> rcases List.mem_cons.mp right with rfl | q
    · rfl
    · exact absurd (List.mem_map.mpr ⟨b,q,same.symm⟩) once.1
    · exact absurd (List.mem_map.mpr ⟨a,p,same⟩) once.1
    · exact ih once.2 p q

private theorem runs_reply {h : Slot μ lim → Reply μ} {vs : List (Slot μ lim)} {cs : List (Call μ lim)} (r : Runs h vs cs) :
    ∀ c ∈ cs, c.slot ∈ vs ∧ c.reply = h c.slot := by
  induction r with
  | done => simp
  | stop => simp
  | more _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨⟨.head _,rfl⟩,fun c mem => ⟨.tail _ (ih c mem).1,(ih c mem).2⟩⟩

private theorem visit_replies {h k : Slot μ lim → Reply μ} (f : Slot μ lim → Slot μ lim) (same : ∀ v, h (f v) = k v)
    (vs : List (Slot μ lim)) (rev rev' : List (Call μ lim)) (old : rev.map Call.reply = rev'.map Call.reply) :
    (visit h rev (vs.map f)).map Call.reply = (visit k rev' vs).map Call.reply := by
  induction vs generalizing rev rev' with
  | nil => simp only [List.map_nil,visit,List.map_reverse,old]
  | cons v vs ih =>
    simp only [List.map_cons,visit,same]
    split
    · simp only [List.map_reverse,List.map_cons,old]
    · exact ih _ _ (by simp only [List.map_cons,old])

private theorem emissions_replies (cs : List (Call μ lim)) :
    emissions cs = (cs.map Call.reply).filterMap Reply.emission := by
  simp [emissions,List.filterMap_map,Function.comp_def]

private theorem run_blind (g : String → String) {h : Handler μ lim}
    (blind : ∀ id sig (v : Slot μ lim), h id sig ⟨v.phase,v.node.cover g⟩ = h id sig v) (t : HitTarget μ lim) (sig : Signal) :
    (run (t.cover g) sig h).map Call.reply = (run t sig h).map Call.reply := by
  have slots : plan (t.cover g) = (plan t).map fun v => ⟨v.phase,v.node.cover g⟩ := by
    simp [plan,HitTarget.path,HitTarget.cover,Function.comp_def,List.map_reverse]
  have name : (t.cover g).id = t.id := LaidOut.cover_id ..
  simp only [run,soundPath_cover,slots,name]
  split
  · exact visit_replies _ (blind t.id sig) _ _ _ rfl
  · rfl

/-- A handler that does not depend on a private text says the same about a covered view. -/
theorem emissions_same {g : String → String} {h : Handler μ lim}
    (blind : ∀ id sig (v : Slot μ lim), h id sig ⟨v.phase,v.node.cover g⟩ = h id sig v) (t : HitTarget μ lim) (sig : Signal) :
    emissions (run (t.cover g) sig h) = emissions (run t sig h) := by
  rw [emissions_replies,emissions_replies (run t sig h),run_blind g blind]

/-- The ordinary handler does not depend on a private text. -/
theorem controls_cover (g : String → String) (id : NodeId) (sig : Signal) (v : Slot μ lim) :
    controls id sig ⟨v.phase,v.node.cover g⟩ = controls id sig v := by
  obtain ⟨phase,node⟩ := v
  have one : adjust (node.cover g) = adjust node := funext fun a => by
    simp only [adjust,LaidOut.cover_source,Retained.cover_handlers,Handlers.cover]
  simp only [controls,adjustPoint,adjustKey,one,LaidOut.cover_id,LaidOut.cover_source,LaidOut.cover_origin,
    LaidOut.cover_box,Retained.cover_props,Retained.cover_handlers,Handlers.cover]

/-- **The ordinary answers do not depend on a private text.** Each view on the way answers as it does with the text. -/
theorem run_cover (g : String → String) (t : HitTarget μ lim) (sig : Signal) :
    (run (t.cover g) sig).map Call.reply = (run t sig).map Call.reply := run_blind g (controls_cover g) t sig

/-- The messages of a covered view. -/
theorem emissions_cover (g : String → String) (t : HitTarget μ lim) (sig : Signal) :
    emissions (run (t.cover g) sig) = emissions (run t sig) := emissions_same (controls_cover g) t sig

/-- The answer to a key. -/
theorem widgetReply_cover (g : String → String) (t : HitTarget μ lim) (k : KeyEvent) :
    widgetReply (t.cover g) k = widgetReply t k := by
  have one (t : HitTarget μ lim) : widgetReply t k =
      ((run t (.input ⟨.key k,false⟩)).map Call.reply).find? (·.consumed) := by
    simp only [widgetReply,List.find?_map]; rfl
  rw [one,one t,run_cover]

/-- **A key that types is not for the view**: it adjusts nothing, and only the press of Space sends a tap, if the view has
a handler for one. -/
theorem widgetReply_typed (t : HitTarget μ lim) (k : KeyEvent) (types : keyAdjustment k.logical = none ∧ k.logical ≠ .enter)
    (quiet : k.down = false ∨ t.handlers.onTap = none) : widgetReply t k = none := by
  unfold widgetReply
  rw [Option.map_eq_none_iff,List.find?_eq_none]
  intro c called
  unfold run at called
  split at called
  · rename_i sound
    obtain ⟨cs,eq,runs⟩ := visit_runs (controls t.id (.input ⟨.key k,false⟩)) [] (plan t)
    rw [eq] at called
    obtain ⟨here,reply⟩ := runs_reply runs c called
    rw [reply]
    unfold controls
    split
    · simp
    · rename_i up
      simp only [adjustKey,types.1,Option.map_none,Option.getD_none,ite_self]
      by_cases own : (c.slot.node.id == t.id) = true
      · have bubble : c.slot.phase = .bubble := by cases h : c.slot.phase <;> simp_all
        have node : c.slot = ⟨.bubble,t.node⟩ := one_key Slot.key (of_decide_eq_true sound) here
          (by simp [plan,HitTarget.path]) (by simp only [Slot.key,bubble,beq_iff_eq.mp own]; rfl)
        rcases quiet with up | none_
        · simp [up]
        · have : c.slot.node.source.handlers.onTap = none := by rw [node]; exact none_
          simp only [this]
          split <;> simp
      · simp [own]
  · cases called

/-- **A view that has no handler for taps and none for adjustments says nothing to a key**, and no view around it does. -/
theorem widgetReply_mute (t : HitTarget μ lim) (k : KeyEvent) (tap : t.handlers.onTap = none)
    (fix : t.handlers.onAdjust = none) {r : Reply μ} (answer : widgetReply t k = some r) : r.message = none := by
  obtain ⟨c,found,rfl⟩ := Option.map_eq_some_iff.mp answer
  have called := List.mem_of_find?_eq_some found
  unfold run at called
  split at called
  · rename_i sound
    obtain ⟨cs,eq,runs⟩ := visit_runs (controls t.id (.input ⟨.key k,false⟩)) [] (plan t)
    rw [eq] at called
    obtain ⟨here,reply⟩ := runs_reply runs c called
    rw [reply]
    unfold controls
    split
    · rfl
    · by_cases own : (c.slot.node.id == t.id) = true
      · have bubble : c.slot.phase = .bubble := by cases h : c.slot.phase <;> simp_all
        have node : c.slot = ⟨.bubble,t.node⟩ := one_key Slot.key (of_decide_eq_true sound) here
          (by simp [plan,HitTarget.path]) (by simp only [Slot.key,bubble,beq_iff_eq.mp own]; rfl)
        have tap : t.node.source.handlers.onTap = none := tap
        have fix : t.node.source.handlers.onAdjust = none := fix
        have quiet (a : Adjustment) : (adjust t.node a).message = none := by
          simp only [adjust,fix]; rfl
        rw [node]
        dsimp only
        split
        · exact tap
        · split
          · unfold adjustKey
            split
            · rfl
            · cases keyAdjustment k.logical with
              | none => rfl
              | some a => exact quiet a
          · rfl
      · simp [own]
  · cases called

/-- An edit is told to its own view alone, and at most once. -/
theorem changed_emissions (t : HitTarget μ lim) (value : String) : emissions (run t (.changed value)) =
    if soundPath t then (t.handlers.onChange.map fun f => (f value,none)).toList else [] := by
  by_cases ok : soundPath t = true
  · rw [ite_eq_left ok]
    cases has : t.handlers.onChange with
    | some f =>
      exact (target_emission t _ (f value) none ok (by
        simp [controls,HitTarget.id,show t.node.source.handlers.onChange = some f from has])).1
    | none =>
      have mute : ∀ v ∈ plan t, (controls t.id (.changed value) v).message = none := by
        intro v mem
        obtain ⟨phase,node⟩ := v
        have own : node.id = t.id → node.source.handlers.onChange = none := fun same => by
          have keys : ((plan t).map Slot.key).Nodup := by simpa [soundPath] using ok
          have there : (⟨phase,t.node⟩ : Slot μ lim) ∈ plan t := by
            cases phase <;> simp [plan,HitTarget.path]
          have := one_key Slot.key keys mem there (by simp only [Slot.key,same]; rfl)
          cases this
          exact has
        cases phase
        · rfl
        · simp only [controls]
          split
          · rfl
          · split
            · rename_i e; rw [own (eq_of_beq e)]; rfl
            · rfl
      refine List.filterMap_eq_nil_iff.mpr fun c called => ?_
      obtain ⟨here,reply⟩ := runs_reply (runs t (.changed value) controls ok) c called
      simp only [Reply.emission,reply,mute _ here,Option.map_none]
  · simp [run,ok,emissions]

/-! ## Where a message comes from (review/PLAN.md §4b.inv) -/

/-- Every message of a dispatch is the answer of the handler for a view of the path. -/
theorem run_from {t : HitTarget μ lim} {sig : Signal} {h : Handler μ lim} {c : Call μ lim} (mem : c ∈ run t sig h) :
    c.slot.node ∈ t.node :: t.ancestors ∧ c.reply = h t.id sig c.slot := by
  by_cases ok : soundPath t
  · have trace := runs t sig h ok
    have answered : ∀ c ∈ run t sig h, c.reply = h t.id sig c.slot := by
      generalize run t sig h = calls at trace
      generalize plan t = slots at trace
      induction trace with
      | done => simp
      | stop => simp
      | more _ _ ih => exact List.forall_mem_cons.mpr ⟨rfl,ih⟩
    refine ⟨?_,answered c mem⟩
    have := trace.prefix.sublist.subset (List.mem_map_of_mem (f := Call.slot) mem)
    simp only [plan,List.mem_append,List.mem_map,List.mem_reverse,HitTarget.path] at this
    rcases this with ⟨a,mem,eq⟩ | ⟨a,mem,eq⟩ <;> (rw [← eq]; exact mem)
  · rw [run,ite_eq_right ok] at mem
    contradiction

/-- An adjustment says what the view's own handler says. -/
theorem adjust_gives {Q : μ → Prop} {n : LaidOut μ lim} (h : n.source.handlers.Gives Q) (a : Adjustment) {m : μ}
    (said : (adjust n a).message = some m) : Q m := by
  obtain ⟨f,has,said⟩ := Option.bind_eq_some_iff.mp said
  exact h.onAdjust f a m has said

/-- **A view without handlers for taps, adjustments and the pointer over it says nothing**, but to a new text. -/
theorem controls_mute {slot : Slot μ lim} (tap : slot.node.source.handlers.onTap = none)
    (fix : slot.node.source.handlers.onAdjust = none) (over : slot.node.source.handlers.onHover = none) (target : NodeId)
    {sig : Signal} (other : ∀ x, sig ≠ .changed x) : (controls target sig slot).message = none := by
  have quiet (a : Adjustment) : (adjust slot.node a).message = none := by simp only [adjust,fix]; rfl
  unfold controls
  split
  · rfl
  split
  · split
    · exact quiet _
    · rfl
  · exact quiet _
  · exact tap
  · split
    · exact tap
    · split
      · unfold adjustKey
        split
        · rfl
        · cases keyAdjustment _ with
          | none => rfl
          | some a => exact quiet a
      · rfl
  · exact absurd rfl (other _)
  · split
    · dsimp only; rw [over]; rfl
    · rfl
  · rfl

/-- The ordinary handler says only what the handlers of the view say. -/
theorem controls_gives {Q : μ → Prop} {slot : Slot μ lim} (h : slot.node.source.handlers.Gives Q) (target : NodeId)
    (sig : Signal) {m : μ} (said : (controls target sig slot).message = some m) : Q m := by
  have key (k : KeyEvent) (said : (adjustKey slot.node k).message = some m) : Q m := by
    unfold adjustKey at said
    split at said
    · contradiction
    · cases adj : keyAdjustment k.logical with
      | none => rw [adj] at said; contradiction
      | some a => rw [adj] at said; exact adjust_gives h a said
  unfold controls at said
  split at said
  · contradiction
  split at said
  · split at said
    · exact adjust_gives h _ said
    · contradiction
  · exact adjust_gives h _ said
  · exact h.onTap m said
  · split at said
    · exact h.onTap m said
    split at said
    · exact key _ said
    · contradiction
  · split at said
    · obtain ⟨f,has,rfl⟩ := Option.map_eq_some_iff.mp said
      exact h.onChange f _ has
    · contradiction
  · split at said
    · obtain ⟨f,has,rfl⟩ := Option.map_eq_some_iff.mp said
      exact h.onHover f _ has
    · contradiction
  · contradiction

/-- The same for the answer of a focused view to a key. -/
theorem widgetReply_gives {Q : μ → Prop} {t : HitTarget μ lim} (h : t.Every (Handlers.Gives Q)) {k : KeyEvent}
    {r : Reply μ} {m : μ} (answer : widgetReply t k = some r) (said : r.message = some m) : Q m := by
  obtain ⟨c,found,rfl⟩ := Option.map_eq_some_iff.mp answer
  obtain ⟨mem,eq⟩ := run_from (List.mem_of_find?_eq_some found)
  rw [eq] at said
  exact controls_gives (h _ mem) _ _ said

end LeanGtk.EventDispatch
