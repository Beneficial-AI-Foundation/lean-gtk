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

/-- A handler observes the target identity, the delivered signal and its own slot. -/
abbrev Handler (μ : Type) (lim : Limits) := NodeId → Signal → Slot μ lim → Reply μ

/-- Dispatch one typed adjustment, declining unsupported operations. -/
def adjust (node : LaidOut μ lim) (a : Adjustment) : Reply μ :=
  let m := node.source.handlers.onAdjust.bind (· a)
  {message := m, consumed := m.isSome}

/-- Pointer positions become local only after hit-testing or capture. -/
def adjustPoint (node : LaidOut μ lim) (p : Point) : Reply μ :=
  adjust node (.point (p - node.origin) node.box.size)

private def adjustKey (node : LaidOut μ lim) (k : KeyEvent) : Reply μ :=
  if !k.down || k.modifiers.control || k.modifiers.alt || k.modifiers.meta then {} else
  match k.logical with
  | .right | .up => adjust node .increment
  | .left | .down => adjust node .decrement
  | .home => adjust node .minimum
  | .end => adjust node .maximum
  | .pageUp => adjust node .pageUp
  | .pageDown => adjust node .pageDown
  | _ => {}

/-- Default bubbling sends an accepted tap to the nearest tap handler. Hover
and edit notifications are local to the target. Only an unmodified, genuine
Enter or Space press activates a focused button after shortcut arbitration. -/
def controls : Handler μ lim := fun target signal slot =>
  if slot.phase == .capture then {} else
  match signal with
  | .down 1 p => if slot.node.id == target then adjustPoint slot.node p.position else {}
  | .input ⟨.scroll s,false⟩ => adjust slot.node (.wheel s.delta)
  | .up _ _ true =>
    let m := slot.node.source.handlers.onTap
    { message := m, consumed := m.isSome }
  | .input ⟨.key k,false⟩ =>
    if slot.node.id == target && slot.node.source.kind == .button && k.down && !k.repeat &&
        !k.modifiers.shift && !k.modifiers.control && !k.modifiers.alt && !k.modifiers.meta &&
        (k.logical == .enter || k.logical == .space) then
      let m := slot.node.source.handlers.onTap
      { message := m, consumed := m.isSome }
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

/-- Widget branch of shortcut arbitration, after text input and shortcuts decline. -/
def widget (target : HitTarget μ lim) (k : KeyEvent) : Option (Option μ) :=
  ((run target (.input ⟨.key k,false⟩)).find? (·.reply.consumed)).map (·.reply.message)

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

end LeanGtk.EventDispatch
