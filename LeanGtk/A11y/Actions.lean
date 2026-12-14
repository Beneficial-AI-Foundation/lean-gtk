import LeanGtk.A11y.Tree

/-! # Accessibility actions against the current presentation (Plan.md §4.9 X-1, X-4, X-8)

Callers pass the installed layout and routing policy at execution time. Feed
messages through the same queue as ordinary events and focus requests through
the host's focus scope. Platform actions never mint activation tokens.
-/

namespace LeanGtk.A11y

variable {μ : Type} {lim : Limits}

/-- A platform request. SetValue replaces the field contents in one edit. -/
inductive Action where
  | activate
  | increment | decrement
  | setValue (value : String)
  | focus
  deriving DecidableEq, Repr

/-- The advertised capability required for a particular invocation. -/
def Action.kind : Action → ActionKind
  | .increment => .increment
  | .decrement => .decrement
  | .activate => .activate
  | .setValue _ => .setValue
  | .focus => .focus

/-- The bridge transports a message or a checked focus request to the runtime. -/
inductive Reply (μ : Type) where
  | message (msg : μ)
  | focus (id : NodeId)
  deriving DecidableEq, Repr

private def dispatch (t : LaidOut μ lim) : Action → Result (Reply μ)
  | .increment => do
    let some msg := t.source.handlers.onAdjust.bind (· .increment) | throw (.unsupported "increment")
    return .message msg
  | .decrement => do
    let some msg := t.source.handlers.onAdjust.bind (· .decrement) | throw (.unsupported "decrement")
    return .message msg
  | .activate => do
    let some msg := t.source.handlers.onTap | throw (.unsupported "activation")
    return .message msg
  | .setValue text => do
    lim.check .paragraphBytes text.utf8ByteSize
    let some edit := t.source.handlers.onChange | throw (.unsupported "editing")
    return .message (edit text)
  | .focus => .ok (.focus t.id)

/-- Refuse removed and ambiguous targets, unadvertised actions and oversized
edits. Resolve the handler from the live node after all visibility checks. -/
def perform (root : LaidOut μ lim) (id : NodeId) (action : Action) (policy : Policy μ := {}) :
    Result (Reply μ) :=
  match (nodes root).filter (fun t => t.id == id) with
  | [] => .error (.notFound "accessible target")
  | [t] =>
    if supports t policy action.kind then dispatch t action
    else .error (.unsupported "unavailable accessibility action")
  | _ => .error (.invalidArgument "ambiguous accessible target")

/-- Execution and advertisement consult exactly the same capability predicate. -/
theorem advertised (focus : Option NodeId) (policy : Policy μ) (t : LaidOut μ lim)
    (a : ActionKind) : a ∈ (describe focus policy t).actions ↔ supports t policy a := by
  cases a <;> simp [describe]

/-- Successful actions identify the same unique entry the bridge can query.
Both hidden and disabled states are checked before any message is sent. -/
theorem perform_ok (root : LaidOut μ lim) (id : NodeId) (a : Action)
    (policy : Policy μ) (reply : Reply μ) (ok : perform root id a policy = .ok reply) :
    ∃ t ∈ nodes root, t.id = id ∧ hidden t = false ∧ disabled t = false ∧
      (∀ focus, (derive root focus policy).lookup id = some (describe focus policy t) ∧
        a.kind ∈ (describe focus policy t).actions) ∧
      match a with
      | .increment => (t.source.handlers.onAdjust.bind (· .increment)).map Reply.message = some reply
      | .decrement => (t.source.handlers.onAdjust.bind (· .decrement)).map Reply.message = some reply
      | .activate => t.source.handlers.onTap.map Reply.message = some reply
      | .setValue text => text.utf8ByteSize ≤ lim.paragraphBytes ∧
        t.source.handlers.onChange.map (fun f => Reply.message (f text)) = some reply
      | .focus => reply = .focus id := by
  unfold perform at ok
  split at ok
  · contradiction
  next t found =>
    split at ok
    · rename_i can
      have h := List.mem_filter.mp (show t ∈ (nodes root).filter (fun t => t.id == id)
        from by rw [found]; simp)
      have eq := beq_iff_eq.mp h.2
      have visible := (Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp can).1
      refine ⟨t,h.1,eq,by simpa using visible.1,by simpa using visible.2,?_,?_⟩
      · intro focus
        refine ⟨?_,(advertised ..).mpr can⟩
        simp only [derive,Tree.lookup,List.filter_map]
        change (match ((nodes root).filter fun t => t.id == id).map (describe focus policy) with
          | [e] => some e | _ => none) = _
        rw [found]
        rfl
      · cases a with
        | activate | increment | decrement =>
          simp only [dispatch,pure,Except.pure] at ok
          split at ok
          · next m hm => cases ok; simp [hm]
          · contradiction
        | setValue text =>
          simp only [dispatch,bind,Except.bind,pure,Except.pure] at ok
          split at ok
          · contradiction
          next witness size =>
            cases witness
            split at ok
            · next f hf =>
              cases ok
              exact ⟨(Limits.check_eq_ok_iff ..).mp size,by simp [hf]⟩
            · contradiction
        | focus => simp [dispatch,eq] at ok; exact ok.symm
    · contradiction
  · contradiction

end LeanGtk.A11y
