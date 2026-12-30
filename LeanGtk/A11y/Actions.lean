import LeanGtk.A11y.Tree
import LeanGtk.Tree.Origin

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
  | increment | decrement | minimum | maximum | pageUp | pageDown
  /-- Same window-relative logical point as a pointer sample. -/
  | point (position : Point)
  /-- Same logical displacement as a scroll sample. -/
  | wheel (delta : Point)
  | setValue (value : String)
  | focus
  deriving DecidableEq, Repr

/-- The advertised capability required for a particular invocation. -/
def Action.kind : Action → ActionKind
  | .minimum => .minimum
  | .maximum => .maximum
  | .pageUp => .pageUp
  | .pageDown => .pageDown
  | .point _ => .point
  | .wheel _ => .wheel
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
  | .minimum => do
    let some msg := t.source.handlers.onAdjust.bind (· .minimum) | throw (.unsupported "minimum")
    return .message msg
  | .maximum => do
    let some msg := t.source.handlers.onAdjust.bind (· .maximum) | throw (.unsupported "maximum")
    return .message msg
  | .pageUp => do
    let some msg := t.source.handlers.onAdjust.bind (· .pageUp) | throw (.unsupported "pageUp")
    return .message msg
  | .pageDown => do
    let some msg := t.source.handlers.onAdjust.bind (· .pageDown) | throw (.unsupported "pageDown")
    return .message msg
  | .point p => do
    let some msg := t.source.handlers.onAdjust.bind (· (.point (p - t.origin) t.box.size)) | throw (.unsupported "point")
    return .message msg
  | .wheel p => do
    let some msg := t.source.handlers.onAdjust.bind (· (.wheel p)) | throw (.unsupported "wheel")
    return .message msg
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

/-- Keep a successful activation paired with the request of its unique live
handler. Focus, edits and adjustments carry no tap transaction. The host can
enqueue a message with Host.enqueueTransactions after this check. -/
def performTransaction (root : LaidOut μ lim) (id : NodeId) (action : Action)
    (policy : Policy μ := {}) : Result (Reply μ × Option Animation) :=
  match (nodes root).filter (fun t => t.id == id) with
  | [] => .error (.notFound "accessible target")
  | [t] =>
    if supports t policy action.kind then
      (dispatch t action).map fun reply =>
        (reply,if action == .activate then t.source.props.tapAnimation else none)
    else .error (.unsupported "unavailable accessibility action")
  | _ => .error (.invalidArgument "ambiguous accessible target")

/-- Adding transaction metadata preserves every refusal, focus request
and message of the checked accessibility API. -/
theorem transaction_reply (root : LaidOut μ lim) (id : NodeId) (action : Action)
    (policy : Policy μ) :
    (performTransaction root id action policy).map Prod.fst = perform root id action policy := by
  unfold performTransaction perform
  split
  · rfl
  next t _ =>
    split
    · cases dispatch t action <;> rfl
    · rfl
  · rfl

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
      | .minimum => (t.source.handlers.onAdjust.bind (· .minimum)).map Reply.message = some reply
      | .maximum => (t.source.handlers.onAdjust.bind (· .maximum)).map Reply.message = some reply
      | .pageUp => (t.source.handlers.onAdjust.bind (· .pageUp)).map Reply.message = some reply
      | .pageDown => (t.source.handlers.onAdjust.bind (· .pageDown)).map Reply.message = some reply
      | .point p => (t.source.handlers.onAdjust.bind (· (.point (p - t.origin) t.box.size))).map Reply.message = some reply
      | .wheel p => (t.source.handlers.onAdjust.bind (· (.wheel p))).map Reply.message = some reply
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
        | activate | increment | decrement | minimum | maximum | pageUp | pageDown | point | wheel =>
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

/-- Adjustment corresponding to the request. Window coordinates are
converted against the same presented frame as native pointer input. -/
def Action.adjustment (t : LaidOut μ lim) : Action → Option Adjustment
  | .increment => some .increment
  | .decrement => some .decrement
  | .minimum => some .minimum
  | .maximum => some .maximum
  | .pageUp => some .pageUp
  | .pageDown => some .pageDown
  | .point p => some (.point (p - t.origin) t.box.size)
  | .wheel delta => some (.wheel delta)
  | _ => none

/-- The current visible, enabled target is unambiguous and the host allows
ordinary actions. Protected operations require separate authorization. -/
structure Available (root t : LaidOut μ lim) (p : Policy μ) : Prop where
  unique : (nodes root).filter (fun n => n.id == t.id) = [t]
  shown : hidden t = false
  enabled : disabled t = false
  ordinary : p.secure t.id = false

variable {root t : LaidOut μ lim} {p : Policy μ}

/-- Every available tap handler is invocable through the bridge. -/
theorem Available.activate (ok : Available root t p) (m : μ)
    (tap : t.source.handlers.onTap = some m) :
    perform root t.id .activate p = .ok (.message m) := by
  simp [perform,ok.unique,supports,Action.kind,ok.shown,ok.enabled,ok.ordinary,tap,dispatch]; rfl

/-- Every bounded replacement uses the actual editor handler, except in a field for a secret. -/
theorem Available.edit (ok : Available root t p) (value : String)
    (size : value.utf8ByteSize ≤ lim.paragraphBytes) (plain : t.source.handlers.secretInput = none)
    (f : String → μ) (edit : t.source.handlers.onChange = some f) :
    perform root t.id (.setValue value) p = .ok (.message (f value)) := by
  have bound : lim.check .paragraphBytes value.utf8ByteSize = .ok () :=
    (Limits.check_eq_ok_iff ..).mpr size
  simp [perform,ok.unique,supports,Action.kind,ok.shown,ok.enabled,ok.ordinary,plain,edit,dispatch,bound]; rfl

/-- No request sets the value of a field for a secret, under any policy. The error is the same for every
value and every secret, and the size of the value is not looked at. -/
theorem perform_secret (root t : LaidOut μ lim) (id : NodeId) (value : String) (p : Policy μ)
    (one : (nodes root).filter (fun n => n.id == id) = [t])
    (hidden : t.source.handlers.secretInput.isSome) :
    perform root id (.setValue value) p = .error (.unsupported "unavailable accessibility action") := by
  have shut : t.source.handlers.secretInput.isNone = false := by
    cases h : t.source.handlers.secretInput <;> simp_all
  simp [perform,one,supports,Action.kind,shut]

/-- Discrete and continuous invocations share their exact adjustment,
including the endpoint policy of the live handler. -/
theorem Available.adjust (ok : Available root t p) (a : Action) (op : Adjustment)
    (same : a.adjustment t = some op)
    (point : ∀ pos, a = .point pos → roleOf t.source = .slider)
    (wheel : ∀ delta, a = .wheel delta →
      roleOf t.source = .slider ∨ roleOf t.source = .spinButton)
    (m : μ) (issued : t.source.handlers.onAdjust.bind (· op) = some m) :
    perform root t.id a p = .ok (.message m) := by
  have handler : t.source.handlers.onAdjust.isSome := by
    cases h : t.source.handlers.onAdjust <;> simp_all
  cases a <;> simp [Action.adjustment] at same
  all_goals subst op
  all_goals first
    | solve | simp [perform,ok.unique,supports,Action.kind,ok.shown,ok.enabled,ok.ordinary,issued,dispatch]; rfl
    | skip
  · simp [perform,ok.unique,supports,Action.kind,ok.shown,ok.enabled,ok.ordinary,
      issued,dispatch,handler,point _ rfl]; rfl
  · rcases wheel _ rfl with h | h <;>
      simp [perform,ok.unique,supports,Action.kind,ok.shown,ok.enabled,ok.ordinary,
        issued,dispatch,handler,h] <;> rfl

private theorem preorder_part {t u : LaidOut μ lim} (mem : u ∈ preorder t) : Nested.Part t u := by
  induction t using Nested.induct with | step t ih =>
  rw [preorder,List.mem_cons,List.mem_flatMap] at mem
  rcases mem with rfl | ⟨c,_,mem⟩
  · exact .self
  · exact (ih c.val (Array.mem_toList_iff.mpr c.property) mem).up (Array.mem_toList_iff.mpr c.property)

/-- What holds of the handlers of every view of a tree holds of each view that assistive technology sees. -/
theorem nodes_every {P : Handlers μ → Prop} {root t : LaidOut μ lim} (h : root.Every P) (mem : t ∈ nodes root) :
    P t.source.handlers := (h t (preorder_part (nodes_eq root ▸ mem))).own

/-- A message that assistive technology asks for is one of the handlers of the view (review/PLAN.md §4b.inv). -/
theorem performTransaction_gives {P : Handlers μ → Prop} {Q : μ → Prop} (gives : ∀ h, P h → h.Gives Q)
    {root : LaidOut μ lim} (h : root.Every P) {id : NodeId} {a : Action} {policy : Policy μ} {m : μ}
    {animation : Option Animation} (ok : performTransaction root id a policy = .ok (.message m,animation)) : Q m := by
  have plain := transaction_reply root id a policy
  rw [ok] at plain
  obtain ⟨t,mem,_,_,_,_,said⟩ := perform_ok root id a policy (.message m) plain.symm
  have own := gives _ (h t (preorder_part (nodes_eq root ▸ mem))).own
  cases a <;> dsimp only at said
  all_goals first
    | contradiction
    | (obtain ⟨m',has,eq⟩ := Option.map_eq_some_iff.mp said
       cases eq
       obtain ⟨f,on,said⟩ := Option.bind_eq_some_iff.mp has
       exact own.onAdjust f _ _ on said)
    | (obtain ⟨m',has,eq⟩ := Option.map_eq_some_iff.mp said
       cases eq
       exact own.onTap _ has)
    | (obtain ⟨f,has,eq⟩ := Option.map_eq_some_iff.mp said.2
       cases eq
       exact own.onChange f _ has)

/-- **An action of assistive technology does the same whatever the private texts are** (review/PLAN.md §4b): the same message, the
same focus or the same refusal. -/
theorem performTransaction_cover (g : String → String) (root : LaidOut μ lim) (id : NodeId) (a : Action) (policy : Policy μ)
    (blind : policy.Blind g) : performTransaction (root.cover g) id a policy = performTransaction root id a policy := by
  have one (t : LaidOut μ lim) : dispatch (t.cover g) a = dispatch t a := by
    cases a <;> simp only [dispatch,LaidOut.cover_source,Retained.cover_handlers,Handlers.cover_onAdjust,Handlers.cover_onTap,
      Handlers.cover_onChange,LaidOut.cover_origin,LaidOut.cover_box,LaidOut.cover_id]
  unfold performTransaction
  rw [nodes_cover,List.filter_map,show (fun t : LaidOut μ lim => t.id == id) ∘ LaidOut.cover g = fun t => t.id == id from
    funext fun t => by simp only [Function.comp_apply,LaidOut.cover_id]]
  cases (nodes root).filter (fun t => t.id == id) with
  | nil => rfl
  | cons t rest =>
    cases rest with
    | cons => rfl
    | nil =>
      simp only [List.map_cons,List.map_nil,supports_cover g policy blind,one,LaidOut.cover_source,Retained.cover_props]

end LeanGtk.A11y
