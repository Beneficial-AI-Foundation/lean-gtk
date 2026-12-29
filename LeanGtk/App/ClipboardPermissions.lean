import LeanGtk.App.Clipboard
import LeanGtk.App.Restricted
import LeanGtk.App.Route
import LeanGtk.App.WindowRoster

/-! # Scoped clipboard permissions (Plan.md §4.11 C-1, C-5, review/PLAN.md §2)

The host keeps a private slot. A candidate describes an operation to check
against that slot. It contains no callback or authority. Neither a general
activation nor an ordinary read command can fill an application read slot.
The host explicitly registers a recipient and routes the paste gesture.
-/

namespace LeanGtk.Clipboard.Permissions

variable {μ ε α : Type} {lim : Limits}

/-- Restricted profiles independently cap read access. Writes require
their own class, checked activation and payload. -/
inductive Reads where
  | deny
  | fields
  | application
  deriving DecidableEq, Repr

/-- Only an explicit legacy choice permits unscoped clipboard dispatch. -/
inductive Access where
  | legacy
  | restricted (reads : Reads := .deny)

/-- Legacy adapter boundary. Scoped operations use the host slot, never
the uncredentialed command path, including for field tickets and writes. -/
def project (access : Access) (lim : Limits) (ledger : Activation.State)
    (r : Commands.Request μ ε) : Result (Option (Clipboard.Request μ lim)) :=
  match access with
  | .legacy => Clipboard.request lim ledger r
  | .restricted _ => if Clipboard.accepted r then .error Cmd.denied else .ok none

/-- A recent activation, even for another authorized operation, cannot
enable an unscoped application read in any restricted mode. -/
theorem uncredentialed (reads : Reads) (lim : Limits) (ledger : Activation.State) (k : String → μ) :
    project (.restricted reads) lim ledger (ε := ε) (.clipboardRead k) = .error Cmd.denied := rfl

/-- Stable host address. The endpoint identifies the destination service
within this host session, independently of the selection channel. -/
structure Target where
  window : WindowRoster.Owner
  channel : Channel
  endpoint : Nat
  deriving DecidableEq

/-- A description presented to the checker. Application recipient numbers
are host registrations. A field has both a node generation and a ticket.
A write names the original activation and exact outgoing bytes. -/
inductive Operation where
  | application (recipient : Nat)
  | field (ticket : Route.Pasting)
  | write (token : UserActivation) (bytes : ByteArray)
  deriving DecidableEq

/-- The untrusted identity of a proposed transfer. Possession of this
value does not grant access to the clipboard. -/
structure Candidate where
  target : Target
  serial : Nat
  operation : Operation
  deriving DecidableEq

/-- Host observations at issue and recheck. The fixed profile is an
upper bound on each read mode. The live roster checks full generations. -/
structure Context where
  policy : Capability.Policy
  reads : Reads := .deny
  roster : WindowRoster.State
  target : Target
  now : Instant

/-- Obtain the class ceiling directly from the restricted window profile. -/
def Context.restricted (profile : Windows.Restricted.Profile) (reads : Reads)
    (roster : WindowRoster.State) (target : Target) (now : Instant) : Context :=
  ⟨profile.policy,reads,roster,target,now⟩

/-- A fixed application recipient installed by the host at startup. The
callback cannot be replaced at dispatch or by the peer supplying text. -/
structure Recipient (μ : Type) where
  target : Target
  id : Nat
  receive : String → μ

private inductive Delivery (μ : Type) (lim : Limits) where
  | application (recipient : Recipient μ)
  | field (ticket : Route.Pasting)
  | write (token : UserActivation) (payload : Payload lim)

private def Delivery.operation : Delivery μ lim → Operation
  | .application r => .application r.id
  | .field ticket => .field ticket
  | .write token payload => .write token payload.bytes

private structure Grant (μ : Type) (lim : Limits) where
  target : Target
  serial : Nat
  issued : Instant
  deadline : Instant
  delivery : Delivery μ lim

private def Grant.candidate (g : Grant μ lim) : Candidate :=
  ⟨g.target,g.serial,g.delivery.operation⟩

/-- Owned by the host, outside the application model. No public constructor
or setter accepts a candidate, raw grant, arbitrary deadline or serial. -/
structure State (μ : Type) (lim : Limits) where
  private mk ::
  private recipient : Option (Recipient μ)
  private next : Nat
  private slot : Option (Grant μ lim)
  private cursor : Nat

/-- Initially there is no authority. Application pasting requires a separate
host opt-in even with the read class and application mode enabled. -/
def State.initial (recipient : Option (Recipient μ) := none) : State μ lim :=
  ⟨recipient,0,none,0⟩

private def State.offer (s : State μ lim) (ctx : Context) (issued deadline : Instant)
    (d : Delivery μ lim) : Option (State μ lim × Candidate) := do
  guard (s.slot.isNone && ctx.roster.live ctx.target.window)
  let g : Grant μ lim := ⟨ctx.target,s.next,issued,deadline,d⟩
  return (⟨s.recipient,s.next + 1,some g,0⟩,g.candidate)

/-- Current authorization by operation. A field ticket cannot satisfy
the independent application read check or vice versa. -/
def Context.permits (ctx : Context) : Operation → Bool
  | .application _ => ctx.reads == .application && (ctx.policy.check .clipboardRead).isOk
  | .field _ => ctx.reads != .deny && (ctx.policy.check .fieldPaste).isOk
  | .write .. => (ctx.policy.check .clipboardWrite).isOk

/-- The validated event must be a paste press. Only fields may repeat it.
A synthetic event is never an application or field paste source. -/
def pastePress (event : Event) (allowRepeat : Bool) : Bool :=
  match event with
  | ⟨.key key,false⟩ => Route.fieldChord key == some .paste && (allowRepeat || !key.repeat)
  | _ => false

private def State.read (s : State μ lim) (ctx : Context) (before : Route.State μ lim α)
    (routed : Route.Output μ lim α) : Option (State μ lim × Candidate) := do
  let [event] := routed.events | none
  let now := max ctx.now before.activation.now
  let deadline := now + lim.activationWindow
  match before.liveField with
  | some field =>
    guard (pastePress event true && !field.text.composing)
    let [.read ticket] := routed.clips | none
    let p : Route.Pasting := ⟨ticket,field.owner⟩
    guard (routed.state.pasting == some p && ctx.permits (.field p))
    s.offer ctx now deadline (.field p)
  | none =>
    let some recipient := s.recipient | none
    guard (decide (ctx.target = recipient.target) && pastePress event false &&
      routed.clips.isEmpty && ctx.permits (.application recipient.id))
    s.offer ctx now deadline (.application recipient)

/-- Route once and bind the actual validated event and recipient.
A composing field that emits no ticket cannot fall through to an app
read. If the slot is occupied, no competing grant is produced. -/
def State.native (s : State μ lim) (ctx : Context) (cfg : Route.Config μ lim α)
    (before : Route.State μ lim α) (raw : RawEvent) :
    Route.Output μ lim α × Option (State μ lim × Candidate) :=
  let out := Route.native cfg before ctx.now raw
  (out,s.read ctx before out)

/-- Bind only an accepted write. Use the original activation deadline,
including any time already spent in the runtime command queue. -/
def State.copy (s : State μ lim) (ctx : Context) (ledger : Activation.State)
    (request : Commands.Request μ ε) : Option (State μ lim × Candidate) := do
  let .privileged token (.clipboardWrite text) := request | none
  guard (ctx.policy.check .clipboardWrite).isOk
  let live := ledger.tick lim ctx.now
  let deadline ← live.deadline? lim token
  let payload ← (Clipboard.write lim live token text).toOption
  s.offer ctx live.now deadline (.write token payload)

/-- Recheck the actual destination and operation against the current
routing state. A changed field lifetime or active composition blocks paste. -/
def Context.current (ctx : Context) (route : Route.State μ lim α) : Operation → Bool
  | .application _ => route.liveField.isNone
  | .field p => route.pasting == some p && route.liveField.any fun f =>
      f.owner == p.owner && !f.text.composing
  | .write token _ => (route.activation.tick lim ctx.now).accepts lim token

/-- Grant binding only. This test performs no I/O, invokes no callback
and does not submit or consume a transfer. -/
def State.check (s : State μ lim) (ctx : Context) (route : Route.State μ lim α)
    (candidate : Candidate) : Bool :=
  match s.slot with
  | none => false
  | some g =>
    let now := max ctx.now route.activation.now
    decide (candidate = g.candidate) && decide (ctx.target = candidate.target) &&
      ctx.roster.live candidate.target.window && ctx.permits candidate.operation &&
      decide (g.issued ≤ now ∧ now ≤ g.deadline) && ctx.current route candidate.operation


variable {s next : State μ lim} {ctx : Context} {route : Route.State μ lim α}
  {c other : Candidate}

private theorem checked (yes : s.check ctx route c = true) :
    ∃ g, s.slot = some g ∧ c = g.candidate ∧ ctx.target = c.target ∧
      ctx.roster.live c.target.window = true ∧ ctx.permits c.operation = true ∧
      (g.issued ≤ max ctx.now route.activation.now ∧ max ctx.now route.activation.now ≤ g.deadline) ∧
      ctx.current route c.operation = true := by
  unfold State.check at yes
  split at yes <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨⟨⟨⟨eq,target⟩,live⟩,perm⟩,time⟩,current⟩ := yes
  exact ⟨_,by assumption,eq,target,live,perm,time,current⟩

/-- All successful checks require the current lifetime, service, class
and recipient conditions. A revoked class cannot pass the checker. -/
theorem State.check_live (yes : s.check ctx route c = true) :
    ctx.target = c.target ∧ ctx.roster.live c.target.window = true ∧
    ctx.permits c.operation = true ∧ ctx.current route c.operation = true := by
  obtain ⟨_,_,_,target,live,perm,_,current⟩ := checked yes
  exact ⟨target,live,perm,current⟩

/-- Binding is unique across contexts and samples, even when another
window has a live activation with the same serial. This is identity,
not a consumption rule. -/
theorem State.check_unique {ctx' : Context} {route' : Route.State μ lim α}
    (first : s.check ctx route c = true) (second : s.check ctx' route' other = true) :
    c = other := by
  obtain ⟨_,slot,rfl,_⟩ := checked first
  obtain ⟨_,same,rfl,_⟩ := checked second
  cases Option.some.inj (slot.symm.trans same)
  rfl

private theorem offered {issued deadline : Instant} {d : Delivery μ lim}
    (made : s.offer ctx issued deadline d = some (next,c)) :
    ctx.roster.live ctx.target.window = true ∧
    c = ⟨ctx.target,s.next,d.operation⟩ ∧
    next.slot = some ⟨ctx.target,s.next,issued,deadline,d⟩ := by
  simp [State.offer,guard] at made
  split at made <;> try contradiction
  rename_i h
  cases made
  exact ⟨h.2,rfl,rfl⟩

/-- A successful write check after issue preserves the exact request,
not merely the fact that some copy was approved. It cannot extend the
deadline, even with a more recent token in the same ledger. -/
theorem State.copy_bound {ledger : Activation.State} {request : Commands.Request μ ε}
    {later : Context} (made : s.copy ctx ledger request = some (next,c))
    (yes : next.check later route other = true) :
    other = c ∧ later.target = ctx.target ∧
    ∃ token text deadline, request = .privileged token (.clipboardWrite text) ∧
      other.operation = .write token (Utf8.encode text) ∧
      (ledger.tick lim ctx.now).deadline? lim token = some deadline ∧
      max later.now route.activation.now ≤ deadline := by
  simp only [State.copy,bind] at made
  split at made <;> try contradiction
  rename_i token text
  simp only [Option.bind_eq_some_iff] at made
  obtain ⟨_,_,deadline,live,payload,wrote,made⟩ := made
  obtain ⟨_,expected,slot⟩ := offered made
  obtain ⟨g,has,eq,target,_,_,time,_⟩ := checked yes
  cases Option.some.inj (has.symm.trans slot)
  rw [eq,expected]
  rw [eq] at target
  refine ⟨rfl,target,token,text,deadline,rfl,?_,live,time.2⟩
  cases h : Clipboard.write lim (ledger.tick lim ctx.now) token text <;> rw [h] at wrote
  · contradiction
  · cases wrote
    have bytes := payload.exact
    rw [(Clipboard.write_ok _ _ _ _ h).2] at bytes
    rw [bytes]
    rfl


private theorem offer_checked {issued deadline : Instant} {d : Delivery μ lim} {later : Context}
    (made : s.offer ctx issued deadline d = some (next,c))
    (yes : next.check later route other = true) :
    other = c ∧ later.target = ctx.target ∧ max later.now route.activation.now ≤ deadline ∧
    c.operation = d.operation := by
  obtain ⟨_,expected,slot⟩ := offered made
  obtain ⟨g,has,eq,target,_,_,time,_⟩ := checked yes
  cases Option.some.inj (has.symm.trans slot)
  rw [eq,expected]
  rw [eq] at target
  exact ⟨rfl,target,time.2,rfl⟩

/-- Host registration of the exact application callback and endpoint. -/
def State.registered (s : State μ lim) (r : Recipient μ) : Prop := s.recipient = some r

/-- A checked read identifies its actual validated paste, original expiry
and exact recipient. A field, even when composing, excludes an app read. -/
theorem State.native_bound {cfg : Route.Config μ lim α} {raw : RawEvent}
    {out : Route.Output μ lim α} {later : Context} {before : Route.State μ lim α}
    (made : s.native ctx cfg before raw = (out,some (next,c)))
    (yes : next.check later route other = true) :
    other = c ∧ later.target = ctx.target ∧
    max later.now route.activation.now ≤ max ctx.now before.activation.now + lim.activationWindow ∧
    out = Route.native cfg before ctx.now raw ∧ ∃ e, out.events = [e] ∧
      ((∃ f, ∃ (p : Route.Pasting), before.liveField = some f ∧ f.text.composing = false ∧
        out.clips = [.read p.ticket] ∧ out.state.pasting = some p ∧ p.owner = f.owner ∧
        c.operation = .field p ∧ pastePress e true) ∨
      (before.liveField = none ∧ pastePress e false ∧
        out.clips = [] ∧ ∃ r, s.registered r ∧ ctx.target = r.target ∧
        c.operation = .application r.id ∧ ctx.reads = .application)) := by
  unfold State.native at made
  obtain ⟨eq,made⟩ := Prod.mk.inj made
  rw [eq] at made
  simp only [State.read,bind] at made
  repeat' split at made
  all_goals try contradiction
  all_goals simp [Option.bind_eq_some_iff,guard,Context.permits] at made

  · rename_i event events _ field live _ ticket clips
    obtain ⟨⟨press,free⟩,⟨pending,_⟩,offer⟩ := made
    obtain ⟨same,target,time,op⟩ := offer_checked offer yes
    exact ⟨same,target,time,eq.symm,event,events,.inl
      ⟨field,⟨ticket,field.owner⟩,live,free,clips,pending,rfl,op,press⟩⟩
  · rename_i event events _ live _ recipient registered
    obtain ⟨⟨address,press,clips,mode,_⟩,offer⟩ := made
    obtain ⟨same,target,time,op⟩ := offer_checked offer yes
    exact ⟨same,target,time,eq.symm,event,events,.inr
      ⟨live,press,clips,recipient,registered,address,op,mode⟩⟩


/-- Position zero is reserved. Positive positions name the next permitted
continuation of an already submitted transfer. -/
def State.position (s : State μ lim) (serial : Nat) : Option Nat := do
  let g ← s.slot
  guard (g.serial == serial)
  return s.cursor

private def State.clear (s : State μ lim) : State μ lim := {s with slot := none,cursor := 0}

/-- Refusal or terminal cleanup is specific to one transfer. Late answers
cannot clear the next grant, even for an identical request. -/
def State.refuse (s : State μ lim) (serial : Nat) : State μ lim :=
  if (s.position serial).isSome then s.clear else s

/-- Recheck at a clock, publication, permission change or window close.
Use the current context and route of the slot owner. Losing authority
while waiting also suppresses later completion. -/
def State.refresh (s : State μ lim) (ctx : Context) (route : Route.State μ lim α) : State μ lim :=
  match s.slot with
  | none => s
  | some g => if s.check ctx route g.candidate then s else s.clear

/-- The host reports whether the transport can immediately accept the
initial transfer, or requests the next step of an existing transport. -/
inductive Attempt where
  | start (ready : Bool)
  | resume (index : Nat)
  deriving DecidableEq

/-- Only submit starts I/O. Continue names an already installed transport
and one position. No other outcome carries a payload or a callback. -/
inductive Action where
  | submit (request : Candidate)
  | «continue» (serial index : Nat)
  | stalled
  | retired
  | ignored
  deriving DecidableEq

/-- The ready branch is the atomic first handoff. An adapter that must
wait uses start false and retries with a fresh context at acceptance.
Once consumed, the grant can only advance its existing transport. -/
def State.handoff (s : State μ lim) (ctx : Context) (route : Route.State μ lim α)
    (c : Candidate) (a : Attempt) : State μ lim × Action :=
  match s.slot with
  | none => (s,.ignored)
  | some g =>
    if c ≠ g.candidate then (s,.ignored)
    else if !s.check ctx route c then (s.clear,.retired)
    else match a with
    | .start ready =>
      if s.cursor ≠ 0 then (s,.ignored)
      else if ready then ({s with cursor := 1},.submit c)
      else (s,.stalled)
    | .resume index =>
      if 0 < index ∧ s.cursor = index then
        ({s with cursor := index+1},.continue c.serial index)
      else (s,.ignored)

variable {serial index : Nat} {a : Attempt}

/-- A stale refusal preserves the entire host state. -/
theorem State.stale (absent : s.position serial = none) : s.refuse serial = s := by
  simp [State.refuse,absent]

/-- A terminal event for the current ID leaves no authority. -/
theorem State.retired (present : s.position serial = some index) (other : Candidate) :
    (s.refuse serial).check ctx route other = false ∧
    (s.refuse serial).position other.serial = none := by
  simp only [State.refuse,present]
  exact ⟨rfl,rfl⟩


/-- Exact identity in the host slot, independently of current permission. -/
def State.holds (s : State μ lim) (c : Candidate) : Prop :=
  ∃ g, s.slot = some g ∧ c = g.candidate

/-- Rechecking on a close, expiry or revocation clears the matching grant. -/
theorem State.refresh_denied (held : s.holds c) (denied : s.check ctx route c = false) :
    (s.refresh ctx route).position c.serial = none ∧
    s.handoff ctx route c a = (s.refresh ctx route,.retired) := by
  obtain ⟨_,slot,rfl⟩ := held
  simp [State.refresh,State.handoff,slot,denied,State.clear,State.position]

private theorem position_of {g : Grant μ lim} (slot : s.slot = some g) :
    s.position g.candidate.serial = some s.cursor := by
  simp [State.position,slot,Grant.candidate,guard]

/-- A stall changes nothing. Successful submission rechecks the exact
operation at this turn and irreversibly leaves the reserved position. -/
theorem State.submitted (ok : s.handoff ctx route c a = (next,.submit other)) :
    other = c ∧ a = .start true ∧ s.check ctx route c = true ∧
    s.position c.serial = some 0 ∧ next.position c.serial = some 1 ∧
    next.holds c := by
  unfold State.handoff at ok
  repeat' split at ok
  all_goals cases ok
  rename_i g slot same live _ ready zero accepted
  simp at same live zero
  subst c
  exact ⟨rfl,by rw [accepted],live,(position_of slot).trans (by rw [zero]),
    position_of (s := {s with cursor := 1}) slot,⟨_,slot,rfl⟩⟩

/-- A retry under pressure keeps the exact reservation and deadline. -/
theorem State.stalled (ok : s.handoff ctx route c a = (next,.stalled)) :
    next = s ∧ a = .start false ∧ s.check ctx route c = true ∧ s.position c.serial = some 0 := by
  unfold State.handoff at ok
  repeat' split at ok
  all_goals cases ok
  rename_i g slot same live _ ready zero blocked
  simp at same live zero blocked
  subst c
  exact ⟨rfl,by rw [blocked],live,(position_of slot).trans (by rw [zero])⟩

/-- A continuation references the previously consumed request and exactly
its next unused positive index. Replaying that index cannot advance it. -/
theorem State.continued (ok : s.handoff ctx route c a = (next,.continue serial index)) :
    serial = c.serial ∧ a = .resume index ∧ 0 < index ∧ s.check ctx route c = true ∧
    s.position serial = some index ∧ next.position serial = some (index+1) ∧ next.holds c := by
  unfold State.handoff at ok
  repeat' split at ok
  all_goals cases ok
  rename_i g slot same live _ valid
  simp at same live
  subst c
  exact ⟨rfl,rfl,valid.1,live,(position_of slot).trans (by rw [valid.2]),
    position_of (s := {s with cursor := index+1}) slot,⟨_,slot,rfl⟩⟩


/-- A failed reservation leaves the original state intact. -/
def State.after (s : State μ lim) (result : Option (State μ lim × Candidate)) : State μ lim :=
  match result with
  | none => s
  | some (t,_) => t

/-- Chronological proof trace. Only actual first submissions enter this
list. It is not a runtime log of clipboard contents. -/
def Action.record (log : List Candidate) : Action → List Candidate
  | .submit c => log ++ [c]
  | _ => log

/-- All prefixes of the host protocol, including unsuccessful attempts.
Refusal doubles as the cleanup transition for terminal replies. -/
inductive Run (μ : Type) (lim : Limits) : State μ lim → List Candidate → Prop where
  | initial (recipient : Option (Recipient μ)) : Run μ lim (.initial recipient) []
  | native {s log} {α : Type} (prior : Run μ lim s log)
      (ctx : Context) (cfg : Route.Config μ lim α) (before : Route.State μ lim α) (raw : RawEvent) :
      Run μ lim (s.after (s.native ctx cfg before raw).2) log
  | copy {s log} {ε : Type} (prior : Run μ lim s log)
      (ctx : Context) (ledger : Activation.State) (r : Commands.Request μ ε) :
      Run μ lim (s.after (s.copy ctx ledger r)) log
  | refuse {s log} (prior : Run μ lim s log) (serial : Nat) :
      Run μ lim (s.refuse serial) log
  | refresh {s log} {α : Type} (prior : Run μ lim s log)
      (ctx : Context) (route : Route.State μ lim α) :
      Run μ lim (s.refresh ctx route) log
  | handoff {s log next out} {α : Type} (prior : Run μ lim s log)
      {ctx : Context} {route : Route.State μ lim α} {c a}
      (step : s.handoff ctx route c a = (next,out)) :
      Run μ lim next (out.record log)

variable {log : List Candidate}

private structure Ordered (s : State μ lim) (log : List Candidate) : Prop where
  increasing : log.Pairwise (fun x y => x.serial < y.serial)
  fresh : ∀ x ∈ log, x.serial < s.next
  active : ∀ g, s.slot = some g → g.serial + 1 = s.next ∧
    ((s.cursor = 0 ∧ ∀ x ∈ log, x.serial < g.serial) ∨
     (0 < s.cursor ∧ g.candidate ∈ log))

private theorem Ordered.clear (h : Ordered s log) : Ordered s.clear log :=
  ⟨h.increasing,h.fresh,by intro g slot; contradiction⟩

private theorem Ordered.offer (h : Ordered s log) {issued deadline : Instant} {d : Delivery μ lim}
    (made : s.offer ctx issued deadline d = some (next,c)) :
    Ordered next log ∧ next.holds c ∧ next.position c.serial = some 0 := by
  simp [State.offer,guard] at made
  split at made <;> try contradiction
  cases made
  exact ⟨⟨h.increasing,fun x mem => Nat.lt_succ_of_lt (h.fresh x mem),by
    intro g slot
    cases slot
    exact ⟨rfl,.inl ⟨rfl,h.fresh⟩⟩⟩,⟨_,rfl,rfl⟩,by
      simp [State.position,guard,Grant.candidate]⟩


private theorem Ordered.native (h : Ordered s log) {cfg : Route.Config μ lim α}
    {before : Route.State μ lim α} {raw : RawEvent}
    (made : (s.native ctx cfg before raw).2 = some (next,c)) :
    Ordered next log ∧ next.holds c ∧ next.position c.serial = some 0 := by
  simp only [State.native,State.read,bind] at made
  repeat' split at made
  all_goals try contradiction
  all_goals simp [Option.bind_eq_some_iff,guard] at made
  · exact h.offer made.2.2
  · exact h.offer made.2

private theorem Ordered.copy (h : Ordered s log) {ledger : Activation.State}
    {request : Commands.Request μ ε} (made : s.copy ctx ledger request = some (next,c)) :
    Ordered next log ∧ next.holds c ∧ next.position c.serial = some 0 := by
  simp only [State.copy,bind] at made
  split at made <;> try contradiction
  simp only [Option.bind_eq_some_iff] at made
  obtain ⟨_,_,_,_,_,_,offer⟩ := made
  exact h.offer offer

private theorem Ordered.submit (h : Ordered s log) {g : Grant μ lim}
    (slot : s.slot = some g) (zero : s.cursor = 0) :
    Ordered {s with cursor := 1} (log ++ [g.candidate]) := by
  obtain ⟨bound,active⟩ := h.active g slot
  have older : ∀ x ∈ log, x.serial < g.serial := by
    rcases active with a | ⟨pos,_⟩
    · exact a.2
    · omega
  constructor
  · rw [List.pairwise_append]
    exact ⟨h.increasing,by simp,by simpa [Grant.candidate] using older⟩
  · intro x mem
    rcases List.mem_append.mp mem with mem | mem
    · exact h.fresh x mem
    · obtain rfl := List.mem_singleton.mp mem
      change g.serial < s.next
      omega
  · intro g' eq
    cases Option.some.inj (slot.symm.trans eq)
    exact ⟨bound,.inr ⟨Nat.succ_pos _,by simp⟩⟩

private theorem Ordered.resume (h : Ordered s log) (valid : 0 < index ∧ s.cursor = index) :
    Ordered {s with cursor := index+1} log := by
  refine ⟨h.increasing,h.fresh,?_⟩
  intro g slot
  obtain ⟨bound,active⟩ := h.active g slot
  rcases active with ⟨zero,_⟩ | ⟨_,mem⟩
  · omega
  exact ⟨bound,.inr ⟨Nat.succ_pos _,mem⟩⟩

private theorem Ordered.handoff (h : Ordered s log) {out : Action}
    (step : s.handoff ctx route c a = (next,out)) : Ordered next (out.record log) := by
  unfold State.handoff at step
  repeat' split at step
  all_goals cases step
  all_goals first | exact h | exact h.clear | skip
  · rename_i g slot same live _ ready zero accepted
    simp at same zero
    subst c
    exact h.submit slot zero
  · rename_i valid
    exact h.resume valid


private theorem Run.ordered (r : Run μ lim s log) : Ordered s log := by
  induction r with
  | initial => exact ⟨by simp,by simp,by intro g slot; contradiction⟩
  | native prior ctx cfg before raw ih =>
    unfold State.after
    split
    · exact ih
    · exact (ih.native (by assumption)).1
  | copy prior ctx ledger request ih =>
    unfold State.after
    split
    · exact ih
    · exact (ih.copy (by assumption)).1
  | refuse prior serial ih =>
    unfold State.refuse
    split
    · exact ih.clear
    · exact ih
  | refresh prior ctx route ih =>
    unfold State.refresh
    repeat' split
    all_goals first | exact ih | exact ih.clear
  | handoff prior step ih => exact ih.handoff step


/-- A successful routed read reserves exactly the returned grant. -/
theorem Run.native_reserved (r : Run μ lim s log) {cfg : Route.Config μ lim α}
    {before : Route.State μ lim α} {raw : RawEvent}
    (made : (s.native ctx cfg before raw).2 = some (next,c)) :
    next.holds c ∧ next.position c.serial = some 0 :=
  (r.ordered.native made).2

/-- A successful write reserves exactly the returned grant. -/
theorem Run.copy_reserved (r : Run μ lim s log) {ledger : Activation.State}
    {request : Commands.Request μ ε} (made : s.copy ctx ledger request = some (next,c)) :
    next.holds c ∧ next.position c.serial = some 0 :=
  (r.ordered.copy made).2

/-- First submissions have strictly increasing serials, even across
refusal, cancellation, window turnover and failed retries. -/
theorem Run.increasing (r : Run μ lim s log) :
    log.Pairwise (fun x y => x.serial < y.serial) := r.ordered.increasing

/-- At most one first submission per transfer ID, across all channels,
endpoints, window generations and operation kinds in this session. -/
theorem Run.submitted_once (r : Run μ lim s log) :
    (log.map Candidate.serial).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact r.increasing.imp fun lt => Nat.ne_of_lt lt

/-- A consumed live grant identifies the exact earlier submission,
including its payload and destination. -/
theorem Run.consumed (r : Run μ lim s log) (held : s.holds c)
    (pos : s.position c.serial = some index) (positive : 0 < index) : c ∈ log := by
  obtain ⟨g,slot,rfl⟩ := held
  have cursor := Option.some.inj ((position_of slot).symm.trans pos)
  rcases (r.ordered.active g slot).2 with ⟨zero,_⟩ | ⟨_,mem⟩
  · omega
  · exact mem

/-- Every continuation advances the exact previously submitted request. -/
theorem Run.continuation (r : Run μ lim s log)
    (step : s.handoff ctx route c a = (next,.continue serial index)) : c ∈ log := by
  obtain ⟨rfl,_,_,ok,pos,_,_⟩ := State.continued step
  obtain ⟨g,slot,eq,_⟩ := checked ok
  exact r.consumed ⟨g,slot,eq⟩ pos (by assumption)


/-- A checked candidate is the exact reservation, regardless of whether
its transfer has already started. -/
theorem State.checked_holds (ok : s.check ctx route c = true) : s.holds c := by
  obtain ⟨g,slot,eq,_⟩ := checked ok
  exact ⟨g,slot,eq⟩

/-- An unknown transfer, substituted operation or changed payload cannot
advance, clear or replace the existing slot. -/
theorem State.mismatch (unknown : ¬s.holds c) : s.handoff ctx route c a = (s,.ignored) := by
  unfold State.handoff
  split
  · rfl
  · rename_i g slot
    exact ite_eq_left (fun eq => unknown ⟨g,slot,eq⟩)

/-- While authority remains current, repeating start on an already
submitted transfer cannot affect the running transport. Revocation
instead follows refresh_denied and terminates the slot. -/
theorem State.duplicate (ok : s.check ctx route c = true)
    (pos : s.position c.serial = some index) (positive : 0 < index) (ready : Bool) :
    s.handoff ctx route c (.start ready) = (s,.ignored) := by
  obtain ⟨g,slot,rfl⟩ := checked_holds ok
  have cursor := Option.some.inj ((position_of slot).symm.trans pos)
  have consumed : s.cursor ≠ 0 := by omega
  simp [State.handoff,slot,ok,consumed]

end LeanGtk.Clipboard.Permissions
