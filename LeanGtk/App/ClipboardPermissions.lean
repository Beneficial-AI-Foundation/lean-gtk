import LeanGtk.App.Runtime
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

private def BoundRecipient (s : State μ lim) (target : Target) : Delivery μ lim → Prop
  | .application r => s.registered r ∧ target = r.target
  | _ => True

private structure Ordered (s : State μ lim) (log : List Candidate) : Prop where
  increasing : log.Pairwise (fun x y => x.serial < y.serial)
  fresh : ∀ x ∈ log, x.serial < s.next
  active : ∀ g, s.slot = some g → g.serial + 1 = s.next ∧
    ((s.cursor = 0 ∧ ∀ x ∈ log, x.serial < g.serial) ∨
     (0 < s.cursor ∧ g.candidate ∈ log))
  callback : ∀ g, s.slot = some g → BoundRecipient s g.target g.delivery

private theorem Ordered.clear (h : Ordered s log) : Ordered s.clear log :=
  ⟨h.increasing,h.fresh,by intro g slot; contradiction,by intro g slot; contradiction⟩

private theorem Ordered.offer (h : Ordered s log) {issued deadline : Instant} {d : Delivery μ lim}
    (made : s.offer ctx issued deadline d = some (next,c)) (bound : BoundRecipient s ctx.target d) :
    Ordered next log ∧ next.holds c ∧ next.position c.serial = some 0 := by
  simp [State.offer,guard] at made
  split at made <;> try contradiction
  cases made
  exact ⟨⟨h.increasing,fun x mem => Nat.lt_succ_of_lt (h.fresh x mem),by
    intro g slot
    cases slot
    exact ⟨rfl,.inl ⟨rfl,h.fresh⟩⟩,by
    intro g slot
    cases slot
    cases d <;> exact bound⟩,⟨_,rfl,rfl⟩,by
      simp [State.position,guard,Grant.candidate]⟩


private theorem Ordered.native (h : Ordered s log) {cfg : Route.Config μ lim α}
    {before : Route.State μ lim α} {raw : RawEvent}
    (made : (s.native ctx cfg before raw).2 = some (next,c)) :
    Ordered next log ∧ next.holds c ∧ next.position c.serial = some 0 := by
  simp only [State.native,State.read,bind] at made
  repeat' split at made
  all_goals try contradiction
  all_goals simp [Option.bind_eq_some_iff,guard] at made
  · exact h.offer made.2.2 trivial
  · exact h.offer made.2 (by unfold BoundRecipient State.registered; exact ⟨by assumption,made.1.1⟩)

private theorem Ordered.copy (h : Ordered s log) {ledger : Activation.State}
    {request : Commands.Request μ ε} (made : s.copy ctx ledger request = some (next,c)) :
    Ordered next log ∧ next.holds c ∧ next.position c.serial = some 0 := by
  simp only [State.copy,bind] at made
  split at made <;> try contradiction
  simp only [Option.bind_eq_some_iff] at made
  obtain ⟨_,_,_,_,_,_,offer⟩ := made
  exact h.offer offer trivial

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
  · intro g slot
    have found := h.callback g slot
    cases d : g.delivery <;> rw [d] at found <;> exact found

private theorem Ordered.resume (h : Ordered s log) (valid : 0 < index ∧ s.cursor = index) :
    Ordered {s with cursor := index+1} log := by
  refine ⟨h.increasing,h.fresh,?_,?_⟩
  case refine_2 =>
    intro g slot
    have found := h.callback g slot
    cases d : g.delivery <;> rw [d] at found <;> exact found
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
  | initial => exact ⟨by simp,by simp,by intro g slot; contradiction,by intro g slot; contradiction⟩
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


/-- A transport reports bytes, a write acknowledgement or a failure.
Error text and peer-supplied callbacks never enter this interface. -/
inductive Terminal where
  | received (bytes : ByteArray)
  | written
  | failed

/-- Only the host sees the result. A checked field payload goes to the
ticketed input path, never to the application clipboard callback. -/
inductive Completion (μ : Type) (lim : Limits) where
  | ignored
  | refused
  | message (value : μ)
  | paste (ticket : Route.Pasting) (payload : Payload lim)
  | written

private def Delivery.answer (d : Delivery μ lim) : Terminal → Completion μ lim
  | .failed => .refused
  | .written => match d with
    | .write .. => .written
    | _ => .refused
  | .received bytes => match d with
    | .write .. => .refused
    | .application recipient => match Clipboard.decode lim bytes with
      | .ok p => .message (recipient.receive p.text)
      | .error _ => .refused
    | .field ticket => match Clipboard.decode lim bytes with
      | .ok p => .paste ticket p
      | .error _ => .refused

private def State.answer (s : State μ lim) (ctx : Context) (route : Route.State μ lim α)
    (serial : Nat) (terminal : Terminal) : Completion μ lim :=
  match s.slot with
  | none => .ignored
  | some g =>
    if g.serial ≠ serial then .ignored
    else if 0 < s.cursor ∧ s.check ctx route g.candidate then g.delivery.answer terminal
    else .refused

/-- Consume a terminal event. Any event for this ID retires the slot,
even before first submission, on malformed data or after revocation.
A stale ID has no effect. Only a currently authorized, submitted transfer
can deliver a message, field input or write acknowledgement. -/
def State.complete (s : State μ lim) (ctx : Context) (route : Route.State μ lim α)
    (serial : Nat) (terminal : Terminal) : State μ lim × Completion μ lim :=
  (s.refuse serial,s.answer ctx route serial terminal)

variable {terminal : Terminal} {answer : Completion μ lim}

/-- Completion is a cleanup transition in the original protocol history.
It never changes the list of submissions. -/
theorem Run.complete (run : Run μ lim s log)
    (done : s.complete ctx route serial terminal = (next,answer)) : Run μ lim next log := by
  cases done
  exact run.refuse serial

/-- No stale reply, including a late refusal, can affect the new slot. -/
theorem State.complete_stale (absent : s.position serial = none) :
    s.complete ctx route serial terminal = (s,.ignored) := by
  rw [State.complete,State.stale absent]
  unfold State.answer
  split
  · rfl
  · rename_i g slot
    have ne : g.serial ≠ serial := by
      intro eq
      subst serial
      have pos : s.position g.serial = some s.cursor := position_of slot
      rw [absent] at pos; contradiction
    rw [ite_eq_left ne]

/-- All matching terminal events erase the whole slot, regardless of
the delivery outcome. In particular a duplicate reply is ignored. -/
theorem State.complete_clears (present : s.position serial = some index)
    (done : s.complete ctx route serial terminal = (next,answer))
    (id : Nat) (later : Context) (now : Route.State μ lim α) (again : Terminal) :
    next.position id = none ∧ next.complete later now id again = (next,.ignored) := by
  cases done
  have gone : (s.refuse serial).position id = none := by
    simp only [State.refuse,present]
    rfl
  exact ⟨gone,State.complete_stale gone⟩


/-- Suppress the answer for an unsubmitted or no longer eligible grant,
even when the peer returns perfectly valid bytes. -/
theorem State.complete_denied (bound : s.holds c)
    (no : s.position c.serial = some 0 ∨ s.check ctx route c = false) :
    s.complete ctx route c.serial terminal = (s.refuse c.serial,.refused) := by
  obtain ⟨g,slot,rfl⟩ := bound
  rcases no with reserved | denied
  · have zero := Option.some.inj ((position_of slot).symm.trans reserved)
    simp [State.complete,State.answer,slot,zero,Grant.candidate]
  · simp only [State.complete,State.answer,slot,denied]
    simp [Grant.candidate]

/-- A failed transport, malformed text or an oversized answer yields no
message, field input, diagnostic text or write acknowledgement. -/
theorem State.complete_failed
    (no : terminal = .failed ∨
      ∃ bytes err, terminal = .received bytes ∧ Clipboard.decode lim bytes = .error err) :
    (s.complete ctx route serial terminal).2 = .ignored ∨
    (s.complete ctx route serial terminal).2 = .refused := by
  unfold State.complete
  dsimp only
  unfold State.answer
  repeat' split
  all_goals first | exact .inl rfl | exact .inr rfl | skip
  rename_i g slot same live
  right
  rcases no with rfl | ⟨bytes,err,rfl,bad⟩
  · rfl
  · cases g.delivery <;> simp [Delivery.answer,bad]

private theorem answer_ok (done : s.complete ctx route serial terminal = (next,answer))
    (delivered : answer ≠ .ignored) (permitted : answer ≠ .refused) :
    ∃ g, s.slot = some g ∧ g.serial = serial ∧ 0 < s.cursor ∧
      s.check ctx route g.candidate = true ∧ g.delivery.answer terminal = answer := by
  have eq : s.answer ctx route serial terminal = answer := (Prod.mk.inj done).2
  unfold State.answer at eq
  repeat' split at eq
  all_goals first | exact absurd eq.symm delivered | exact absurd eq.symm permitted | skip
  rename_i g slot same ready
  exact ⟨g,slot,by simpa using same,ready.1,ready.2,eq⟩

/-- A successful callback or field output is associated with a unique
submission in the initialized history and a live, rechecked request. -/
theorem Run.completed (run : Run μ lim s log)
    (done : s.complete ctx route serial terminal = (next,answer))
    (delivered : answer ≠ .ignored) (permitted : answer ≠ .refused) :
    ∃ c ∈ log, c.serial = serial ∧ s.check ctx route c = true ∧
      ∀ d ∈ log, d.serial = serial → d = c := by
  obtain ⟨g,slot,same,pos,check,_⟩ := answer_ok done delivered permitted
  have mem := run.consumed ⟨g,slot,rfl⟩ (position_of slot) pos
  refine ⟨g.candidate,mem,same,check,?_⟩
  intro d member id
  obtain ⟨i,hi,di⟩ := List.mem_iff_getElem.mp member
  obtain ⟨j,hj,gj⟩ := List.mem_iff_getElem.mp mem
  have heq : (log.map Candidate.serial)[i]'(by simpa using hi) =
      (log.map Candidate.serial)[j]'(by simpa using hj) := by
    simp only [List.getElem_map,di,gj,id,Grant.candidate,same]
  cases run.submitted_once.getElem_inj.mp heq
  exact di.symm.trans gj

/-- Only validated bytes reach the callback registered by the host,
with its exact target and recipient ID and no focused live field. -/
theorem Run.message (run : Run μ lim s log) {msg : μ}
    (done : s.complete ctx route serial terminal = (next,.message msg)) :
    ∃ r bytes payload, s.registered r ∧ ctx.target = r.target ∧
      terminal = .received bytes ∧ Clipboard.decode lim bytes = .ok payload ∧
      Utf8.encode payload.text = bytes ∧ msg = r.receive payload.text ∧
      route.liveField = none ∧ ctx.reads = .application ∧
      (ctx.policy.check .clipboardRead).isOk = true ∧
      ctx.roster.live ctx.target.window = true ∧
      (⟨ctx.target,serial,.application r.id⟩ : Candidate) ∈ log := by
  obtain ⟨g,slot,rfl,pos,check,answer⟩ := answer_ok done (by nofun) (by nofun)
  have registered := run.ordered.callback g slot
  have member := run.consumed ⟨g,slot,rfl⟩ (position_of slot) pos
  obtain ⟨target,live,perm,current⟩ := State.check_live check
  unfold Delivery.answer at answer
  repeat' split at answer
  all_goals try contradiction
  cases answer
  rename_i bytes _ r address _ p decoded
  rw [address] at registered
  simp [Grant.candidate,address,Delivery.operation,Context.current,Context.permits] at member current perm
  refine ⟨r,bytes,p,registered.1,target.trans registered.2,rfl,decoded,
    p.exact.trans (decode_bytes _ _ decoded),rfl,current,perm.1,perm.2,?_,?_⟩
  · rw [target]; exact live
  · rw [target]; exact member

/-- Field reads can only deliver a verified payload to the very same
current ticket, focused owner and noncomposing editor. -/
theorem Run.paste (run : Run μ lim s log) {ticket : Route.Pasting} {payload : Payload lim}
    (done : s.complete ctx route serial terminal = (next,.paste ticket payload)) :
    terminal = .received payload.bytes ∧ Clipboard.decode lim payload.bytes = .ok payload ∧
    ctx.roster.live ctx.target.window = true ∧ ctx.reads ≠ .deny ∧
    (ctx.policy.check .fieldPaste).isOk = true ∧
    (⟨ctx.target,serial,.field ticket⟩ : Candidate) ∈ log ∧
    route.pasting = some ticket ∧ ∃ f, route.liveField = some f ∧
      f.owner = ticket.owner ∧ f.text.composing = false := by
  obtain ⟨g,slot,rfl,pos,check,answer⟩ := answer_ok done (by nofun) (by nofun)
  have member := run.consumed ⟨g,slot,rfl⟩ (position_of slot) pos
  obtain ⟨target,live,perm,current⟩ := State.check_live check
  unfold Delivery.answer at answer
  repeat' split at answer
  all_goals try contradiction
  cases answer
  rename_i bytes _ _ address decoded
  have same := decode_bytes _ _ decoded
  simp [Grant.candidate,address,Delivery.operation,Context.current,Context.permits] at member current perm
  rw [target]
  refine ⟨by rw [same],by rw [same]; exact decoded,live,perm.1,perm.2,member,current.1,?_⟩
  cases field : route.liveField with
  | none => simp [field] at current
  | some f => exact ⟨f,rfl,by simpa [field] using current.2⟩


/-- Write acknowledgement requires a current checked write. It cannot be
obtained by sending bytes on the write channel or by completing a read. -/
theorem Run.written (run : Run μ lim s log)
    (done : s.complete ctx route serial terminal = (next,.written)) :
    terminal = .written ∧ ∃ token bytes,
      (⟨ctx.target,serial,.write token bytes⟩ : Candidate) ∈ log ∧
      ctx.roster.live ctx.target.window = true ∧ (ctx.policy.check .clipboardWrite).isOk = true ∧
      (route.activation.tick lim ctx.now).accepts lim token = true := by
  obtain ⟨g,slot,rfl,pos,check,answer⟩ := answer_ok done (by nofun) (by nofun)
  have member := run.consumed ⟨g,slot,rfl⟩ (position_of slot) pos
  obtain ⟨target,live,perm,current⟩ := State.check_live check
  unfold Delivery.answer at answer
  repeat' split at answer
  all_goals try contradiction
  rename_i d token payload address
  simp only [Grant.candidate,address,Delivery.operation,Context.current,Context.permits]
    at member current perm
  rw [target]
  exact ⟨rfl,token,payload.bytes,member,live,perm,current⟩


/-- An observed delivery must come from a submitted position. This
interface allows adapters to compose the recheck with the clearing law
without inspecting the private slot or assuming a live reader. -/
theorem State.complete_submitted
    (done : s.complete ctx route serial terminal = (next,answer))
    (delivered : answer ≠ .ignored) (permitted : answer ≠ .refused) :
    ∃ c index, c.serial = serial ∧ s.position serial = some (index+1) ∧
      s.check ctx route c = true ∧ next.position serial = none := by
  obtain ⟨g,slot,rfl,pos,check,_⟩ := answer_ok done delivered permitted
  have present : s.position g.serial = some s.cursor := position_of slot
  have gone := (State.complete_clears present done g.serial ctx route terminal).1
  refine ⟨g.candidate,s.cursor - 1,rfl,?_,check,gone⟩
  rw [present,Nat.sub_add_cancel pos]


/-! ## Runtime and receipt adapters -/

variable {σ ρ : Type} {rt : Runtime.State σ μ lim} {p : Program σ μ ε ρ} {raw : RawEvent}

/-- Use the installed clock for the event that created a grant. A host
waiting to submit or complete uses a fresh sample at those boundaries. -/
def Context.input (ctx : Context) (rt : Runtime.State σ μ lim) : Context :=
  {ctx with now := rt.dispatchHost.clock.now}

/-- One real input. Derive the reservation from the actual host output
after drag arming, subscriptions and validation. The output still contains
the ordinary emissions, any outstanding retry suffix and the field clips. -/
def State.receiveNative (s : State μ lim) (ctx : Context) (p : Program σ μ ε ρ)
    (rt : Runtime.State σ μ lim) (raw : RawEvent) :
    Host.Output μ lim × Option (State μ lim × Candidate) :=
  let incoming := Runtime.receiveInput p rt (.native raw)
  let grant := s.read (ctx.input rt) rt.dispatchHost.route
    {state := incoming.state.route,events := incoming.events,clips := incoming.clips}
  (incoming,grant)

/-- The ordinary runtime outcome and the checked grant coincide with the
two existing paths. No second dispatch is required by the adapter. -/
theorem State.receiveNative_exact (s : State μ lim) (ctx : Context) (p : Program σ μ ε ρ)
    (rt : Runtime.State σ μ lim) (raw : RawEvent) :
    let host := s.receiveNative ctx p rt raw
    let routed := s.native (ctx.input rt) (Host.routing rt.cfg.host rt.subscriptions)
      rt.dispatchHost.route raw
    host.1 = Runtime.receiveInput p rt (.native raw) ∧ host.2 = routed.2 ∧
    host.1.state.route = routed.1.state ∧ host.1.events = routed.1.events ∧
    host.1.clips = routed.1.clips := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- An input followed by a failed or successful reservation extends the
initialized protocol history with the actual route operation. -/
theorem Run.receiveNative (run : Run μ lim s log) (ctx : Context) (p : Program σ μ ε ρ)
    (rt : Runtime.State σ μ lim) (raw : RawEvent) :
    Run μ lim (s.after (s.receiveNative ctx p rt raw).2) log :=
  run.native (ctx.input rt) (Host.routing rt.cfg.host rt.subscriptions) rt.dispatchHost.route raw

/-- The actual program step using the scoped native input, sharing its
one dispatch with both update and publication. -/
def State.stepNative (s : State μ lim) (ctx : Context) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (rt : Runtime.State σ μ lim) (raw : RawEvent)
    (commands : List (Cmd μ ε) := []) :
    (Runtime.State σ μ lim × HostOutput μ ε) × Option (State μ lim × Candidate) :=
  let (incoming,reservation) := s.receiveNative ctx p rt raw
  let w := Runtime.update mode p rt incoming commands (.native raw)
  (Runtime.finish incoming w (Runtime.publish mode p incoming w),reservation)

/-- The complete state and transcript are unchanged by observing a native
reservation, including commands blocked before the synthetic field receipt. -/
theorem State.stepNative_exact (s : State μ lim) (ctx : Context) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (rt : Runtime.State σ μ lim) (raw : RawEvent)
    (commands : List (Cmd μ ε)) :
    s.stepNative ctx mode p rt raw commands =
      (Runtime.stepWith mode p rt (.native raw) commands,(s.receiveNative ctx p rt raw).2) := rfl


/-- The host has no reservation or running transfer. -/
def State.free (s : State μ lim) : Prop := s.slot = none

/-- A genuine field paste with a free slot reserves the actual next
ticket and increments the field counter. This includes a repeated key
after the previous request closed. -/
theorem State.receiveField {key : KeyEvent} {f : Route.LiveField μ lim}
    (host : s.free) (live : rt.dispatchHost.route.liveField = some f)
    (chord : Route.fieldChord key = some .paste) (settled : f.text.composing = false)
    (ready : key.repeat = false ∨ rt.dispatchHost.route.pasting = none)
    (window : ctx.roster.live ctx.target.window = true)
    (allow : ctx.reads ≠ .deny) (permission : (ctx.policy.check .fieldPaste).isOk = true)
    (p : Program σ μ ε ρ) :
    let incoming := s.receiveNative ctx p rt (.key key)
    let ticket : Route.Pasting := ⟨rt.dispatchHost.route.tickets,f.owner⟩
    incoming.1.reads = [ticket.ticket] ∧
    incoming.1.state.route.pasting = some ticket ∧
    incoming.1.state.route.tickets = ticket.ticket + 1 ∧
    ∃ t c, incoming.2 = some (t,c) ∧ c.operation = .field ticket ∧
      t.position c.serial = some 0 := by
  unfold State.free at host
  obtain ⟨_,grant,state,_,clips⟩ := s.receiveNative_exact ctx p rt (.key key)
  dsimp only
  unfold Host.Output.reads
  rw [grant,state,clips]
  simp [State.native,Context.input,Route.native_field_paste _ _ _ _ _ chord live settled ready,
    Route.unheard,Route.State.ask,State.read,live,pastePress,chord,settled,Context.permits,
    allow,permission,State.offer,guard,host,window,Grant.candidate,
    State.position,Delivery.operation]
  exact ⟨_,_,⟨rfl,rfl⟩,rfl,by simp⟩

/-- Holding paste with an outstanding ticket cannot reserve another
reader, even if the host slot became free before the field consumed it. -/
theorem State.receiveHeld {key : KeyEvent} {f : Route.LiveField μ lim}
    (live : rt.dispatchHost.route.liveField = some f)
    (chord : Route.fieldChord key = some .paste) (settled : f.text.composing = false)
    (held : key.repeat = true) (waits : rt.dispatchHost.route.pasting.isSome)
    (s : State μ lim) (ctx : Context) (p : Program σ μ ε ρ) :
    let incoming := s.receiveNative ctx p rt (.key key)
    incoming.1.reads = [] ∧ incoming.2 = none ∧
      incoming.1.state.route.pasting = rt.dispatchHost.route.pasting ∧
      incoming.1.state.route.tickets = rt.dispatchHost.route.tickets := by
  obtain ⟨_,grant,state,_,clips⟩ := s.receiveNative_exact ctx p rt (.key key)
  dsimp only
  unfold Host.Output.reads
  rw [grant,state,clips]
  simp [State.native,Route.native_field_held _ _ _ _ _ _ chord live settled held waits,
    Route.unheard,State.read,live]


/-- At the exact program step the newly routed ticket either occupies
the last synthetic receipt or waits behind the blocked command suffix. -/
theorem State.field_record {ticket : Nat} (mode : Runtime.Mode μ) (commands : List (Cmd μ ε))
    (clips : (s.receiveNative ctx p rt raw).1.reads = [ticket]) :
    let step := (s.stepNative ctx mode p rt raw commands).1
    let work := Runtime.update mode p rt (Runtime.receiveInput p rt (.native raw)) commands (.native raw)
    step.2.records = work.issued.records ++
      (if step.2.retryCommands.isEmpty then [.paste ticket] else []) ∧
    step.1.paste = if step.2.retryCommands.isEmpty then none else some ticket := by
  have eq := Runtime.step_receipts mode p rt (.native raw) commands
  have open_ : Runtime.openPaste rt (Runtime.receiveInput p rt (.native raw)) = some ticket := by
    unfold Runtime.openPaste
    change (Runtime.receiveInput p rt (.native raw)).reads = [ticket] at clips
    rw [clips]
    rfl
  dsimp only
  rw [State.stepNative_exact]
  dsimp only
  generalize Runtime.stepWith mode p rt (.native raw) commands = result at eq ⊢
  obtain ⟨next,out⟩ := result
  dsimp only at eq ⊢
  rw [eq.1,eq.2.1,eq.2.2,open_]
  split <;> exact ⟨rfl,rfl⟩

/-- Use the host's latest sample without rolling back the dispatch clock. -/
def Context.live (ctx : Context) (rt : Runtime.State σ μ lim) : Context :=
  {ctx with now := max ctx.now rt.dispatchHost.clock.now}

private def State.ticket (s : State μ lim) (ctx : Context) (route : Route.State μ lim α)
    (ticket : Nat) : Option (State μ lim × Candidate) := do
  let some g := s.slot | none
  let .field p := g.delivery | none
  guard (p.ticket == ticket && s.cursor == 0 && s.check ctx route g.candidate)
  return (s,g.candidate)

/-- Select a scoped transfer at a real receipt. Only a write can create
a grant here. A synthetic paste can release an exact reservation for
handoff. Uncredentialed app reads, denials and nonclipboard commands
never select any transfer. Host-registered app reads use the native path. -/
def State.receipt (s : State μ lim) (ctx : Context) (rt : Runtime.State σ μ lim)
    (r : Commands.Receipt μ ε) : Option (State μ lim × Candidate) :=
  match r.request with
  | .fieldPaste ticket => s.ticket (ctx.live rt) rt.dispatchHost.route ticket
  | _ => s.copy (ctx.live rt) rt.dispatchHost.route.activation r.request

/-- The unrestricted projection remains the ordinary clipboard API,
including its uncredentialed callback. -/
theorem legacy (ledger : Activation.State) (lim : Limits) (r : Commands.Request μ ε) :
    project .legacy lim ledger r = Clipboard.request lim ledger r := rfl

/-- A bare application read selects nothing even with a live native
application reservation. It cannot substitute a callback for the host's. -/
theorem State.bare (s : State μ lim) (ctx : Context) (rt : Runtime.State σ μ lim)
    (cmd : Cmd μ ε) (k : String → μ) :
    s.receipt ctx rt ⟨cmd,.clipboardRead k⟩ = none := rfl

/-- A ticket in a transcript cannot mint or switch a grant. -/
theorem State.field_receipt {cmd : Cmd μ ε} {ticket : Nat}
    (made : s.receipt ctx rt ⟨cmd,.fieldPaste ticket⟩ = some (next,c)) :
    next = s ∧ s.position c.serial = some 0 ∧
    s.check (ctx.live rt) rt.dispatchHost.route c = true ∧
    ∃ q : Route.Pasting, q.ticket = ticket ∧ c.operation = .field q := by
  simp only [State.receipt,State.ticket] at made
  repeat' split at made
  all_goals try contradiction
  rename_i g slot _ q field
  simp [guard] at made
  split at made <;> try contradiction
  rename_i valid
  obtain ⟨⟨ht,zero⟩,valid⟩ := valid
  cases made
  exact ⟨rfl,(position_of slot).trans (by rw [zero]),valid,q,ht,by simp [Grant.candidate,field,Delivery.operation]⟩


/-- Delayed tickets, denials and nonclipboard records either reuse the
existing state or do nothing. Only copy authorization can add a slot. -/
theorem Run.receipt (run : Run μ lim s log) (ctx : Context) (rt : Runtime.State σ μ lim)
    (r : Commands.Receipt μ ε) :
    Run μ lim (s.after (s.receipt ctx rt r)) log := by
  obtain ⟨cmd,request⟩ := r
  cases request with
  | fieldPaste ticket =>
    unfold State.after
    split
    · exact run
    · rename_i next c made
      rw [(State.field_receipt made).1]
      exact run
  | privileged token op =>
    exact run.copy (ctx.live rt) rt.dispatchHost.route.activation (.privileged token op : Commands.Request μ ε)
  | _ => exact run

/-- Selecting a transfer from any actual issued command requires an
approved write command. A synthetic field receipt cannot arise here. -/
theorem State.issued {activation : Activation.State} {session : Lifecycle.Session μ}
    {owner : Option Lifecycle.Owner} {before after : Commands.State μ lim}
    {r : Commands.Receipt μ ε}
    (issue : Commands.issue activation session owner before r.command = some (after,r.request))
    (made : s.receipt ctx rt r = some (next,c)) :
    ∃ token text, r.request = .privileged token (.clipboardWrite text) ∧
      r.command.execute lim activation = .ok (.privileged token (.clipboardWrite text)) ∧
      r.command.check = .ok () ∧
      s.copy (ctx.live rt) rt.dispatchHost.route.activation r.request = some (next,c) := by
  have no := Commands.issue_ticket _ _ _ _ _ _ _ issue
  have copy : s.copy (ctx.live rt) rt.dispatchHost.route.activation r.request = some (next,c) := by
    unfold State.receipt at made
    split at made
    · rename_i field
      rw [field] at no
      contradiction
    · exact made
  have kind := copy
  unfold State.copy at kind
  split at kind <;> try contradiction
  rename_i token text request
  rw [request] at issue
  exact ⟨token,text,request,Commands.issued_guard _ _ _ _ _ _ _ _ issue,
    Commands.issued_check _ _ _ _ _ _ _ _ issue,copy⟩

/-- Follow an actual output record back to a command issuance on the
runtime's live input ledger, or to the synthetic field receipt waiting
after all issued commands. The latter only selects an extant grant. -/
theorem State.step_receipt {mode : Runtime.Mode μ} {e : HostInput μ ρ}
    {commands : List (Cmd μ ε)} {r : Commands.Receipt μ ε}
    (mem : r ∈ (Runtime.stepWith mode p rt e commands).2.records)
    (made : s.receipt ctx (Runtime.stepWith mode p rt e commands).1 r = some (next,c)) :
    let input := Runtime.receiveInput p rt e
    let host := (Host.drain input.state).state
    (∃ before after : Commands.State μ lim,
      Commands.issue host.route.activation host.route.session none before r.command =
        some (after,r.request) ∧
      ∃ token text, r.request = .privileged token (.clipboardWrite text) ∧
        r.command.execute lim host.route.activation = .ok (.privileged token (.clipboardWrite text)) ∧
        r.command.check = .ok ()) ∨
    (∃ ticket, Runtime.openPaste rt input = some ticket ∧ r = .paste ticket ∧ next = s ∧
      s.position c.serial = some 0 ∧ ∃ q : Route.Pasting, q.ticket = ticket ∧ c.operation = .field q) := by
  let incoming := Runtime.receiveInput p rt e
  let w := Runtime.update mode p rt incoming commands e
  let host := (Host.drain incoming.state).state
  let batch := Snapshot.fold p rt.model (mode.application w.processed)
  rcases Runtime.step_records mode p rt e commands r mem with issued | ⟨ticket,open_,rfl⟩
  · obtain ⟨before,after,issue⟩ := (Commands.transcript host.route.activation host.route.session
      none host.commands (commands ++ (incoming.writes ++ batch.commands))).2.2.1 r issued
    obtain ⟨token,text,req,exe,check,_⟩ := State.issued issue made
    exact .inl ⟨before,after,issue,token,text,req,exe,check⟩
  · obtain ⟨same,pos,_,kind⟩ := State.field_receipt made
    exact .inr ⟨ticket,open_,rfl,same,pos,kind⟩


/-- Finish an adapter event against the exact route used by the runtime.
A checked field reply enters through the normal pasted input. A registered
callback contributes one message through the host FIFO. The adapter still
sees ignored versus refused so only a matching answer retires its slot. -/
def State.completeInput (s : State μ lim) (ctx : Context) (p : Program σ μ ε ρ)
    (rt : Runtime.State σ μ lim) (serial : Nat) (terminal : Terminal) :
    State μ lim × Completion μ lim × Option (Host.Output μ lim) :=
  let (next,result) := s.complete (ctx.live rt) rt.dispatchHost.route serial terminal
  let incoming := match result with
    | .message msg => some (Host.enqueue rt.dispatchHost [msg])
    | .paste q payload =>
      some (Runtime.receiveInput p rt (.pasted q.ticket payload.text))
    | .ignored | .refused | .written => none
  (next,result,incoming)

variable {incoming : Option (Host.Output μ lim)}

/-- The runtime adapter always uses the terminal decision and its exact
successor, including on ignored, malformed and revoked replies. -/
theorem State.completeInput_exact
    (done : s.completeInput ctx p rt serial terminal = (next,answer,incoming)) :
    s.complete (ctx.live rt) rt.dispatchHost.route serial terminal = (next,answer) ∧
    incoming = match (generalizing := false) answer with
      | .message msg => some (Host.enqueue rt.dispatchHost [msg])
      | .paste q payload => some (Runtime.receiveInput p rt (.pasted q.ticket payload.text))
      | _ => none := by
  unfold State.completeInput at done
  generalize eq : s.complete _ _ _ _ = result at done
  obtain ⟨t,out⟩ := result
  cases done
  exact ⟨rfl,by cases answer <;> rfl⟩

/-- The ordinary callback is the one installed by the host. Its only
contribution is the one pending message or its exact unaccepted suffix. -/
theorem Run.runtime_message (run : Run μ lim s log) {msg : μ}
    (done : s.completeInput ctx p rt serial terminal = (next,.message msg,incoming)) :
    ∃ r bytes payload host, s.registered r ∧ ctx.target = r.target ∧
      terminal = .received bytes ∧ Clipboard.decode lim bytes = .ok payload ∧
      msg = r.receive payload.text ∧ incoming = some host ∧
      host.state.queue.items.toList ++ host.retry =
        rt.dispatchHost.queue.items.toList ++ [{message := msg}] ∧
      host.state.route = rt.dispatchHost.route ∧ Run μ lim next log := by
  obtain ⟨completion,eq⟩ := State.completeInput_exact done
  obtain ⟨r,bytes,payload,registered,target,term,decoded,_,message,_⟩ := run.message completion
  exact ⟨r,bytes,payload,_,registered,target,term,decoded,message,eq,
    Host.offer_order rt.dispatchHost [{message := msg}],rfl,run.complete completion⟩

/-- A field delivery goes to exactly the live ticket's editor. Both a
successful edit and a rejected insertion consume the ticket, preserving
the counter from which the next paste, including a repeat, is allocated. -/
theorem Run.runtime_paste (run : Run μ lim s log) {q : Route.Pasting} {payload : Payload lim}
    (done : s.completeInput ctx p rt serial terminal = (next,.paste q payload,incoming)) :
    let route := rt.dispatchHost.route
    let edit := Route.pasted (Host.routing rt.cfg.host rt.subscriptions) route q.ticket payload.text
    terminal = .received payload.bytes ∧ Run μ lim next log ∧
    route.pasting = some q ∧
    ∃ f host, route.liveField = some f ∧ f.owner = q.owner ∧ f.text.composing = false ∧
      incoming = some host ∧ host = Runtime.receiveInput p rt (.pasted q.ticket payload.text) ∧
      host.state.route = edit.state ∧ host.refused = edit.errors ∧
      host.state.route.pasting = none ∧ host.state.route.tickets = route.tickets := by
  obtain ⟨completion,eq⟩ := State.completeInput_exact done
  obtain ⟨term,_,_,_,_,_,open_,f,live,owner,settled⟩ := run.paste completion
  refine ⟨term,run.complete completion,open_,f,_,live,owner,settled,eq,rfl,rfl,rfl,?_⟩
  change (Route.pasted _ rt.dispatchHost.route q.ticket payload.text).state.pasting = none ∧
    (Route.pasted _ rt.dispatchHost.route q.ticket payload.text).state.tickets =
      rt.dispatchHost.route.tickets
  simp only [Route.pasted,open_,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
  repeat' split
  all_goals first | exact ⟨rfl,rfl⟩ | (rename_i n _ _; cases n <;> exact ⟨rfl,rfl⟩)


/-- Use the currently installed runtime state at every adapter stall,
submission or continuation, taking the later of both clock samples. -/
def State.handoffInput (s : State μ lim) (ctx : Context) (rt : Runtime.State σ μ lim)
    (c : Candidate) (attempt : Attempt) : State μ lim × Action :=
  s.handoff (ctx.live rt) rt.dispatchHost.route c attempt

/-- The previously reserved transfer and the actual submission agree
even after backpressure. The native case uses the precise validated
paste event from receiveInput. The installed application callback never
replaces a live field, including one with an unfinished composition. -/
theorem State.native_submitted {submitted : State μ lim} {later : Context}
    {atSend : Runtime.State σ μ lim} {sent : Candidate}
    (made : (s.receiveNative ctx p rt raw).2 = some (next,c))
    (ok : next.handoffInput later atSend other a = (submitted,.submit sent)) :
    let host := Runtime.receiveInput p rt (.native raw)
    let before := rt.dispatchHost.route
    let now := max (max later.now atSend.dispatchHost.clock.now) atSend.dispatchHost.route.activation.now
    sent = c ∧ other = c ∧ later.target = ctx.target ∧
    now ≤ max rt.dispatchHost.clock.now before.activation.now + lim.activationWindow ∧
    ∃ e, host.events = [e] ∧
      ((∃ f, ∃ ticket : Route.Pasting, before.liveField = some f ∧ f.text.composing = false ∧
        host.reads = [ticket.ticket] ∧ host.state.route.pasting = some ticket ∧
        ticket.owner = f.owner ∧ sent.operation = .field ticket ∧ pastePress e true) ∨
      (before.liveField = none ∧ pastePress e false ∧ host.clips = [] ∧
        ∃ r, s.registered r ∧ ctx.target = r.target ∧ sent.operation = .application r.id ∧
          ctx.reads = .application)) := by
  obtain ⟨rfl,_,check,_⟩ := State.submitted ok
  let cfg := Host.routing rt.cfg.host rt.subscriptions
  let before := rt.dispatchHost.route
  let actual := Route.native cfg before rt.dispatchHost.clock.now raw
  have source : s.native (ctx.input rt) cfg before raw = (actual,some (next,c)) :=
    Prod.ext rfl made
  obtain ⟨rfl,addr,time,_,e,events,field | app⟩ := State.native_bound source check
  · obtain ⟨f,q,live,free,clips,pasting,owner,kind,press⟩ := field
    refine ⟨rfl,rfl,addr,time,e,events,.inl ⟨f,q,live,free,?_,pasting,owner,kind,press⟩⟩
    change (s.receiveNative ctx p rt raw).1.reads = [q.ticket]
    unfold Host.Output.reads
    have eq : (s.receiveNative ctx p rt raw).1.clips = actual.clips := rfl
    rw [eq,clips]
    rfl
  · exact ⟨rfl,rfl,addr,time,e,events,.inr app⟩


/-! ## Serialized window admission -/

/-- The reserved read address. No payload or callback is exposed.
The staging host stores this authority separately from earlier writes. -/
def State.readCandidate (s : State μ lim) : Option Candidate := do
  let g ← s.slot
  match g.delivery with
  | .write .. => none
  | _ => some g.candidate

/-- Prepare a host-owned read slot after older commands have drained.
This is an internal receipt, never the result of a program command.
Only the scoped completion path may use its callback. -/
def State.readSlot (s : State μ lim) (ctx : Context) (rt : Runtime.State σ μ lim) :
    Option (Commands.Receipt μ ε) := do
  let g ← s.slot
  guard (s.cursor == 0 && s.check (ctx.live rt) rt.dispatchHost.route g.candidate)
  match g.delivery with
  | .application recipient => some ⟨.announce "",.clipboardRead recipient.receive⟩
  | .field q => some (.paste q.ticket)
  | .write .. => none

/-- A queued read can be released only at its original live destination,
before consumption and while the original authorization still holds. -/
theorem Run.readSlot (run : Run μ lim s log) {r : Commands.Receipt μ ε}
    (made : s.readSlot ctx rt = some r) :
    ∃ c, s.readCandidate = some c ∧ s.position c.serial = some 0 ∧
      s.check (ctx.live rt) rt.dispatchHost.route c = true ∧
      ((∃ q : Route.Pasting, c.operation = .field q ∧ r = .paste q.ticket) ∨
       ∃ recipient, s.registered recipient ∧ c.target = recipient.target ∧
         c.operation = .application recipient.id ∧
         r = ⟨.announce "",.clipboardRead recipient.receive⟩) := by
  simp [State.readSlot,Option.bind_eq_some_iff,guard] at made
  obtain ⟨g,slot,⟨zero,check⟩,result⟩ := made
  refine ⟨g.candidate,?_,(position_of slot).trans (by rw [zero]),check,?_⟩
  · split at result <;> simp_all [State.readCandidate]
  · have registered := run.ordered.callback g slot
    split at result <;> try contradiction
    · rename_i recipient delivery
      cases result
      rw [delivery] at registered
      exact .inr ⟨recipient,registered.1,registered.2,by simp [Grant.candidate,delivery,Delivery.operation],rfl⟩
    · rename_i q delivery
      cases result
      exact .inl ⟨q,by simp [Grant.candidate,delivery,Delivery.operation],rfl⟩

/-- A read slot only ever asks for a class that the profile grants. -/
theorem State.readSlot_class {r : Commands.Receipt μ ε} (made : s.readSlot ctx rt = some r) :
    (Capability.fieldPaste ∈ ctx.policy.grants ∧ ∃ ticket, r = .paste ticket) ∨
    (Capability.clipboardRead ∈ ctx.policy.grants ∧
      ∃ receive, r = ⟨.announce "",.clipboardRead receive⟩) := by
  simp [State.readSlot,Option.bind_eq_some_iff,guard] at made
  obtain ⟨g,slot,⟨_,check⟩,result⟩ := made
  obtain ⟨_,_,_,_,_,perm,_⟩ := checked check
  have granted {cap : Capability} (ok : (ctx.policy.check cap).isOk = true) : cap ∈ ctx.policy.grants := by
    unfold Capability.Policy.check at ok
    split at ok
    · assumption
    · contradiction
  split at result <;> try contradiction
  all_goals
    rename_i delivery
    cases result
    simp only [Grant.candidate,delivery,Delivery.operation,Context.permits,Context.live,
      Bool.and_eq_true] at perm
  · exact .inr ⟨granted perm.2,_,rfl⟩
  · exact .inl ⟨granted perm.2,_,rfl⟩

/-- Retire the exact deferred serial without leaving a reservation that
could block the next live gesture. -/
theorem State.retireRead (held : s.readCandidate = some c) :
    (s.refuse c.serial).readCandidate = none := by
  simp only [State.readCandidate,bind,Option.bind_eq_some_iff] at held
  obtain ⟨g,slot,found⟩ := held
  split at found <;> cases found
  all_goals
    rw [State.refuse,position_of slot]
    rfl


/-- A stable proposal for the occupied authority. This is untrusted
input to handoff, never sufficient on its own to authorize a transfer. -/
def State.proposal (s : State μ lim) : Option Candidate := s.slot.map Grant.candidate

/-- The proposal describes the complete grant including its payload. -/
theorem State.proposes (s : State μ lim) (c : Candidate) :
    s.proposal = some c ↔ s.holds c := by
  simp only [State.proposal,State.holds,Option.map_eq_some_iff]
  simp [eq_comm]

/-- A refusal of the current candidate empties its authority. -/
theorem State.refuse_proposal (bound : s.proposal = some c) :
    (s.refuse c.serial).proposal = none := by
  obtain ⟨g,slot,rfl⟩ := (s.proposes c).mp bound
  rw [State.refuse,position_of slot]
  rfl

/-- A successful handoff leaves the exact candidate in place. -/
theorem State.proposal_after (ok : s.handoff ctx route c a = (next,.submit other)) :
    next.proposal = some other := by
  obtain ⟨rfl,_,_,_,_,held⟩ := State.submitted ok
  exact (next.proposes _).mpr held


/-- Reserving a write binds the current slot to the live owner and
bytes of the approved request before any transport call. -/
theorem State.copy_slot {ledger : Activation.State} {request : Commands.Request μ ε}
    (made : s.copy ctx ledger request = some (next,c)) :
    next.proposal = some c ∧ c.target = ctx.target ∧
    ∃ token text, request = .privileged token (.clipboardWrite text) ∧
      c.operation = .write token (Utf8.encode text) := by
  simp only [State.copy,bind] at made
  split at made <;> try contradiction
  rename_i token text
  simp only [Option.bind_eq_some_iff] at made
  obtain ⟨_,_,deadline,live,payload,wrote,made⟩ := made
  obtain ⟨_,rfl,slot⟩ := offered made
  refine ⟨(next.proposes _).mpr ⟨_,slot,rfl⟩,rfl,token,text,rfl,?_⟩
  cases h : Clipboard.write lim (ledger.tick lim ctx.now) token text <;> rw [h] at wrote
  · contradiction
  · cases wrote
    have bytes := payload.exact
    rw [(Clipboard.write_ok _ _ _ _ h).2] at bytes
    rw [bytes]
    rfl


/-! ## Authorities carried with a window machine -/

/-- The two authorities of a scoped window host and its fixed settings. A
transport that stores only the window machine carries them in this record.
It gives no access to a grant: a `State` can only come from `State.initial`
and the checked transitions, whoever holds the record. -/
structure Vault (μ : Type) (lim : Limits) where
  reads : Reads
  endpoint : Nat
  recipient : Option (Recipient μ)
  authority : State μ lim
  writes : State μ lim

/-! ## Terminal replies -/

variable {msg : μ} {q : Route.Pasting} {payload : Payload lim}

/-- The submitted request behind a reply is the exact reservation in the
slot. A host with two authorities uses this to name the bank that answered. -/
theorem State.complete_holds
    (done : s.complete ctx route serial terminal = (next,answer))
    (delivered : answer ≠ .ignored) (permitted : answer ≠ .refused) :
    ∃ c index, s.holds c ∧ c.serial = serial ∧ s.position serial = some (index+1) ∧
      s.check ctx route c = true := by
  obtain ⟨g,slot,rfl,pos,check,_⟩ := answer_ok done delivered permitted
  refine ⟨g.candidate,s.cursor - 1,⟨g,slot,rfl⟩,rfl,?_,check⟩
  rw [show s.position g.serial = some s.cursor from position_of slot,Nat.sub_add_cancel pos]

/-- A field answer names the ticket of the held grant and carries the
validated text of these exact bytes. -/
theorem State.complete_paste
    (done : s.complete ctx route serial terminal = (next,.paste q payload)) (held : s.holds c) :
    c.operation = .field q ∧ terminal = .received payload.bytes := by
  obtain ⟨g,slot,_,_,_,answer⟩ := answer_ok done (by nofun) (by nofun)
  obtain ⟨g',slot',rfl⟩ := held
  cases Option.some.inj (slot.symm.trans slot')
  unfold Delivery.answer at answer
  repeat' split at answer
  all_goals try contradiction
  cases answer
  rename_i bytes _ _ address decoded
  exact ⟨by simp [Grant.candidate,address,Delivery.operation],by rw [decode_bytes _ _ decoded]⟩

/-- An application answer belongs to a held application grant. -/
theorem State.complete_message
    (done : s.complete ctx route serial terminal = (next,.message msg)) (held : s.holds c) :
    ∃ id bytes, c.operation = .application id ∧ terminal = .received bytes := by
  obtain ⟨g,slot,_,_,_,answer⟩ := answer_ok done (by nofun) (by nofun)
  obtain ⟨g',slot',rfl⟩ := held
  cases Option.some.inj (slot.symm.trans slot')
  unfold Delivery.answer at answer
  repeat' split at answer
  all_goals try contradiction
  rename_i bytes _ r address _ _ _
  exact ⟨r.id,bytes,by simp [Grant.candidate,address,Delivery.operation],rfl⟩

/-- An acknowledgement belongs to a held write. -/
theorem State.complete_written
    (done : s.complete ctx route serial terminal = (next,.written)) (held : s.holds c) :
    terminal = .written ∧ ∃ token bytes, c.operation = .write token bytes := by
  obtain ⟨g,slot,_,_,_,answer⟩ := answer_ok done (by nofun) (by nofun)
  obtain ⟨g',slot',rfl⟩ := held
  cases Option.some.inj (slot.symm.trans slot')
  unfold Delivery.answer at answer
  repeat' split at answer
  all_goals try contradiction
  rename_i token p address
  exact ⟨rfl,token,p.bytes,by simp [Grant.candidate,address,Delivery.operation]⟩

/-- A submitted and still authorized field transfer accepts its text. -/
theorem State.complete_field (held : s.holds c) (sent : s.position c.serial = some (index+1))
    (live : s.check ctx route c = true) (op : c.operation = .field q) :
    (s.complete ctx route c.serial (.received payload.bytes)).2 = .paste q payload := by
  obtain ⟨g,slot,rfl⟩ := held
  have cursor : 0 < s.cursor := by
    have := (position_of slot).symm.trans sent
    simp at this
    omega
  have addr : g.delivery = .field q := by
    cases d : g.delivery <;> simp [Grant.candidate,d,Delivery.operation] at op ⊢
    exact op
  have whole : Clipboard.decode lim payload.bytes = .ok payload := by
    simp [Clipboard.decode,payload.bounded,payload.valid]
  have same : g.candidate.serial = g.serial := rfl
  simp only [State.complete,State.answer,slot,same,cursor,live,and_self,↓reduceIte,ne_eq,
    not_true_eq_false,addr,Delivery.answer,whole]

/-- A submitted and still authorized read of the program gives its text to the callback. -/
theorem State.complete_application {id : Nat} (held : s.holds c)
    (sent : s.position c.serial = some (index+1))
    (live : s.check ctx route c = true) (op : c.operation = .application id) :
    ∃ msg, (s.complete ctx route c.serial (.received payload.bytes)).2 = .message msg := by
  obtain ⟨g,slot,rfl⟩ := held
  have cursor : 0 < s.cursor := by
    have := (position_of slot).symm.trans sent
    simp at this
    omega
  cases d : g.delivery <;> simp [Grant.candidate,d,Delivery.operation] at op
  have whole : Clipboard.decode lim payload.bytes = .ok payload := by
    simp [Clipboard.decode,payload.bounded,payload.valid]
  have same : g.candidate.serial = g.serial := rfl
  simp only [State.complete,State.answer,slot,same,cursor,live,and_self,↓reduceIte,ne_eq,
    not_true_eq_false,d,Delivery.answer,whole]
  exact ⟨_,rfl⟩

/-- A submitted and still authorized write accepts its acknowledgement. -/
theorem State.complete_write {token : UserActivation} {bytes : ByteArray} (held : s.holds c)
    (sent : s.position c.serial = some (index+1))
    (live : s.check ctx route c = true) (op : c.operation = .write token bytes) :
    (s.complete ctx route c.serial .written).2 = .written := by
  obtain ⟨g,slot,rfl⟩ := held
  have cursor : 0 < s.cursor := by
    have := (position_of slot).symm.trans sent
    simp at this
    omega
  cases d : g.delivery <;> simp [Grant.candidate,d,Delivery.operation] at op
  have same : g.candidate.serial = g.serial := rfl
  simp only [State.complete,State.answer,slot,same,cursor,live,and_self,↓reduceIte,ne_eq,
    not_true_eq_false,d,Delivery.answer]

/-! The recipient is a decision of the host at the start. No transition replaces it. -/

theorem State.registered_initial (recipient : Option (Recipient μ)) (r : Recipient μ) :
    (State.initial (lim := lim) recipient).registered r ↔ recipient = some r := Iff.rfl

private theorem offer_registered {issued deadline : Instant} {d : Delivery μ lim}
    (made : s.offer ctx issued deadline d = some (next,c)) (r : Recipient μ) :
    next.registered r ↔ s.registered r := by
  simp [State.offer,guard] at made
  split at made <;> try contradiction
  cases made
  exact Iff.rfl

theorem State.registered_receive (s : State μ lim) (ctx : Context) (p : Program σ μ ε ρ)
    (rt : Runtime.State σ μ lim) (raw : RawEvent) (r : Recipient μ) :
    (s.after (s.receiveNative ctx p rt raw).2).registered r ↔ s.registered r := by
  cases made : (s.receiveNative ctx p rt raw).2 with
  | none => exact Iff.rfl
  | some pair =>
    obtain ⟨next,c⟩ := pair
    show next.registered r ↔ _
    simp only [State.receiveNative,State.read,bind] at made
    repeat' split at made
    all_goals try contradiction
    all_goals simp only [Option.bind_eq_some_iff] at made
    all_goals first
      | contradiction
      | (obtain ⟨_,_,made⟩ := made; exact offer_registered made r)
      | (obtain ⟨_,_,_,_,made⟩ := made; exact offer_registered made r)
      | (obtain ⟨_,_,made⟩ := made; contradiction)

theorem State.registered_refuse (s : State μ lim) (serial : Nat) (r : Recipient μ) :
    (s.refuse serial).registered r ↔ s.registered r := by
  unfold State.refuse
  split <;> exact Iff.rfl

theorem State.registered_handoff {rt : Runtime.State σ μ lim} {out : Action}
    (step : s.handoffInput ctx rt c a = (next,out)) (r : Recipient μ) :
    next.registered r ↔ s.registered r := by
  unfold State.handoffInput State.handoff at step
  repeat' split at step
  all_goals cases step; exact Iff.rfl

/-- A checked grant that was not submitted goes out when the transport is free, and waits otherwise. -/
theorem State.handoff_ready (held : s.holds c) (fresh : s.position c.serial = some 0)
    (check : s.check ctx route c = true) :
    s.handoff ctx route c (.start false) = (s,.stalled) ∧
    ∃ next, s.handoff ctx route c (.start true) = (next,.submit c) := by
  obtain ⟨g,slot,rfl⟩ := held
  have zero : s.cursor = 0 := by
    have := position_of slot
    exact Option.some.inj (this.symm.trans fresh)
  unfold State.handoff
  simp [slot,check,zero]

/-- A held grant stays through every later native input. No gesture can replace it. -/
theorem State.receive_held (held : s.holds c) (ctx : Context) (p : Program σ μ ε ρ)
    (rt : Runtime.State σ μ lim) (raw : RawEvent) :
    s.after (s.receiveNative ctx p rt raw).2 = s := by
  obtain ⟨g,slot,_⟩ := held
  have none : (s.receiveNative ctx p rt raw).2 = none := by
    simp only [State.receiveNative,State.read,bind]
    repeat' split
    all_goals simp [State.offer,guard,slot]
  rw [none]
  rfl


/-! ## The gesture of a read -/

/-- The grant that is reserved or under way, with the last instant at which it still authorizes. -/
def State.pending (s : State μ lim) : Option (Candidate × Instant) :=
  s.slot.map fun g => (g.candidate,g.deadline)

/-- The serial of the next grant. Every grant so far has a smaller one. -/
def State.counter (s : State μ lim) : Nat := s.next

/-- The callback that the host registered at launch. No operation changes it. -/
def State.registration (s : State μ lim) : Option (Recipient μ) := s.recipient

/-- What one input must be to ask for this read, in the state that its window routes with. It is one
validated event, the press of the paste key. Either a text field without an open composition has the
keyboard, and the read is for that field. Or no field has it, the key does not repeat, and the read is
for the callback that the host registered for this window, in the mode that allows it. -/
def Asks (reads : Reads) (recipient : Option (Recipient μ)) (before : Route.State μ lim α)
    (events : List Event) (c : Candidate) : Prop :=
  ∃ e, events = [e] ∧
    ((∃ f p, before.liveField = some f ∧ f.text.composing = false ∧ c.operation = .field p ∧
        p.owner = f.owner ∧ pastePress e true = true ∧ reads ≠ .deny) ∨
     (before.liveField = none ∧ pastePress e false = true ∧ ∃ r, recipient = some r ∧
        c.target = r.target ∧ c.operation = .application r.id ∧ reads = .application))

private theorem offer_pending {issued deadline : Instant} {d : Delivery μ lim}
    (made : s.offer ctx issued deadline d = some (next,c)) :
    s.pending = none ∧ next.pending = some (c,deadline) ∧ next.registration = s.registration ∧
    c.target = ctx.target ∧ c.operation = d.operation ∧
    ctx.roster.live ctx.target.window = true ∧ c.serial = s.counter ∧ next.counter = s.counter+1 := by
  simp [State.offer,guard] at made
  split at made <;> try contradiction
  rename_i h
  cases made
  exact ⟨by simp [State.pending,h.1],rfl,rfl,rfl,rfl,h.2,rfl,rfl⟩

/-- An input that reserves a read is the paste key of the window in the context, and the grant ends one
activation window after the time of that input. Before it the host had no grant. The serial is new. -/
theorem State.receiveNative_asks (made : (s.receiveNative ctx p rt raw).2 = some (next,c)) :
    s.pending = none ∧
    next.pending = some (c,max rt.host.clock.now rt.host.route.activation.now + lim.activationWindow) ∧
    next.registration = s.registration ∧ c.target = ctx.target ∧
    ctx.roster.live c.target.window = true ∧
    Asks ctx.reads s.registration rt.host.route (Runtime.receiveInput p rt (.native raw)).events c ∧
    c.serial = s.counter ∧ next.counter = s.counter+1 := by
  simp only [State.receiveNative,State.read,bind] at made
  repeat' split at made
  all_goals try contradiction
  all_goals simp [Option.bind_eq_some_iff,guard,Context.permits,Context.input] at made
  · rename_i event events _ field live _ ticket clips
    obtain ⟨⟨press,free⟩,⟨_,mode,_⟩,offer⟩ := made
    obtain ⟨empty,full,same,target,op,alive,count⟩ := offer_pending offer
    exact ⟨empty,full,same,target,by rw [target]; exact alive,⟨event,events,
      .inl ⟨field,_,live,free,op,rfl,press,mode⟩⟩,count⟩
  · rename_i event events _ live _ recipient registered
    obtain ⟨⟨address,press,_,mode,_⟩,offer⟩ := made
    obtain ⟨empty,full,same,target,op,alive,count⟩ := offer_pending offer
    exact ⟨empty,full,same,target,by rw [target]; exact alive,⟨event,events,
      .inr ⟨live,press,recipient,registered,target.trans (of_decide_eq_true address),op,mode⟩⟩,count⟩

/-- A grant for a field has the ticket that the router asked with, for the field that has the keyboard. -/
theorem State.receiveNative_field {q : Route.Pasting} (made : (s.receiveNative ctx p rt raw).2 = some (next,c))
    (op : c.operation = .field q) :
    .read q.ticket ∈ (Runtime.receiveInput p rt (.native raw)).clips ∧
    ∃ f, rt.dispatchHost.route.liveField = some f ∧ f.text.composing = false ∧ q.owner = f.owner := by
  simp only [State.receiveNative,State.read,bind] at made
  repeat' split at made
  all_goals try contradiction
  all_goals simp [Option.bind_eq_some_iff,guard,Context.permits,Context.input] at made
  · rename_i event events _ field live _ ticket clips
    obtain ⟨⟨_,free⟩,_,offer⟩ := made
    have same := (offer_pending offer).2.2.2.2.1
    rw [op] at same
    cases same
    exact ⟨by rw [clips]; exact List.mem_singleton_self _,field,live,free,rfl⟩
  · have same := (offer_pending made.2).2.2.2.2.1
    rw [op] at same
    cases same

/-- A refusal can only take a grant away. -/
theorem State.refuse_pending (s : State μ lim) (serial : Nat) :
    (s.refuse serial).registration = s.registration ∧
    (∀ x, (s.refuse serial).pending = some x → s.pending = some x) ∧
    (s.refuse serial).counter = s.counter := by
  unfold State.refuse
  split
  · exact ⟨rfl,(fun x h => nomatch h),rfl⟩
  · exact ⟨rfl,(fun _ h => h),rfl⟩

/-- It takes away the grant with this serial. -/
theorem State.refuse_gone (s : State μ lim) (serial : Nat) {deadline : Instant}
    (left : (s.refuse serial).pending = some (c,deadline)) : c.serial ≠ serial := by
  intro same
  subst same
  unfold State.refuse at left
  split at left
  · contradiction
  · rename_i absent
    obtain ⟨g,slot,eq⟩ := Option.map_eq_some_iff.mp left
    cases eq
    exact absent (by rw [position_of slot]; rfl)

/-- Neither a handoff nor a stall nor a continuation changes a grant or its deadline. -/
theorem State.handoff_pending {action : Action}
    (done : s.handoff ctx route c a = (next,action)) :
    next.registration = s.registration ∧ (∀ x, next.pending = some x → s.pending = some x) ∧
    next.counter = s.counter := by
  unfold State.handoff at done
  repeat' split at done
  all_goals cases done
  all_goals first
    | exact ⟨rfl,(fun _ h => h),rfl⟩
    | exact ⟨rfl,(fun _ h => nomatch h),rfl⟩

/-- A check passes only for the grant itself, not after its deadline. -/
theorem State.check_pending (ok : s.check ctx route c = true) :
    ∃ deadline, s.pending = some (c,deadline) ∧ max ctx.now route.activation.now ≤ deadline := by
  obtain ⟨g,slot,rfl,_,_,_,time,_⟩ := checked ok
  exact ⟨g.deadline,by simp [State.pending,slot],time.2⟩

/-- A grant in the slot is pending. -/
theorem State.holds_pending (h : s.holds c) : ∃ deadline, s.pending = some (c,deadline) := by
  obtain ⟨g,slot,rfl⟩ := h
  exact ⟨g.deadline,by simp [State.pending,slot]⟩

/-- The grant and its candidate are the same thing for every observer. -/
theorem State.pending_proposal (s : State μ lim) : s.pending.map Prod.fst = s.proposal := by
  simp [State.pending,State.proposal,Function.comp_def]

end LeanGtk.Clipboard.Permissions
