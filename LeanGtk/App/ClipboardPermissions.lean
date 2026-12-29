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

/-- Initially there is no authority. Application pasting requires a separate
host opt-in even with the read class and application mode enabled. -/
def State.initial (recipient : Option (Recipient μ) := none) : State μ lim :=
  ⟨recipient,0,none⟩

private def State.offer (s : State μ lim) (ctx : Context) (issued deadline : Instant)
    (d : Delivery μ lim) : Option (State μ lim × Candidate) := do
  guard (s.slot.isNone && ctx.roster.live ctx.target.window)
  let g : Grant μ lim := ⟨ctx.target,s.next,issued,deadline,d⟩
  return (⟨s.recipient,s.next + 1,some g⟩,g.candidate)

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

end LeanGtk.Clipboard.Permissions
