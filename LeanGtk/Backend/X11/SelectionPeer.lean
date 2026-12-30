import LeanGtk.Backend.X11.Atoms
import LeanGtk.Backend.X11.Resources
import LeanGtk.Backend.X11.Selection
import LeanGtk.Backend.X11.Wire.Event

/-! # X11 selection reply addresses (Plan.md §4.10 B-3–B-5, B-7)

A requestor is a reply address supplied by the server, never a resource of ours.
Only a decoded, nonsynthetic SelectionRequest to a live owner creates an address.
Do not accept it as a handle in Resources. The one active conversion can emit
only a TARGETS/UTF8_STRING response, its INCR handshake or a refusal, following
[ICCCM §§2.2 and 2.7](https://www.x.org/releases/X11R7.7/doc/xorg-docs/icccm/icccm.html).
Normal event routing never delivers foreign events to the application.

The host must thread one client state per connection, decide ownership and
timestamps before answering, drain output and cancel timed-out transfers.
On eventQueue exhaustion the input is unconsumed. Drain refusals and retry
that same reader, or close if a blocked output queue prevents progress.
As with local handles, the protocol assumes the server describes its resources
truthfully. Other clients can observe and delete properties. A deletion is
flow control for an existing transfer, never authority to start a new one.
-/

namespace LeanGtk.X11
open Bytes Wire

/-- Lift the wire sequence into the current connection's absolute window.
An event may describe the last acknowledged request itself. -/
def Client.eventSerial (seq : Sequence.State) (event : ServerEvent) : Option Nat :=
  match event.sequence with
  | none => none
  | some wire =>
    let n := seq.acknowledged + (wire - seq.acknowledged.toUInt16).toNat
    if n < seq.next ∧ n.toUInt16 = wire then some n else none

namespace SelectionPeer
variable {lim : Limits}

/-- A resolved request, including evidence of decoding and generation matching.
No packet buffers survive at runtime. Property None falls back to the target. -/
structure Address (lim : Limits) where
  private mk ::
  owner : Ids.Handle
  serial : Nat
  time : UInt32
  peer : UInt32
  selection : UInt32
  target : UInt32
  property : UInt32
  source : ∃ r next e seq, ∃ ids : Ids.State lim, ∃ raw,
    ServerEvent.read lim r = .ok (e,next) ∧ e.sent = false ∧
    e.data = .selectionRequest time owner.id peer selection target raw ∧
    Client.eventSerial seq e = some serial ∧ ids.window? owner.id serial = some owner ∧
    property = (if raw == 0 then target else raw)

/-- Exclude sentinel destinations, invalid XIDs, all locally assignable IDs
(including freed ones), and known setup resources. -/
def foreign (info : Setup.Info) (g : Ids.Grant) (id : UInt32) : Bool :=
  id > 1 && id ≤ 0x1fffffff && !g.accepts id &&
    !info.screens.any fun s => s.root == id || s.defaultColormap == id ||
      s.depths.any fun d => d.visuals.any fun v => v.id == id

/-- A foreign address cannot be recycled by our allocator. -/
theorem disjoint {info : Setup.Info} {g : Ids.Grant} {id : UInt32}
    (h : foreign info g id) : g.accepts id = false := by
  simp only [foreign,Bool.and_eq_true] at h
  simpa using h.1.2

/-- The possible wire operations. There is no raw SendEvent, payload,
destination, attribute mask or property argument to the client issue API. -/
inductive Action (lim : Limits) where
  | watch
  | unwatch
  | sharedCleanup
  | write (value : Selection.Write lim)
  | check
  | notify (success : Bool)

/-- Fixed 32-byte SelectionNotify with the original request fields. -/
def Address.notification (a : Address lim) (success : Bool) : ByteArray :=
  ((Writer.empty 32).u8 31 |>.zeros 3 |>.u32le a.time |>.u32le a.peer |>.u32le a.selection
    |>.u32le a.target |>.u32le (if success then a.property else 0) |>.zeros 8).bytes

/-- Only PropertyChangeMask, for the acknowledgments of a long transfer, and StructureNotifyMask,
to hear that the window is gone. Removal restores our empty mask on an otherwise untracked window.
Notification never propagates. -/
def Action.operation (a : Address lim) : Action lim → Sequence.Operation
  | .watch => .window (.changeWindowAttributes a.peer (.ofList 0x800 [0x420000]))
  | .unwatch => .window (.changeWindowAttributes a.peer (.ofList 0x800 [0]))
  | .write v => .window (.changeProperty 0 a.peer a.property v.typeAtom v.format v.bytes)
  | .check | .sharedCleanup => .window .getInputFocus
  | .notify ok => .window (.sendEvent false a.peer 0 (a.notification ok))

private inductive Phase (lim : Limits) where
  | decide
  | watch (w : Selection.Write lim)
  | first (w : Selection.Write lim)
  | check (pending : Option (Selection.Sender lim))
  | waiting (serial : Nat) (pending : Option (Selection.Sender lim))
  | notify (pending : Option (Selection.Sender lim))
  | deletion (serial : Nat) (sender : Selection.Sender lim)
  | chunk (w : Selection.Write lim)
  | refuse
  | unwatch

private def Phase.contents : Phase lim → List ByteArray
  | .watch w | .first w | .chunk w => w.bytes :: w.pending.toList.map (·.bytes)
  | .check p | .waiting _ p | .notify p => p.toList.map (·.bytes)
  | .deletion _ x => [x.bytes]
  | _ => []

private theorem Phase.contents_few (p : Phase lim) :
    p.contents.length ≤ 2 ∧ ∀ b ∈ p.contents, b.size ≤ lim.clipboard := by
  have one (x : Option (Selection.Sender lim)) : (x.toList.map (·.bytes)).length ≤ 1 ∧
      ∀ b ∈ x.toList.map (·.bytes), b.size ≤ lim.clipboard := by
    cases x with
    | none => simp
    | some x => simpa using x.bounded
  have both (w : Selection.Write lim) : (w.bytes :: w.pending.toList.map (·.bytes)).length ≤ 2 ∧
      ∀ b ∈ w.bytes :: w.pending.toList.map (·.bytes), b.size ≤ lim.clipboard :=
    ⟨Nat.succ_le_succ (one _).1,fun b h => (List.mem_cons.mp h).elim (· ▸ w.bounded) ((one _).2 b)⟩
  cases p with
  | watch | first | chunk => exact both _
  | check | waiting | notify => exact ⟨Nat.le_succ_of_le (one _).1,(one _).2⟩
  | deletion _ x => exact ⟨by simp [contents],by simpa [contents] using x.bounded⟩
  | _ => exact ⟨Nat.zero_le _,nofun⟩

private structure Transfer (lim : Limits) where
  address : Address lim
  phase : Phase lim
  watching : Bool := false
  shared : Bool := false

/-- One active offer. Concurrent requests reserve only a refusal, never a
second copy of the payload or an overlapping watch. -/
structure State (lim : Limits) where
  private mk ::
  private active : Option (Transfer lim)
  private refused : List (Address lim)
  private bound : active.toList.length + refused.length ≤ lim.eventQueue

namespace State

/-- No authority retained. Closing a connection also removes server watches. -/
def empty : State lim := ⟨none,[],by simp⟩

/-- Number of slots in use, including refusals and pending cleanup. -/
def count (s : State lim) : Nat := s.active.toList.length + s.refused.length

/-- The bytes that are kept for other programs: the piece being written and the text it was cut from. -/
def contents (s : State lim) : List ByteArray := (s.active.map (·.phase.contents)).getD []

theorem contents_few (s : State lim) : s.contents.length ≤ 2 ∧ ∀ b ∈ s.contents, b.size ≤ lim.clipboard := by
  unfold contents
  cases s.active with
  | none => simp
  | some t => exact t.phase.contents_few

/-- Every queue is bounded by the configured event budget. -/
theorem count_le (s : State lim) : s.count ≤ lim.eventQueue := s.bound

private def update (s : State lim) (f : Transfer lim → Option (Transfer lim)) : State lim :=
  ⟨s.active.bind f,s.refused,by
    have h := s.bound
    cases he : s.active <;> simp [he] at h ⊢
    · exact h
    · rename_i t; cases f t <;> simp <;> omega⟩

/-- The window whose events are currently needed by an active INCR transfer. -/
def watching? (s : State lim) : Option UInt32 := do
  let t ← s.active
  guard t.watching
  return t.address.peer

/-- If the settings tracker already supplies the same two interests, preserve
its interests on both transitions. A harmless focus query replaces the
attribute write and still uses one serial on the shared queue. -/
def share (s : State lim) (window : Option UInt32) : State lim :=
  s.update fun t => some {t with shared := window == some t.address.peer}

/-- A one-shot decision point, consumed by answer or refusal. -/
def request? (s : State lim) : Option (Address lim) := do
  let some t := s.active | none
  let .decide := t.phase | none
  return t.address

private def revoke (t : Transfer lim) : Option (Transfer lim) :=
  if t.watching then some {t with phase := .unwatch} else none

/-- Drop data and leave only the mandatory reset for an installed watch. -/
def cancel (s : State lim) : State lim := s.update revoke

/-- An error for a request to this window ends its transfer, and no other. If the window is gone,
so is our watch on it. After any other error an installed watch is still removed. -/
def leave (s : State lim) (peer : UInt32) (gone : Bool) : State lim :=
  s.update fun t => if t.address.peer != peer then some t else if gone then none else revoke t

/-- The transfer to a window that is gone does not remain. -/
theorem leave_watching (s : State lim) (peer : UInt32) :
    (s.leave peer true).watching? ≠ some peer := by
  cases h : s.active with
  | none => simp [leave,update,watching?,h]
  | some t =>
    by_cases eq : t.address.peer = peer
    · simp [leave,update,watching?,h,eq]
    · cases w : t.watching <;> simp [leave,update,watching?,h,eq,w,guard,failure]

/-- Invalidate a request immediately when its owner or an ancestor is retired. -/
def prune (s : State lim) (ids : Ids.State lim) : State lim :=
  let live := fun (a : Address lim) => ids.live a.owner
  let next := s.update fun t => if live t.address then some t else revoke t
  ⟨next.active,next.refused.filter live,
    Nat.le_trans (Nat.add_le_add_left (List.length_filter_le ..) _) next.bound⟩

/-- A same-client ownership change need not generate a SelectionClear.
Revoke on actual submission, including release to None. A forced barrier
is a focus query, so the old owner remains valid until the retry. -/
def issued (s : State lim) (ids : Ids.State lim) (op : Sequence.Operation) : State lim :=
  let live := s.prune ids
  match op with
  | .window (.setSelectionOwner _ selection _) =>
    live.update fun t => if t.address.selection == selection then revoke t else some t
  | _ => live

private def enqueue (s : State lim) (a : Address lim) : Result (State lim) :=
  if h : s.count + 1 ≤ lim.eventQueue then
    if ha : s.active.isSome then
      .ok ⟨s.active,s.refused ++ [a],by simpa [count,Nat.add_assoc] using h⟩
    else
      .ok ⟨some ⟨a,.decide,false,false⟩,s.refused,by
        simp [count,Option.not_isSome_iff_eq_none.mp ha] at h
        simp; omega⟩
  else .error (.limitExceeded .eventQueue (s.count + 1) lim.eventQueue)

private def deletion (s : State lim) (serial : Nat) (window property : UInt32) : State lim :=
  s.update fun t => Id.run do
    let .deletion lower sender := t.phase | return some t
    if serial < lower || window != t.address.peer || property != t.address.property then
      return some t
    let .ok value := sender.deleted window property | return revoke t
    return some {t with phase := .chunk value}

/-- Observe the actual packet decoded by Client.receive. An ignored foreign
PropertyNotify can advance just the matching waiting INCR sender. Require
the event serial to follow the announcement or latest chunk. -/
def observe (s : State lim) (info : Setup.Info) (ids : Ids.State lim) (seq : Sequence.State)
    (e : ServerEvent) {r next : Reader} (decoded : ServerEvent.read lim r = .ok (e,next)) :
    Result (State lim) := do
  if sent : e.sent = false then
    match serial : Client.eventSerial seq e with
    | none => return s
    | some n =>
      match data : e.data with
      | .selectionRequest time owner peer selection target raw =>
        if !foreign info ids.grant peer || selection == 0 || target == 0 then return s
        match found : ids.window? owner n with
        | none => return s
        | some h =>
          have eq := (ids.window_ok _ _ _ found).2.1
          let a : Address lim := ⟨h,n,time,peer,selection,target,if raw == 0 then target else raw,
            r,next,e,seq,ids,raw,decoded,sent,by rw [eq]; exact data,serial,by rw [eq]; exact found,rfl⟩
          s.enqueue a
      | .selectionClear _ owner selection =>
        return s.update fun t =>
          if t.address.owner.id == owner && t.address.selection == selection &&
              n ≥ t.address.serial then revoke t else some t
      | .property peer atom _ true => return s.deletion n peer atom
      -- A watched requestor that closed. Free the slot now, not at the deadline.
      | .destroy _ window => return s.leave window true
      | _ => return s
  else return s

/-- Only a matched reply at the exact check serial unlocks success.
An error revokes all state, as it closes the connection. -/
def delivered (s : State lim) (d : Sequence.Delivery) {seq : Sequence.State} {r next : Reader}
    (_decoded : seq.read lim r = .ok (d,next)) : State lim :=
  match d.response with
  | .error _ => empty
  | .reply _ => s.update fun t =>
    match t.phase with
    | .waiting n pending =>
      if n == d.state.acknowledged && d.entry.reply == some .getInputFocus then
        some {t with phase := .notify pending} else some t
    | _ => some t

private def offer (a : Address lim) (cache : Atoms.Cache lim) (board : Selection.Board lim)
    (caps : Request.Caps) : Option (Selection.Write lim) := do
  let atoms : Selection.Atoms := ⟨← cache.lookup "CLIPBOARD".toUTF8,← cache.lookup "TARGETS".toUTF8,
    ← cache.lookup "UTF8_STRING".toUTF8,← cache.lookup "INCR".toUTF8⟩
  let channel ← [Clipboard.Channel.primary,.clipboard].find? (atoms.selection · == a.selection)
  let target ← [Selection.Target.targets,.utf8].find? (atoms.target · == a.target)
  let capacity := (min (lim.displayReply / 4) caps.standard.toNat - 6) * 4
  (board.offer atoms ⟨channel,target,a.peer,a.property⟩ capacity).toOption

/-- The session supplies only the confirmed owner's snapshot, or none for a
refusal. Invalid atoms, missing data and unsupported targets also refuse. -/
def answer (s : State lim) (cache : Atoms.Cache lim) (caps : Request.Caps)
    (owner : Ids.Handle) (board : Option (Selection.Board lim)) : Result (State lim) := do
  let some a := s.request? | throw (.notFound "no selection decision pending")
  if owner != a.owner then throw (.invalidArgument "wrong selection owner")
  let phase := match board.bind (offer a cache · caps) with
    | none => Phase.refuse
    | some w => if w.pending.isSome then .watch w else .first w
  return s.update fun t => some {t with phase}

end State

/-- One possible commit. The successor state applies only to this exact
action, and only after a non-substituted write enters the wire queue. -/
structure Step (lim : Limits) where
  address : Address lim
  action : Action lim
  after : State lim

private def State.activeStep? (s : State lim) (serial : Nat) : Option (Step lim) := do
  let t ← s.active
  let change := fun (phase : Phase lim) (watching : Bool) =>
    s.update fun x => some {x with phase,watching}
  let finish := s.update fun _ => none
  let a := t.address
  match t.phase with
  | .decide | .waiting .. | .deletion .. => none
  | .refuse => return ⟨a,.notify false,finish⟩
  | .watch w => return ⟨a,if t.shared then .check else .watch,change (.first w) true⟩
  | .first w => return ⟨a,.write w,change (.check w.pending) t.watching⟩
  | .check sender => return ⟨a,.check,change (.waiting serial sender) t.watching⟩
  | .notify sender =>
    return ⟨a,.notify true,match sender with
      | none => finish
      | some next => change (.deletion serial next) true⟩
  | .chunk w =>
    return ⟨a,.write w,match w.pending with
      | none => change .unwatch true
      | some next => change (.deletion serial next) true⟩
  | .unwatch => return ⟨a,if t.shared then .sharedCleanup else .unwatch,finish⟩

/-- Prioritize progress of a transfer. Refuse concurrent requests even while
the active peer is waiting for a reply or an INCR acknowledgment. -/
def State.step? (s : State lim) (serial : Nat) : Option (Step lim) := do
  if let some step := s.activeStep? serial then return step
  match eq : s.refused with
  | [] => none
  | a :: rest =>
    let after : State lim := ⟨s.active,rest,by
      have h := s.bound
      rw [eq,List.length_cons] at h
      omega⟩
    return ⟨a,.notify false,after⟩

/-- A revoked owner cannot authorize data, notifications or watches.
An already installed watch may still be removed. -/
def Action.cleanup : Action lim → Bool
  | .unwatch | .sharedCleanup => true
  | _ => false

namespace State

/-! ## Reply serials (review/PLAN.md §8a)

Only the focus barrier waits for a reply. The lower bound in the
deletion phase orders events and cannot intercept a server reply. -/

private def waiting (t : Transfer lim) : Option Nat :=
  match t.phase with
  | .waiting n _ => some n
  | _ => none

/-- Absolute serial that can advance the active sender on a matching reply. -/
def Claims (s : State lim) (n : Nat) : Prop := s.active.bind waiting = some n

/-- No serial is reserved at startup. -/
theorem empty_no_claim (n : Nat) : ¬ (empty (lim := lim)).Claims n := by
  intro h
  contradiction

variable {s t : State lim} {n : Nat}

private theorem update_claim {f : Transfer lim → Option (Transfer lim)}
    (kept : ∀ x, (f x).bind waiting = some n → waiting x = some n) :
    (s.update f).Claims n → s.Claims n := by
  simp only [Claims,update]
  cases s.active with
  | none => exact id
  | some x => exact kept x

private theorem revoked (x : Transfer lim) : (revoke x).bind waiting ≠ some n := by
  unfold revoke
  split <;> intro h <;> contradiction

/-- Sharing an event mask does not affect reply matching. -/
theorem claims_share {window} : (s.share window).Claims n ↔ s.Claims n := by
  simp only [Claims,share,update]
  cases s.active <;> rfl

/-- Cancelling removes every outstanding reply claim, even during cleanup. -/
theorem cancel_no_claim : ¬ s.cancel.Claims n := by
  simp only [cancel,Claims,update]
  cases s.active with
  | none => exact nofun
  | some x => exact revoked x

/-- A fault of one requestor cannot add a serial to the remaining peer. -/
theorem claims_leave {peer gone} : (s.leave peer gone).Claims n → s.Claims n := by
  apply update_claim
  intro x
  split
  · exact id
  split
  · exact nofun
  exact fun h => False.elim (revoked x h)

/-- A retired owner may lose the active sender but cannot add a reply. -/
theorem claims_prune {ids} : (s.prune ids).Claims n → s.Claims n := by
  unfold prune
  apply update_claim
  intro x
  split
  · exact id
  exact fun h => False.elim (revoked x h)

/-- Ownership and generation changes on actual writes only revoke claims. -/
theorem claims_issued {ids op} : (s.issued ids op).Claims n → s.Claims n := by
  unfold issued
  split
  · intro h
    apply claims_prune (ids := ids)
    revert h
    apply update_claim
    intro x
    split
    · exact fun bad => False.elim (revoked x bad)
    exact id
  · exact claims_prune

private theorem enqueue_claim {a} (ok : s.enqueue a = .ok t) : t.Claims n → s.Claims n := by
  unfold enqueue at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact id) | (cases ok; exact nofun)

private theorem deletion_claim {serial window property} :
    (s.deletion serial window property).Claims n → s.Claims n := by
  apply update_claim
  intro x
  simp only [Id.run,pure]
  repeat' split
  all_goals first | exact id | exact fun h => False.elim (revoked x h) | (intro h; contradiction)

/-- An incoming selection request or event never introduces a reply serial. -/
theorem claims_observe {info ids seq e r next}
    {decoded : ServerEvent.read lim r = .ok (e,next)}
    (ok : s.observe info ids seq e decoded = .ok t) : t.Claims n → s.Claims n := by
  simp only [observe,pure,Except.pure] at ok
  repeat' split at ok
  all_goals try first
    | exact enqueue_claim ok
    | (cases ok; exact id)
    | (cases ok; exact deletion_claim)
    | (cases ok; exact claims_leave)
  cases ok
  apply update_claim
  intro x
  split
  · exact fun bad => False.elim (revoked x bad)
  exact id

/-- A delivery consumes a claim or leaves it in place. Errors clear the peer. -/
theorem claims_delivered {d seq r next}
    {decoded : Sequence.State.read seq lim r = .ok (d,next)} :
    (s.delivered d decoded).Claims n → s.Claims n := by
  unfold delivered
  split
  · exact fun h => False.elim (empty_no_claim n h)
  apply update_claim
  intro x
  repeat' split
  all_goals first | exact id | exact nofun

private theorem same_active {f : Transfer lim → Option (Transfer lim)}
    (same : s.active.bind f = s.active) : s.update f = s := by
  cases s
  simp only [update]
  congr 1

/-- An unrelated reply leaves every part of the sender untouched. -/
theorem delivered_unclaimed {d : Sequence.Delivery} {seq : Sequence.State} {r next reply}
    (decoded : seq.read lim r = .ok (d,next)) (ok : d.response = .reply reply)
    (free : ¬ s.Claims d.state.acknowledged) : s.delivered d decoded = s := by
  simp only [delivered,ok]
  apply same_active
  simp only [Claims] at free
  cases h : s.active <;> rw [h] at free
  · rfl
  · rename_i x
    simp only [Option.bind,waiting] at free
    simp only [Option.bind]
    cases phase : x.phase <;> simp only [phase] at free ⊢ <;> try rfl
    simp_all

/-- An owner decision can prepare writes but cannot anticipate a future serial. -/
theorem claims_answer {cache caps owner board}
    (ok : s.answer cache caps owner board = .ok t) : t.Claims n → s.Claims n := by
  simp only [answer,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; apply update_claim; intro x h; contradiction)

private theorem active_claim {serial step} (ok : s.activeStep? serial = some step) :
    step.after.Claims n → n = serial ∧ step.action = .check := by
  cases ha : s.active <;> simp only [activeStep?,ha,bind,Option.bind,pure] at ok
  · contradiction
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals repeat' split
  all_goals simp only [Claims,update,ha,Option.bind,waiting,Option.some.injEq,
    reduceCtorEq,false_implies,eq_comm,and_true]
  exact id

/-- Only the committed active step can add its allocated serial.
A concurrent refusal may instead retain the earlier active claim. -/
theorem claims_step_check {serial step} (ok : s.step? serial = some step) :
    step.after.Claims n → s.Claims n ∨ (n = serial ∧ step.action = .check) := by
  simp only [step?,pure] at ok
  split at ok
  · rename_i found
    cases ok
    exact fun h => .inr (active_claim found h)
  split at ok
  · contradiction
  cases ok
  exact Or.inl

/-- Every outstanding serial is inherited or allocated by this very step. -/
theorem claims_step {serial step} (ok : s.step? serial = some step) :
    step.after.Claims n → s.Claims n ∨ n = serial :=
  fun h => (claims_step_check ok h).imp_right And.left

/-- A server error clears outstanding authority along with the entire sender. -/
theorem delivered_error {d : Sequence.Delivery} {seq : Sequence.State} {r next err}
    (decoded : seq.read lim r = .ok (d,next)) (bad : d.response = .error err) :
    s.delivered d decoded = empty := by simp only [delivered,bad]

/-- A delivery at the exact focus barrier retires the claim.
An earlier peer error would already have removed the claim. -/
theorem delivered_focus {d : Sequence.Delivery} {seq : Sequence.State} {r next}
    (decoded : seq.read lim r = .ok (d,next)) (kind : d.entry.reply = some .getInputFocus)
    (claimed : s.Claims d.state.acknowledged) : ¬ (s.delivered d decoded).Claims n := by
  cases response : d.response with
  | error _ => rw [delivered_error decoded response]; exact empty_no_claim _
  | reply _ =>
    simp only [delivered,response,Claims,update] at claimed ⊢
    cases active : s.active <;> rw [active] at claimed
    · contradiction
    · rename_i x
      simp only [Option.bind,waiting] at claimed ⊢
      cases phase : x.phase <;> simp [phase,kind] at claimed ⊢
      simp [claimed,waiting]

end State

end SelectionPeer
end LeanGtk.X11
