import LeanGtk.Backend.X11.Client
import LeanGtk.App.WindowRoster

/-! # X11 selection wire transactions (Plan.md §3.7, §4.10 B-3–B-7)

[ICCCM §§2.1–2.7](https://www.x.org/releases/X11R7.7/doc/xorg-docs/icccm/icccm.html).
One bounded application transaction, one undrained result, two independently
confirmed owners and the client's bounded peer state share the same serial
queue. Use a fresh unmapped InputOnly window for each remote read. A late
property on an abandoned window cannot be confused with a newer conversion.
Destroy it and fence retirement even on refusal, expiry or malformed data.

Only the host, after the command activation check, may submit claims. An X
timestamp comes from a real PropertyNotify and is used for protocol ordering
only. The monotone host clock controls expiry. An error for a request to the
window of another program, such as BadWindow after the requestor closed, ends
that transfer only (`Client.State.receivePeers`); the ownership and the text
stay. Any other matched X error still closes the entire client under the
existing lifetime contract. A voluntary refusal is a local task failure.
-/

namespace LeanGtk.X11.SelectionWire
open Wire Clipboard Selection
open Ids (Handle)
open WindowRoster (Owner)

variable {lim : Limits}

/-- One host operation, submitted under a live application generation. -/
inductive Command (lim : Limits) where
  | claim (data : Payload lim)
  | read (target : Target := .utf8)

/-- The text to offer, for a claim. -/
def Command.text? : Command lim → Option (Payload lim)
  | .claim p => some p
  | .read _ => none

/-- Only the validated assembly from Receiver.step or a checked local snapshot
can supply text. A claim is reported only after GetSelectionOwner confirms it. -/
inductive Value (lim : Limits) where
  | owned
  | text (payload : Payload lim)
  | targets (offersUtf8 : Bool)

/-- Return exactly one response to the submitting owner, including on failure. -/
structure Completion (lim : Limits) where
  owner : Owner
  tag : Nat
  channel : Channel
  result : Result (Value lim)

private structure Holding (lim : Limits) where
  window : Handle
  serial : Nat
  time : UInt32
  payload : Payload lim

private structure Names extends Selection.Atoms where
  stamp : UInt32
  data : UInt32

/-- Lazy discovery preserves the ordinary window handshake and avoids creating
atoms for sessions that never use selections. -/
def names : List ByteArray :=
  Selection.atomNames ++ ["_LEANGTK_SELECTION_TIME".toUTF8,"_LEANGTK_SELECTION_DATA".toUTF8]

private def resolve (c : Client.State lim) : Option Names := do
  let [a,b,d,e,f,g] ← names.mapM c.atoms.lookup | none
  let ids := [a,b,d,e,f,g]
  guard (ids.all (· > 68) && decide ids.Nodup)
  return ⟨⟨a,b,d,e⟩,f,g⟩

private inductive Phase (lim : Limits) where
  | intern (name : ByteArray)
  | create (atoms : Names) (target : Target)
  | timestamp (atoms : Names)
  | set (atoms : Names) (time : UInt32)
  | verify (time : UInt32) (setSerial : Nat) (selection : UInt32)
  | convert (time : UInt32) (receiver : Receiver lim)
  | read (receiver : Receiver lim) (change : Change)
  | chunk (receiver : Receiver lim)

private structure Task (lim : Limits) where
  owner : Owner
  tag : Nat
  channel : Channel
  window : Handle
  command : Command lim
  expires : Nat
  phase : Phase lim
  requestor : Option Handle := none
  serial : Option Nat := none

private inductive Cleanup where
  | destroy (window : Handle)
  | fence

/-- Connection-local selection state. All payloads carry the connection limits.
Further submissions must wait until the previous result is consumed. -/
structure State (lim : Limits) where
  now : Nat := 0
  completion : Option (Completion lim) := none
  private clipboard : Option (Holding lim) := none
  private primary : Option (Holding lim) := none
  private task : Option (Task lim) := none
  private cleanup : Option Cleanup := none
  private sending : Option (Handle × Nat) := none

namespace State

private def held (s : State lim) : Channel → Option (Holding lim)
  | .clipboard => s.clipboard
  | .primary => s.primary

private def _root_.LeanGtk.X11.SelectionWire.Value.contents : Value lim → List ByteArray
  | .text p => [p.bytes]
  | _ => []

private def _root_.LeanGtk.X11.SelectionWire.Phase.contents : Phase lim → List ByteArray
  | .convert _ r | .read r _ | .chunk r => [r.bytes]
  | _ => []

private def _root_.LeanGtk.X11.SelectionWire.Completion.contents (c : Completion lim) : List ByteArray :=
  match c.result with
  | .ok v => v.contents
  | .error _ => []

/-- The bytes of texts that this side keeps: an answer that nobody took yet, the text that this program
offers in the clipboard and as the selection, and for one transfer the text to offer and the one that comes. -/
def contents (s : State lim) : List ByteArray :=
  (s.completion.map (·.contents)).getD [] ++ s.clipboard.toList.map (·.payload.bytes) ++
    s.primary.toList.map (·.payload.bytes) ++
    ((s.task.bind (·.command.text?)).toList.map (·.bytes) ++ (s.task.map (·.phase.contents)).getD [])

/-- There are at most five, and each is within the limit of the clipboard. -/
theorem contents_few (s : State lim) : s.contents.length ≤ 5 ∧ ∀ b ∈ s.contents, b.size ≤ lim.clipboard := by
  let Few (l : List ByteArray) (n : Nat) := l.length ≤ n ∧ ∀ b ∈ l, b.size ≤ lim.clipboard
  have join {a b : List ByteArray} {m n : Nat} (x : Few a m) (y : Few b n) : Few (a ++ b) (m+n) :=
    ⟨by rw [List.length_append]; exact Nat.add_le_add x.1 y.1,
      fun c h => (List.mem_append.mp h).elim (x.2 c) (y.2 c)⟩
  have hold (h : Option (Holding lim)) : Few (h.toList.map (·.payload.bytes)) 1 := by
    cases h with
    | none => exact ⟨Nat.zero_le _,nofun⟩
    | some h => exact ⟨Nat.le_refl _,by simpa using h.payload.bounded⟩
  have text (h : Option (Payload lim)) : Few (h.toList.map (·.bytes)) 1 := by
    cases h with
    | none => exact ⟨Nat.zero_le _,nofun⟩
    | some h => exact ⟨Nat.le_refl _,by simpa using h.bounded⟩
  have phase (t : Option (Task lim)) : Few ((t.map (·.phase.contents)).getD []) 1 := by
    cases t with
    | none => exact ⟨Nat.zero_le _,nofun⟩
    | some t =>
      show Few t.phase.contents 1
      cases t.phase <;> first
        | exact ⟨Nat.zero_le _,nofun⟩
        | exact ⟨Nat.le_refl _,by simpa [Phase.contents] using Selection.Receiver.bounded _⟩
  have answer (c : Option (Completion lim)) : Few ((c.map (·.contents)).getD []) 1 := by
    cases c with
    | none => exact ⟨Nat.zero_le _,nofun⟩
    | some c =>
      show Few c.contents 1
      unfold Completion.contents
      split
      · rename_i v _
        cases v <;> first
          | exact ⟨Nat.zero_le _,nofun⟩
          | exact ⟨Nat.le_refl _,by simpa [Value.contents] using Payload.bounded _⟩
      · exact ⟨Nat.zero_le _,nofun⟩
  exact join (join (join (answer _) (hold _)) (hold _)) (join (text _) (phase _))

/-- The generation known to own this channel on this connection. -/
def owner? (s : State lim) (ch : Channel) : Option Handle := (s.held ch).map (·.window)

private def put (s : State lim) (ch : Channel) (value : Option (Holding lim)) : State lim :=
  match ch with
  | .clipboard => {s with clipboard := value}
  | .primary => {s with primary := value}

/-- No other command, completion or cleanup is occupying the single slot. -/
def available (s : State lim) : Bool :=
  s.task.isNone && s.completion.isNone && s.cleanup.isNone

/-- Do not allocate a second top level between the requestor ID probe and create. -/
def reserving (s : State lim) : Bool :=
  s.task.any fun t => t.requestor.isNone && match t.command with
    | .read _ => true
    | _ => false

private def finish (s : State lim) (t : Task lim) (v : Result (Value lim)) : State lim :=
  {s with
    completion := some ⟨t.owner,t.tag,t.channel,v⟩
    task := none, cleanup := t.requestor.map Cleanup.destroy}

private def next (s : State lim) (t : Task lim) (p : Phase lim) : State lim :=
  {s with task := some {t with phase := p,serial := none}}

private def discover (s : State lim) (t : Task lim) (c : Client.State lim) : State lim :=
  match names.find? (fun name => (c.atoms.lookup name).isNone) with
  | some name => s.next t (.intern name)
  | none =>
    match resolve c with
    | none => s.finish t (.error (.protocol "X11" "invalid selection atom bindings"))
    | some a => match t.command with
      | .claim _ => s.next t (.timestamp a)
      | .read target => s.next t (.create a target)

/-- Submit after checking the roster and the clipboard activation. The time
budget includes atom discovery and all chunks. A busy slot or an exhausted ID
grant fails before committing any conversion. -/
def submit (s : State lim) (c : Client.State lim) (owner : Owner) (window : Handle)
    (tag : Nat) (ch : Channel) (command : Command lim) : Result (State lim) := do
  if !s.available then throw (.invalidArgument "selection transaction busy")
  if c.closed || !c.ids.live window || window.kind != .window then
    throw (.notFound "selection window")
  let t : Task lim := ⟨owner,tag,ch,window,command,s.now + lim.activationWindow,
    .intern .empty,none,none⟩
  if let .read target := command then
    if let some h := s.held ch then
      if c.ids.live h.window then
        return s.finish t (.ok (match target with
          | .utf8 => .text h.payload
          | .targets => .targets true))
    let _ ← c.ids.create c.seq.next .window
  let missing := names.filter fun name => (c.atoms.lookup name).isNone
  lim.check .eventQueue (c.atoms.entries.length + missing.length)
  lim.check .displayReply (Atoms.nameBytes c.atoms.entries c.atoms.pending +
    missing.foldl (fun acc name => acc + name.size) 0)
  return s.discover t c

private theorem discover_busy (s : State lim) (t : Task lim) (c : Client.State lim) :
    (s.discover t c).available = false := by
  unfold discover
  split
  · rfl
  split
  · rfl
  split <;> rfl

/-- Every accepted transaction consumes an available slot. Even an immediate
local paste or discovery failure leaves a completion to be collected. -/
theorem submit_busy {s w : State lim} {c : Client.State lim} {owner : Owner}
    {window : Handle} {tag : Nat} {ch : Channel} {command : Command lim}
    (ok : s.submit c owner window tag ch command = .ok w) :
    s.available = true ∧ w.available = false := by
  simp only [submit,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try contradiction
  rename_i ready
  refine ⟨by simpa using ready,?_⟩
  split at ok <;> try contradiction
  repeat' first | contradiction | (cases ok; first | rfl | apply discover_busy) | split at ok

/-- The earliest host wakeup needed to expire an incomplete conversion. -/
def deadline (s : State lim) : Option Nat :=
  match s.task,s.sending with
  | some t,some (_,n) => some (min t.expires n)
  | some t,none => some t.expires
  | none,some (_,n) => some n
  | none,none => none

/-- Monotone nanoseconds. Expiry is absolute so zero-progress traffic cannot
keep the transfer alive. Cancellation retains a required peer mask reset. -/
def tick (s : State lim) (c : Client.State lim) (now : Nat) : State lim × Client.State lim :=
  let s := {s with now := max s.now now}
  let s := match s.task with
    | some t => if t.expires ≤ s.now then
        s.finish t (.error (.protocol "X11" "selection timed out")) else s
    | none => s
  if s.sending.any (fun p => p.2 ≤ s.now) then
    ({s with sending := none},c.cancelSelection)
  else (s,c)

/-- Revoke the closing owner's commands, channels and outgoing stream before
the corresponding resource release can enter the wire queue. -/
def revoke (s : State lim) (c : Client.State lim) (h : Handle) : State lim × Client.State lim :=
  let s := match s.task with
    | some t => if t.window == h then s.finish t (.error (.notFound "selection owner closed")) else s
    | none => s
  let s := {s with clipboard := s.clipboard.filter (·.window != h),
                   primary := s.primary.filter (·.window != h)}
  if s.sending.any (·.1 == h) then ({s with sending := none},c.cancelSelection) else (s,c)

/-- On terminal loss the server releases every XID. Complete the pending
task with failure even if no further packets can be submitted. -/
def disconnect (s : State lim) : State lim :=
  let failed := s.task.map fun t =>
    (⟨t.owner,t.tag,t.channel,.error (.protocol "X11" "selection disconnected")⟩ : Completion lim)
  {now := s.now,completion := failed <|> s.completion}

/-- The claim with this serial never reached the server: the host refused to start its request
and sent `blank` in its place. End the transaction before the verification is sent. An answer that
names our window would come from an earlier claim. -/
def withdraw (s : State lim) (serial : Nat) : State lim :=
  match s.task with
  | some t => match t.phase with
    | .verify _ sent _ =>
      if sent == serial then s.finish t (.error Cmd.denied) else s
    | _ => s
  | none => s

private def response (s : State lim) (c : Client.State lim) (t : Task lim)
    (serial : Nat) (data : ReplyData) : State lim := Id.run do
  if t.serial != some serial then return s
  match t.phase,data with
  | .intern _,.atom _ => return s.discover t c
  | .verify time setSerial _,.selectionOwner id =>
    let .claim payload := t.command | return s
    if id != t.window.id then return s.finish t (.error (.notFound "selection ownership denied"))
    let next := s.put t.channel (some ⟨t.window,setSerial,time,payload⟩)
    return next.finish t (.ok .owned)
  | .read receiver change,.property .. =>
    match receiver.step receiver.id change data with
    | .error err => return s.finish t (.error err)
    | .ok (.more next ..) => return {s with task := some {t with phase := .chunk next}}
    | .ok (.done (.text p) _) => return s.finish t (.ok (.text p))
    | .ok (.done (.targets found) _) => return s.finish t (.ok (.targets found))
  | _,_ => return s

private def event (s : State lim) (t : Task lim) (h : Handle) (n : Nat)
    (e : ServerEvent) : State lim := Id.run do
  let some floor := t.serial | return s
  if n < floor || h != t.requestor.getD t.window then return s
  match t.phase,e.data with
  | .timestamp a,.property _ atom time false =>
    if e.sent || atom != a.stamp then return s
    match t.command with
    | .claim _ => return s.next t (.set a time)
    | .read target =>
      match Receiver.start lim a.toAtoms ⟨t.channel,target,h.id,a.data⟩ with
      | .error err => return s.finish t (.error err)
      | .ok r => return s.next t (.convert time r)
  | .convert time r,.selectionNotify atTime _ selection target prop =>
    if time != atTime || selection != r.atoms.selection t.channel ||
        target != r.atoms.target r.id.target then return s
    if prop == 0 then return s.finish t (.error (.notFound "selection refused"))
    if prop != r.id.property then return s
    return s.next t (.read r .notify)
  | .chunk r,.property _ atom _ false =>
    if e.sent || atom != r.id.property then return s
    return s.next t (.read r .chunk)
  | _,_ => return s

private def clear (s : State lim) (c : Client.State lim) (h : Handle) (n : Nat)
    (e : ServerEvent) : State lim := Id.run do
  let .selectionClear _ _ selection := e.data | return s
  if e.sent then return s
  let some a := resolve c | return s
  let some ch := [Channel.primary,.clipboard].find? (a.selection · == selection) | return s
  let some old := s.held ch | return s
  if old.window != h || n < old.serial then return s
  return s.put ch none

private def board (s : State lim) (c : Client.State lim) (a : SelectionPeer.Address lim) :
    Option (Selection.Board lim) := do
  let names ← resolve c
  let ch ← [Channel.primary,.clipboard].find? (names.selection · == a.selection)
  let h ← s.held ch
  guard (h.window == a.owner && h.serial ≤ a.serial &&
    (a.time == 0 || (a.time - h.time) < 0x80000000))
  return ({} : Selection.Board lim).set ch (some h.payload)

/-- Observe a decoded packet before keyboard mapping deferral. Selection
traffic never becomes a key, TextEvent or ordinary application message. -/
def receive (s : State lim) (c : Client.State lim) (msg : Client.Message) :
    Result (State lim × Client.State lim) := do
  let s := match msg with
    | .response d => match d.response,s.task with
      | .reply r,some t => s.response c t d.state.acknowledged r.data
      | _,_ => s
    | .window h n e =>
      let next := s.clear c h n e
      match next.task with
      | none => next
      | some t => next.event t h n e
    | _ => s
  let s := if c.peers.count == 0 then {s with sending := none} else s
  let some a := c.peers.request? | return (s,c)
  let c ← c.answerSelection a.owner (s.board c a)
  return ({s with sending := some (a.owner,s.now + lim.activationWindow)},c)

end State

/-- Identity retained while waiting to issue GetSelectionOwner. The set
serial differs from the verification serial. Only the application clipboard
claim can authorize a desktop write, never a primary selection or read. -/
def State.claim? (s : State lim) (serial : Nat) : Option (Owner × Nat × Payload lim) := do
  let task ← s.task
  let .verify _ sent _ := task.phase | none
  guard (sent == serial && task.serial.isNone && task.channel == .clipboard)
  let .claim payload := task.command | none
  return (task.owner,task.tag,payload)

/-- NoOperation with the length of this request. It has no reply and no error, and takes one
sequence number like the request it stands for. Of the original only the length field stays: two
bytes, or six in the extended form, where the first two are zero. -/
def blank (packet : ByteArray) : ByteArray :=
  let long := packet[2]? == some 0 && packet[3]? == some 0
  ⟨Array.ofFn (n := packet.size) fun i =>
    if i.val = 0 then 127
    else if i.val = 2 ∨ i.val = 3 ∨ (long = true ∧ 4 ≤ i.val ∧ i.val < 8) then packet[i] else 0⟩

theorem blank_size (packet : ByteArray) : (blank packet).size = packet.size :=
  Array.size_ofFn

private theorem blank_get {packet : ByteArray} {i : Nat} (h : i < (blank packet).size) :
    (blank packet)[i] = if i = 0 then 127
      else if i = 2 ∨ i = 3 ∨ ((packet[2]? == some 0 && packet[3]? == some 0) = true ∧ 4 ≤ i ∧ i < 8)
        then packet[i]'(by rw [blank_size] at h; exact h) else 0 :=
  Array.getElem_ofFn _

private theorem short_length {n : UInt16} (pos : 1 ≤ n.toNat) :
    ¬ (n.toUInt8 = 0 ∧ (n>>>8).toUInt8 = 0) := by
  rintro ⟨lo,hi⟩
  have lo := congrArg UInt8.toNat lo
  have hi := congrArg UInt8.toNat hi
  have := n.toNat_lt
  simp [Nat.shiftRight_eq_div_pow] at lo hi
  omega

/-- For a framed request the replacement is the encoding of NoOperation with the same length field
and a body of zeros. -/
theorem blank_frame (op detail : UInt8) (l : Wire.Request.Length) (body : ByteArray)
    {caps : Wire.Request.Caps} (fits : l.Fits caps) :
    blank ((Wire.Request.header op detail l).bytes ++ body) =
      (Wire.Request.header 127 0 l).bytes ++ Wire.Request.zeros body.size := by
  have sizes : ∀ o d, (Wire.Request.header o d l).bytes.size = l.headerSize :=
    fun o d => Wire.Request.header_size o d l
  have zero : (Wire.Request.zeros body.size).size = body.size := Array.size_replicate ..
  have at_front : ∀ k, k < l.headerSize → ((Wire.Request.header op detail l).bytes ++ body)[k]? =
      (Wire.Request.header op detail l).bytes[k]? := by
    intro k low
    have a : k < (Wire.Request.header op detail l).bytes.size := by rw [sizes]; exact low
    have b : k < ((Wire.Request.header op detail l).bytes ++ body).size := by
      rw [ByteArray.size_append]; omega
    simp only [getElem?_def,a,b,↓reduceDIte,ByteArray.getElem_append_left a]
  have form : (((Wire.Request.header op detail l).bytes ++ body)[2]? == some 0 &&
      ((Wire.Request.header op detail l).bytes ++ body)[3]? == some 0) = decide (l.headerSize = 8) := by
    cases l with
    | standard n =>
      rw [at_front 2 (by simp [Wire.Request.Length.headerSize]),
        at_front 3 (by simp [Wire.Request.Length.headerSize])]
      have h := short_length fits.1
      change (some n.toUInt8 == some 0 && some (n>>>8).toUInt8 == some 0) = false
      simpa using h
    | big n =>
      rw [at_front 2 (by simp [Wire.Request.Length.headerSize]),
        at_front 3 (by simp [Wire.Request.Length.headerSize])]
      rfl
  apply ByteArray.ext_getElem
  · rw [blank_size,ByteArray.size_append,ByteArray.size_append,sizes,sizes,zero]
  intro i h₁ h₂
  rw [blank_get,form]
  by_cases front : i < l.headerSize
  · rw [ByteArray.getElem_append_left (by rw [sizes]; exact front),
      ByteArray.getElem_append_left (by rw [sizes]; exact front)]
    cases l with
    | standard n =>
      have : i < 4 := front
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      all_goals rfl
    | big n =>
      have : i < 8 := front
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      all_goals rfl
  · have outside : ¬ (i = 2 ∨ i = 3 ∨ decide (l.headerSize = 8) = true ∧ 4 ≤ i ∧ i < 8) := by
      cases l <;> simp only [Wire.Request.Length.headerSize] at front ⊢ <;> simp <;> omega
    have first : i ≠ 0 := by
      cases l <;> simp only [Wire.Request.Length.headerSize] at front <;> omega
    rw [ite_eq_right first,ite_eq_right outside,ByteArray.getElem_append_right (by rw [sizes]; omega)]
    simp [Wire.Request.zeros,ByteArray.getElem_eq_getElem_data]

/-- The stream stays in step. A server that reads the original as one request of `4*l.units` bytes
reads the replacement as one request, NoOperation, of the same bytes, in either length form. -/
theorem blank_framed {caps : Wire.Request.Caps} {r : Wire.WindowRequest} {b : ByteArray}
    (ok : r.encode lim caps = .ok b) :
    ∃ l, Wire.Request.readHeader b = .ok ⟨r.fields.opcode,r.fields.detail,l⟩ ∧
      Wire.Request.readHeader (blank b) = .ok ⟨127,0,l⟩ ∧ l.Fits caps ∧
      b.size = 4*l.units ∧ (blank b).size = 4*l.units := by
  unfold Wire.WindowRequest.encode at ok
  split at ok <;> try contradiction
  rw [Wire.Fields.encode_eq] at ok
  obtain ⟨l,plan,rfl,size⟩ := Wire.Request.encoded _ _ _ _ ok
  obtain ⟨_,fits,_,_⟩ := Wire.Request.plan_ok _ _ _ _ _ plan
  refine ⟨l,Wire.Request.read_header _ _ _ _ caps fits,?_,fits,size,by rw [blank_size]; exact size⟩
  rw [blank_frame _ _ _ _ fits]
  exact Wire.Request.read_header _ _ _ _ caps fits

/-- Classify the operation actually enqueued. A forced synchronization
packet and the later GetSelectionOwner are both ordinary writes. -/
def setsOwner (sent : Sequence.Sent) : Bool :=
  sent.entry.opcode == WindowRequest.opcode (.setSelectionOwner 0 0 0)

private structure Plan (lim : Limits) where
  request : WindowRequest
  auth : List Handle
  commit : Client.Write lim → Result (State lim)

private def plan (s : State lim) (c : Client.State lim) : Option (Plan lim) := do
  match s.cleanup with
  | some (.destroy h) =>
    return ⟨.destroyWindow h.id,[h],fun _ => .ok {s with cleanup := some .fence}⟩
  | some .fence =>
    return ⟨.getInputFocus,[],fun _ => .ok {s with cleanup := none}⟩
  | none => pure ()
  let t ← s.task
  guard t.serial.isNone
  let h := t.requestor.getD t.window
  let wait := fun w : Client.Write lim =>
    Except.ok (ε := Error) {s with task := some {t with serial := some w.out.sent.serial}}
  match t.phase with
  | .intern name => return ⟨.internAtom false name,[],wait⟩
  | .create a _ =>
    let op := WindowRequest.createWindow 0 0 c.choice.screen.root 0 0 1 1 0 2 0
      (.ofList 0x800 [0x400000])
    return ⟨op,[],fun w => do
      let some requestor := w.created | throw (.protocol "X11" "missing selection requestor")
      return s.next {t with requestor := some requestor} (.timestamp a)⟩
  | .timestamp a =>
    return ⟨.changeProperty 0 h.id a.stamp 31 8 .empty,[h],wait⟩
  | .set a time =>
    let selection := a.selection t.channel
    return ⟨.setSelectionOwner h.id selection time,[h],fun w =>
      .ok ((s.put t.channel none).next t (.verify time w.out.sent.serial selection))⟩
  | .verify _ _ selection => return ⟨.getSelectionOwner selection,[],wait⟩
  | .convert time r =>
    return ⟨.convertSelection h.id (r.atoms.selection t.channel)
      (r.atoms.target r.id.target) r.id.property time,[h],wait⟩
  | .read r _ =>
    let words := min 0xffffffff (min ((lim.displayReply - 32) / 4)
      ((max 4 lim.clipboard + 3) / 4))
    return ⟨.getProperty true h.id r.id.property 0 0 words.toUInt32,[h],wait⟩
  | .chunk _ => none

/-- A queued packet originates either in the ordinary resource guard or in
the scoped selection peer machine. Both paths include synchronization. -/
def Submitted (c next : Client.State lim) (sent : Sequence.Sent) : Prop :=
  (∃ op auth w, c.issue (.window op) auth 0 = .ok (some w) ∧ next = w.state ∧ sent = w.out.sent) ∨
  (∃ w, c.issueSelection 0 = .ok (some w) ∧ next = w.state ∧ sent = w.sent)

/-- Exact typed operation for an ownership frame on the shared connection. -/
def Ownership (c next : Client.State lim) (sent : Sequence.Sent) : Prop :=
  ∃ window selection time auth w,
    c.issue (.window (.setSelectionOwner window selection time)) auth 0 = .ok (some w) ∧
    next = w.state ∧ sent = w.out.sent ∧ sent.entry.sync = false ∧
    (WindowRequest.setSelectionOwner window selection time).encode lim c.caps = .ok sent.bytes

private theorem window_opcode {c : Client.State lim} {op auth w}
    (issued : c.issue (.window op) auth 0 = .ok (some w))
    (normal : w.out.sent.entry.sync = false) : w.out.sent.entry.opcode = op.opcode := by
  have ok := (c.issue_ok _ _ _ _ issued).2.1
  obtain ⟨actual,filled,code⟩ := Resources.issue_window_opcode ok normal
  rw [(Sequence.State.issue_push (Resources.issue_ok _ _ _ _ _ _ _ _ ok).1).2.2 normal,filled]
  exact code

private theorem owner_opcode {op : WindowRequest} (h : op.opcode = 22) :
    ∃ w a t, op = .setSelectionOwner w a t := by
  cases op <;> simp [WindowRequest.opcode] at h
  exact ⟨_,_,_,rfl⟩

private theorem peer_opcode (addr : SelectionPeer.Address lim) (action : SelectionPeer.Action lim) :
    ((action.operation addr).pending 0).opcode ≠ 22 := by
  cases action <;> simp [SelectionPeer.Action.operation,Sequence.Operation.pending,WindowRequest.opcode]

private theorem barrier_opcode : Sequence.barrier.opcode ≠ 22 := by decide

private theorem peer_not_owner {c : Client.State lim} {w}
    (issued : c.issueSelection 0 = .ok (some w)) : w.sent.entry.opcode ≠ 22 := by
  obtain ⟨_,_,_,step,_,_,_,ok,_⟩ := c.issueSelection_ok _ _ issued
  cases normal : w.sent.entry.sync
  · rw [(Sequence.State.issue_push ok).2.2 normal]
    exact peer_opcode step.address step.action
  · rw [(Sequence.State.issue_push ok).2.1 normal]
    exact barrier_opcode

/-- Peer replies, barriers and verification reads cannot be mistaken for a claim.
Every actual SetSelectionOwner in the selection queue is marked. -/
theorem Submitted.sets_iff {c next : Client.State lim} {sent : Sequence.Sent}
    (h : Submitted c next sent) : setsOwner sent = true ↔ Ownership c next sent := by
  unfold setsOwner
  rw [beq_iff_eq]
  constructor
  · intro marked
    rcases h with ⟨op,auth,w,issued,rfl,rfl⟩ | ⟨w,issued,rfl,rfl⟩
    · have ok := (c.issue_ok _ _ _ _ issued).2.1
      cases normal : w.out.sent.entry.sync
      · rw [window_opcode issued normal] at marked
        obtain ⟨_,_,_,rfl⟩ := owner_opcode marked
        exact ⟨_,_,_,_,_,issued,rfl,rfl,normal,Resources.issue_owner ok normal⟩
      · rw [(Sequence.State.issue_push (Resources.issue_ok _ _ _ _ _ _ _ _ ok).1).2.1 normal] at marked
        exact (barrier_opcode marked).elim
    · exact (peer_not_owner issued marked).elim
  · rintro ⟨win,a,t,auth,w,issued,_,rfl,normal,_⟩
    rw [window_opcode issued normal]
    rfl

/-- The caller commits both state transitions when queuing the entire packet. -/
structure Write (c : Client.State lim) where
  state : State lim
  client : Client.State lim
  sent : Sequence.Sent
  submitted : Submitted c client sent

/-- Whether either conversion direction has work for the shared serial queue. -/
def State.writable (s : State lim) (c : Client.State lim) : Bool :=
  !c.closed && !c.seq.locked && c.seq.count < Sequence.capacity lim &&
    ((plan s c).isSome || (c.peers.step? c.seq.next).isSome)

/-- Prioritize the finite local transition, then a peer response while waiting
for the next inbound packet. A forced barrier commits no application progress. -/
def State.poll (s : State lim) (c : Client.State lim) : Result (Option (Write c)) := do
  if !s.writable c then return none
  match plan s c with
  | some job =>
    match issued : c.issue (.window job.request) job.auth 0 with
    | .error err => throw err
    | .ok none => return none
    | .ok (some w) =>
      let state ← if w.retry then pure s else job.commit w
      return some ⟨state,w.state,w.out.sent,.inl ⟨_,_,w,issued,rfl,rfl⟩⟩
  | none =>
    match issued : c.issueSelection 0 with
    | .error err => throw err
    | .ok none => return none
    | .ok (some w) =>
      let state := if w.state.peers.count == 0 then {s with sending := none} else s
      return some ⟨state,w.state,w.sent,.inr ⟨w,issued,rfl,rfl⟩⟩

/-- Both paths preserve sequence provenance and the queue capacity. -/
theorem Write.checked {c : Client.State lim} (w : Write c) :
    w.sent.serial = c.seq.next ∧ w.client.seq = w.sent.state ∧
    w.client.seq.count ≤ lim.eventQueue ∧
    w.client.seq.pending = c.seq.pending ++ [w.sent.entry] := by
  rcases w.submitted with ⟨op,auth,a,h,client,sent⟩ | ⟨a,h,client,sent⟩
  · obtain ⟨_,ok,seq,_⟩ := c.issue_ok _ _ _ _ h
    obtain ⟨enqueue,serial,_⟩ := Resources.issue_ok _ _ _ _ _ _ _ _ ok
    obtain ⟨_,pending,_,_,bound,_⟩ := Sequence.State.issue_ok enqueue
    rw [client,seq,sent]
    exact ⟨serial,rfl,bound,pending⟩
  · obtain ⟨_,_,seq,_,_,_,_,ok,_⟩ := c.issueSelection_ok _ _ h
    obtain ⟨serial,pending,_,_,bound,_⟩ := Sequence.State.issue_ok ok
    rw [client,seq,sent]
    exact ⟨serial,rfl,bound,pending⟩


/-! ## Absolute request serials (review/PLAN.md §8a) -/

namespace State
variable {s t : State lim} {c u : Client.State lim} {n : Nat}

/-- The task's current request serial, including the lower bound kept
for INCR events. Ownership timestamps and peer event watermarks are not
pending conversion requests. -/
def Claims (s : State lim) (n : Nat) : Prop :=
  s.task.bind (·.serial) = some n

theorem claims_empty (n : Nat) : ¬ ({} : State lim).Claims n := by
  simp [Claims]

theorem claims_disconnect (s : State lim) (n : Nat) : ¬ s.disconnect.Claims n := by
  simp [disconnect,Claims]

theorem claims_completion (s : State lim) (n : Nat) :
    ({s with completion := none} : State lim).Claims n ↔ s.Claims n := Iff.rfl

private theorem discover_clear (s : State lim) (task : Task lim) (c : Client.State lim) :
    ¬ (s.discover task c).Claims n := by
  unfold discover
  repeat' split
  all_goals simp [Claims,finish,next]

/-- The task starts without a serial, even for a local completion. -/
theorem claims_submit {owner window tag ch command}
    (ok : s.submit c owner window tag ch command = .ok t) : ¬ t.Claims n := by
  simp only [submit,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' first | contradiction |
    (cases ok; first | apply discover_clear | solve | simp [Claims,finish]) | split at ok

theorem claims_tick (now : Nat) : (s.tick c now).1.Claims n → s.Claims n := by
  simp only [tick]
  repeat' split
  all_goals first | exact id | simp [Claims,finish]

theorem claims_revoke (h : Handle) : (s.revoke c h).1.Claims n → s.Claims n := by
  simp only [revoke]
  repeat' split
  all_goals first | exact id | simp [Claims,finish]

theorem claims_withdraw (serial : Nat) : (s.withdraw serial).Claims n → s.Claims n := by
  simp only [withdraw]
  repeat' split
  all_goals first | exact id | simp [Claims,finish]

private theorem response_claim {task : Task lim} {serial data}
    (current : s.task = some task) : (s.response c task serial data).Claims n → s.Claims n := by
  simp only [response,Id.run]
  repeat' split
  all_goals first | exact id | exact fun h => False.elim (discover_clear _ _ _ h) |
    (change task.serial = some n → s.Claims n; simp [Claims,current]) |
    (intro h; change none = some n at h; contradiction)

private theorem event_claim {task : Task lim} {h seq e} :
    (s.event task h seq e).Claims n → s.Claims n := by
  simp only [event,Id.run]
  repeat' split
  all_goals first | exact id | (intro h; change none = some n at h; contradiction)

private theorem clear_claim {h seq e} :
    (s.clear c h seq e).Claims n → s.Claims n := by
  simp only [clear,Id.run]
  repeat' split
  all_goals first | exact id | (unfold put; split <;> exact id)

theorem claims_receive {msg} (ok : s.receive c msg = .ok (t,u)) :
    t.Claims n → s.Claims n := by
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  case' h_1 =>
    split at ok <;> try contradiction
  all_goals
    cases ok
    split
    all_goals
      repeat' split
      all_goals first
        | exact id
        | exact response_claim (by assumption)
        | exact clear_claim
        | exact fun h => clear_claim (event_claim h)

end State


private theorem plan_claim {s t : State lim} {c : Client.State lim} {job : Plan lim}
    {w : Client.Write lim} {n} (proposal : plan s c = some job) (commit : job.commit w = .ok t) :
    t.Claims n → s.Claims n ∨ n = w.out.sent.serial := by
  cases clean : s.cleanup with
  | some x =>
    cases x <;> simp only [plan,clean] at proposal <;> cases proposal <;> cases commit
    all_goals exact Or.inl
  | none =>
    cases current : s.task with
    | none => simp [plan,clean,current] at proposal
    | some task =>
      cases phase : task.phase <;>
        simp [plan,clean,current,phase,guard,bind,Option.bind,pure] at proposal
      all_goals
        repeat' split at proposal <;> try contradiction
        all_goals cases proposal
        all_goals try simp only [Except.pure] at commit
        all_goals repeat' split at commit <;> try contradiction
        all_goals cases commit
        all_goals intro hit
        all_goals first
          | (change none = some n at hit; contradiction)
          | exact Or.inr (Option.some.inj hit).symm

/-- Only a committed non-retry operation can establish a new request
serial. Synchronization, peer writes and cleanup keep the existing one. -/
theorem State.claims_poll {s : State lim} {c : Client.State lim} {w : Write c} {n}
    (ok : s.poll c = .ok (some w)) :
    w.state.Claims n → s.Claims n ∨ n = w.sent.serial ∧ w.sent.entry.sync = false := by
  simp only [poll,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try solve | cases ok
  split at ok
  · rename_i job proposal
    split at ok <;> try solve | cases ok
    rename_i x issued
    cases sync : x.retry <;> simp only [sync,Bool.false_eq_true,↓reduceIte] at ok
    · split at ok <;> try contradiction
      rename_i state commit
      cases ok
      exact fun h => (plan_claim proposal commit h).imp_right fun eq => ⟨eq,sync⟩
    cases ok
    exact Or.inl
  split at ok <;> try solve | cases ok
  cases ok
  split <;> exact Or.inl


/-- An unrelated response acts exactly like an ignored packet on this
wire. The independent peer reply path still runs and can fail. -/
theorem State.unclaimed_response (s : State lim) (c : Client.State lim) (d : Sequence.Delivery)
    (free : ¬ s.Claims d.state.acknowledged) :
    s.receive c (.response d) = s.receive c .ignored := by
  cases packet : d.response with
  | error => simp only [receive,packet]
  | reply x =>
    cases current : s.task with
    | none => simp only [receive,packet,current]
    | some task =>
      have ne : task.serial ≠ some d.state.acknowledged := by
        simpa only [Claims,current,Option.bind_some] using free
      have unchanged : s.response c task d.state.acknowledged x.data = s := by
        simp only [response,bne_iff_ne.mpr ne,↓reduceIte]
        rfl
      simp only [receive,packet,current,unchanged]


/-! ## The transaction in progress (Plan.md §4.11 C-0)

The task keeps its owner, tag, channel and command from the submission to the end, whatever the
server sends. So a claim that reaches its SetSelectionOwner carries the text it was submitted with. -/

namespace State
variable {s t u : State lim} {c d : Client.State lim}

/-- Who submitted the command in progress, under which tag, and the text if it is a claim. -/
def occupant? (s : State lim) : Option (Owner × Nat × Channel × Option (Payload lim)) :=
  s.task.map fun t => (t.owner,t.tag,t.channel,t.command.text?)

/-- Only a claim sets an owner and verifies it. -/
def Phased (s : State lim) : Prop :=
  ∀ t, s.task = some t → (t.phase matches .set .. | .verify ..) → ∃ p, t.command = .claim p

/-- The second state has the same command in progress, or none. -/
def Follows (s t : State lim) : Prop :=
  (∀ x, t.occupant? = some x → s.occupant? = some x) ∧ (s.Phased → t.Phased)

theorem Follows.refl (s : State lim) : s.Follows s := ⟨fun _ => id,id⟩

theorem Follows.trans (a : s.Follows t) (b : t.Follows u) : s.Follows u :=
  ⟨fun x h => a.1 x (b.1 x h),b.2 ∘ a.2⟩

theorem phased_empty : ({} : State lim).Phased := by intro _ h; contradiction

private theorem follows_same (same : t.task = s.task) : s.Follows t := by
  unfold Follows occupant? Phased
  rw [same]
  exact ⟨fun _ => id,id⟩

private theorem follows_none (gone : t.task = none) : s.Follows t := by
  unfold Follows occupant? Phased
  rw [gone]
  exact ⟨fun _ h => (nomatch h),fun _ _ h => (nomatch h)⟩

/-- A task that only moves to another phase. -/
private theorem follows_move {a b : Task lim} (old : s.task = some a) (new : t.task = some b)
    (same : (b.owner,b.tag,b.channel,b.command) = (a.owner,a.tag,a.channel,a.command))
    (safe : (b.phase matches .set .. | .verify ..) →
      (a.phase matches .set .. | .verify ..) ∨ ∃ p, a.command = .claim p) : s.Follows t := by
  simp only [Prod.mk.injEq] at same
  obtain ⟨o,g,h,k⟩ := same
  unfold Follows occupant? Phased
  rw [old,new]
  refine ⟨fun x eq => by simpa [o,g,h,k] using eq,fun prior _ eq phase => ?_⟩
  cases eq
  rw [k]
  exact (safe phase).elim (prior a rfl) id

private theorem discover_follows {a b : Task lim} (old : s.task = some a)
    (same : (b.owner,b.tag,b.channel,b.command) = (a.owner,a.tag,a.channel,a.command)) :
    s.Follows (s.discover b c) := by
  unfold discover
  split
  · exact follows_move old rfl same (by simp)
  split
  · exact follows_none rfl
  split <;> exact follows_move old rfl same (by simp)

theorem follows_tick (now : Nat) : s.Follows (s.tick c now).1 := by
  simp only [tick]
  repeat' split
  all_goals first | exact follows_same rfl | exact follows_none rfl | (apply follows_same; assumption)

theorem follows_revoke (h : Handle) : s.Follows (s.revoke c h).1 := by
  simp only [revoke]
  repeat' split
  all_goals first | exact follows_same rfl | exact follows_none rfl

theorem follows_disconnect : s.Follows s.disconnect := follows_none rfl

theorem follows_completion : s.Follows {s with completion := none} := follows_same rfl

theorem follows_withdraw (serial : Nat) : s.Follows (s.withdraw serial) := by
  simp only [withdraw]
  repeat' split
  all_goals first | exact .refl _ | exact follows_none rfl

private theorem response_follows {task : Task lim} {serial data} (current : s.task = some task) :
    s.Follows (s.response c task serial data) := by
  simp only [response,Id.run]
  repeat' split
  all_goals first
    | exact .refl _
    | exact follows_none rfl
    | exact discover_follows current rfl
    | exact follows_move current rfl rfl (by simp)

private theorem event_follows {task : Task lim} {h seq e} (current : s.task = some task) :
    s.Follows (s.event task h seq e) := by
  simp only [event,Id.run]
  repeat' split
  all_goals first
    | exact .refl _
    | exact follows_none rfl
    | exact follows_move current rfl rfl (fun _ => .inr ⟨_,by assumption⟩)
    | exact follows_move current rfl rfl (by simp)

private theorem clear_follows {h seq e} : s.Follows (s.clear c h seq e) := by
  simp only [clear,Id.run]
  repeat' split
  all_goals first | exact .refl _ | (unfold put; split <;> exact follows_same rfl)

/-- No packet replaces the command in progress. -/
theorem follows_receive {msg} (ok : s.receive c msg = .ok (t,d)) : s.Follows t := by
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  case' h_1 =>
    split at ok <;> try contradiction
  all_goals
    cases ok
    split
    all_goals
      repeat' split
      all_goals first
        | exact .refl _
        | exact follows_same rfl
        | exact response_follows (by assumption)
        | exact (response_follows (by assumption)).trans (follows_same rfl)
        | exact clear_follows
        | exact clear_follows.trans (follows_same rfl)
        | exact clear_follows.trans (event_follows (by assumption))
        | exact (clear_follows.trans (event_follows (by assumption))).trans (follows_same rfl)

/-- A submission starts with exactly its own command, or has finished already. -/
theorem occupant_submit {owner window tag ch command}
    (ok : s.submit c owner window tag ch command = .ok t) :
    t.Phased ∧ ∀ x, t.occupant? = some x → x = (owner,tag,ch,command.text?) := by
  have found {b : Task lim} (same : (b.owner,b.tag,b.channel,b.command) = (owner,tag,ch,command)) :
      (s.discover b c).Phased ∧ ∀ x, (s.discover b c).occupant? = some x → x = (owner,tag,ch,command.text?) := by
    let start : State lim := {s with task := some {b with phase := .intern .empty}}
    have path : start.Follows (s.discover b c) :=
      discover_follows (s := start) (a := {b with phase := .intern .empty}) rfl rfl
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl,rfl,rfl,rfl⟩ := same
    refine ⟨path.2 ?_,fun x h => ?_⟩
    · intro t eq phase
      cases eq
      contradiction
    · exact (Option.some.inj (path.1 x h)).symm
  simp only [submit,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' first | contradiction |
    (cases ok; first
      | exact found rfl
      | exact ⟨fun _ h => (nomatch h),fun _ h => (nomatch h)⟩
      | exact ⟨fun _ h => Option.noConfusion h,fun _ h => Option.noConfusion h⟩) | split at ok

private theorem plan_follows {job : Plan lim} {w : Client.Write lim}
    (proposal : plan s c = some job) (commit : job.commit w = .ok t) : s.Follows t := by
  cases clean : s.cleanup with
  | some x =>
    cases x <;> simp only [plan,clean] at proposal <;> cases proposal <;> cases commit
    all_goals exact follows_same rfl
  | none =>
    cases current : s.task with
    | none => simp [plan,clean,current] at proposal
    | some task =>
      cases phase : task.phase <;>
        simp [plan,clean,current,phase,guard,bind,Option.bind,pure] at proposal
      all_goals
        repeat' split at proposal <;> try contradiction
        all_goals cases proposal
        all_goals try simp only [Except.pure] at commit
        all_goals repeat' split at commit <;> try contradiction
        all_goals cases commit
        all_goals first
          | exact follows_move current rfl rfl (by simp [phase])
          | (unfold put; split <;> exact follows_move current rfl rfl (by simp [phase]))

/-- Neither does any packet that is sent. -/
theorem follows_poll {w : Write c} (ok : s.poll c = .ok (some w)) : s.Follows w.state := by
  simp only [poll,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try solve | cases ok
  split at ok
  · rename_i job proposal
    split at ok <;> try solve | cases ok
    rename_i x issued
    cases sync : x.retry <;> simp only [sync,Bool.false_eq_true,↓reduceIte] at ok
    · split at ok <;> try contradiction
      rename_i state step
      cases ok
      exact plan_follows proposal step
    cases ok
    exact .refl _
  split at ok <;> try solve | cases ok
  cases ok
  split <;> first | exact .refl _ | exact follows_same rfl

/-- The request that sets an owner belongs to the claim in progress. After it the same text waits
for the host under the serial of this request. -/
theorem claim_poll {w : Write c} (ok : s.poll c = .ok (some w)) (sets : setsOwner w.sent = true)
    (phased : s.Phased) :
    ∃ o tag ch p, s.occupant? = some (o,tag,ch,some p) ∧
      (ch = .clipboard → w.state.claim? w.sent.serial = some (o,tag,p)) := by
  simp only [poll,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try solve | cases ok
  split at ok
  · rename_i job proposal
    split at ok <;> try solve | cases ok
    rename_i x issued
    cases go : x.retry <;> simp only [go,Bool.false_eq_true,↓reduceIte] at ok
    case true =>
      cases ok
      have enqueued := (Resources.issue_ok _ _ _ _ _ _ _ _ (c.issue_ok _ _ _ _ issued).2.1).1
      rw [setsOwner,beq_iff_eq,(Sequence.State.issue_push enqueued).2.1 go] at sets
      exact (barrier_opcode sets).elim
    split at ok <;> try contradiction
    rename_i state step
    cases ok
    have normal : x.out.sent.entry.sync = false := go
    rw [setsOwner,beq_iff_eq,window_opcode issued normal] at sets
    cases clean : s.cleanup with
    | some y => cases y <;> simp only [plan,clean] at proposal <;> cases proposal <;>
        simp [WindowRequest.opcode] at sets
    | none =>
      cases current : s.task with
      | none => simp [plan,clean,current] at proposal
      | some task =>
        cases phase : task.phase <;>
          simp [plan,clean,current,phase,guard,bind,Option.bind,pure] at proposal
        case set atoms time =>
          split at proposal <;> try contradiction
          cases proposal
          cases step
          obtain ⟨p,command⟩ := phased task current (by rw [phase])
          refine ⟨task.owner,task.tag,task.channel,p,by simp [occupant?,current,command,Command.text?],?_⟩
          intro channel
          simp [claim?,next,command,channel,guard]
        all_goals
          repeat' split at proposal <;> try contradiction
          all_goals cases proposal
          all_goals simp [WindowRequest.opcode] at sets
  split at ok <;> try solve | cases ok
  rename_i x issued
  cases ok
  exact (peer_not_owner issued (by simpa [setsOwner,WindowRequest.opcode] using sets)).elim

private theorem claim_task {serial : Nat} {o tag p} (h : s.claim? serial = some (o,tag,p)) :
    ∃ t time selection, s.task = some t ∧ t.phase = .verify time serial selection ∧
      t.owner = o ∧ t.tag = tag ∧ t.channel = .clipboard ∧ t.command = .claim p := by
  unfold claim? at h
  cases current : s.task with
  | none => simp [current] at h
  | some t =>
    cases phase : t.phase <;> simp [current,phase] at h
    cases command : t.command <;> simp [command,guard] at h
    split at h
    · rename_i same
      cases h
      exact ⟨t,_,_,rfl,by rw [phase,same.1.1],rfl,rfl,same.2,command⟩
    · change none = some _ at h
      contradiction

/-- What waits under a serial is the command in progress. -/
theorem claim_occupant {serial : Nat} {o tag p} (h : s.claim? serial = some (o,tag,p)) :
    s.occupant? = some (o,tag,.clipboard,some p) := by
  obtain ⟨t,_,_,current,_,rfl,rfl,channel,command⟩ := claim_task h
  simp [occupant?,current,channel,command,Command.text?]

/-- A refused claim ends at once with the refusal of its submitter and holds no text. -/
theorem withdraw_claim {serial : Nat} {o tag p} (h : s.claim? serial = some (o,tag,p)) :
    (s.withdraw serial).occupant? = none ∧
      (s.withdraw serial).completion = some ⟨o,tag,.clipboard,.error Cmd.denied⟩ ∧
      ∀ ch, (s.withdraw serial).owner? ch = s.owner? ch := by
  obtain ⟨t,_,_,current,phase,rfl,rfl,channel,_⟩ := claim_task h
  simp only [withdraw,current,phase,beq_self_eq_true,↓reduceIte]
  exact ⟨rfl,by rw [← channel]; rfl,fun ch => by cases ch <;> rfl⟩

end State

end LeanGtk.X11.SelectionWire
