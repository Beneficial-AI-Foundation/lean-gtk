import LeanGtk.Backend.X11.SelectionPeer
import LeanGtk.Backend.X11.XSettings

/-! # XSETTINGS manager and property watch (Plan.md §3.7, §4.9–10)

[XSETTINGS §3](https://specifications.freedesktop.org/xsettings/latest/),
[ICCCM §2.8](https://www.x.org/releases/X11R7.7/doc/xorg-docs/icccm/icccm.html)
and [X11 Appendix B](https://www.x.org/releases/X11R7.7/doc/xproto/x11protocol.html).

Intern names with Client.intern, then start on the same setup and screen.
Commit each whole poll batch and its sequence state together. Serialize
mask changes with the watch and pass other selectors through otherMask.
While grabbed, prioritize this connection's reads and watch writes, defer
unrelated jobs, rendering and callbacks. On malformed input, write failure
or a short host-enforced grab deadline close the connection immediately
(the server releases the grab). Never leave a failed connection parked.

Observe decoded events with Client.eventSerial before Client.route filters
root and foreign windows. For Sequence.State.read deliveries keep normal
serial, atom and ID bookkeeping. Route matches here before treating errors
as terminal. Never pass foreign events to a widget. Forward changed
preferences, including empty ones, to the appearance service. On disconnect
clear the XSETTINGS source. No manager XID comes from a client message.
-/

namespace LeanGtk.X11.SettingsWatch
open Wire

private def selectionName (screen : Nat) := s!"_XSETTINGS_S{screen}".toUTF8

/-- Intern all three atoms even when the manager has not yet started. -/
def names (screen : Nat) : List ByteArray :=
  ["MANAGER".toUTF8,selectionName screen,"_XSETTINGS_SETTINGS".toUTF8]

private def structureMask : UInt32 := 0x20000
private def managerMask : UInt32 := 0x420000

private structure Watch where
  id : UInt32
  since : Nat
  other : UInt32

private structure Sample where
  serial : UInt32
  prefs : XSettings.Preferences

private inductive Phase where
  | root
  | discover (rootMask : Option UInt32)
  | attributes (owner : UInt32)
  | release (ownerMask : Option UInt32)
  | property
  | verify (sample : Option Sample)
  | restore
  | idle

/-- One selected root and at most one foreign manager. Repeated changes
coalesce even when the transport is blocked. -/
structure State (lim : Limits) where
  private mk ::
  private info : Setup.Info
  private grant : Ids.Grant
  private root : UInt32
  private manager : UInt32
  private selection : UInt32
  private propertyAtom : UInt32
  private phase : Phase := .root
  private watch : Option Watch := none
  private waiting : Option Nat := none
  private maskSerial : Option Nat := none
  private pendingWindow : Option UInt32 := none
  private fence : Bool := false
  private dirty : Bool := false
  private announced : Bool := false
  private retries : Nat := 1
  private rootSince : Option Nat := none
  grabbed : Bool := false
  serial : Option UInt32 := none
  preferences : XSettings.Preferences := {}

variable {lim : Limits}

/-- Validate the selected screen, connection-local atom cache, and room
for the longest atomic batch plus a synchronization request. -/
def start (info : Setup.Info) (screen : Nat) (atoms : Atoms.Cache lim) : Result (State lim) := do
  lim.check .eventQueue 5
  lim.check .displayReply 44
  let some root := info.screens[screen]? | throw (.invalidArgument "XSETTINGS screen")
  let [some manager,some selection,some propertyAtom] := (names screen).map atoms.lookup
    | throw (.notFound "XSETTINGS atoms")
  if manager == 0 || selection == 0 || propertyAtom == 0 || manager == selection ||
      manager == propertyAtom || selection == propertyAtom || info.maxRequestLength < 6 then
    throw (.invalidArgument "invalid XSETTINGS setup")
  return {info,grant := ← Ids.grant info.resourceBase info.resourceMask,root := root.root,
          manager,selection,propertyAtom}

/-- Currently tracked manager window, including the subscription handshake. -/
def State.owner (s : State lim) := s.watch.map (·.id)

/-- Update the mask owed to another selector on this connection. Commit
alongside its ChangeWindowAttributes write. Serialize with attribute reads. -/
def State.otherMask (s : State lim) (window mask : UInt32) : State lim × UInt32 :=
  if window == s.root && s.rootSince.isSome then (s,mask ||| structureMask)
  else match s.watch with
    | some w => if window == w.id then
        ({s with watch := some {w with other := mask}},mask ||| managerMask)
      else (s,mask)
    | none => (s,mask)

private def clear (s : State lim) : State lim := {s with serial := none,preferences := {}}

private def schedule (s : State lim) : State lim :=
  if s.waiting.isSome || !(s.phase matches .idle) then s
  else if s.announced then
    {s with phase := if s.watch.isSome then .property else .discover none,
            announced := false}
  else if s.dirty && s.watch.isSome then {s with phase := .property}
  else s

/-- The format-32 MANAGER event is a hint only. Reject synthetic property
and destruction events, and events from before this subscription. -/
def State.observe (s : State lim) (n : Nat) (e : ServerEvent) : State lim :=
  if e.sequence != some n.toUInt16 then s else
  match e.data with
  | .clientMessage w atom (.words _ selection _ _ _) =>
    if e.sent && w == s.root && atom == s.manager && selection == s.selection &&
        s.rootSince.any (· ≤ n) then schedule {s with announced := true,retries := 1} else s
  | .destroy event window =>
    if !e.sent && event == window && s.watch.any (fun w => w.id == window && w.since != 0 && w.since ≤ n) then
      let t : State lim := {clear s with watch := none,dirty := false,announced := true,retries := 1}
      schedule (if s.waiting.isNone && !s.grabbed then {t with phase := .idle} else t)
    else s
  | .property window atom _ deleted =>
    if !e.sent && atom == s.propertyAtom &&
        s.watch.any (fun w => w.id == window && w.since != 0 && w.since ≤ n) then
      schedule {if deleted then clear s else s with dirty := true}
    else s
  | _ => s

-- Closed operations. The only core requests absent from WindowRequest
-- are the two empty-body, void GrabServer/UngrabServer packets.
private inductive Op where
  | server (grab : Bool)
  | window (request : WindowRequest)

private def mask (window value : UInt32) : Op :=
  .window (.changeWindowAttributes window (.ofList 0x800 [value]))

/-- The 32-byte reply header counts against the input bound. Never chase
bytesAfter with a second read of a potentially different snapshot. -/
def wordLimit (lim : Limits) := min ((lim.displayReply - 32) / 4) 0xffffffff

private def plan (s : State lim) : List Op :=
  let query := Op.window (.getSelectionOwner s.selection)
  match s.phase with
  | .root => [.window (.getWindowAttributes s.root)]
  | .discover m => (m.toList.map (mask s.root)) ++ [.server true,query]
  | .attributes w => [.window (.getWindowAttributes w)]
  | .release m =>
    let select := (s.watch.bind fun w => m.map (mask w.id)).toList
    select ++ [.server false,query]
  | .property => (s.watch.map fun w => Op.window
      (.getProperty false w.id s.propertyAtom s.propertyAtom 0 (wordLimit lim).toUInt32)).toList
  | .verify _ => [query]
  | .restore => (s.watch.map fun w => mask w.id w.other).toList ++ [.window .getInputFocus]
  | .idle => []

-- This is the same queue insertion as Sequence.State.issue, restricted
-- to these two fixed opcodes and never permitted to use the barrier slot.
private def server (q : Sequence.State) (lim : Limits) (caps : Request.Caps) (grab : Bool) :
    Result Sequence.Sent := do
  if q.locked || q.count + 1 ≥ Sequence.capacity lim then
    throw (.protocol "XSETTINGS" "no slot for server grab operation")
  let opcode : UInt8 := if grab then 36 else 37
  let bytes ← Request.encode lim caps ⟨opcode,0,.empty⟩
  let entry : Sequence.Pending := ⟨opcode,none,0,false,0,none⟩
  if h : q.count + 1 < 65536 then
    return ⟨q.next,bytes,entry,⟨q.acknowledged,q.front,entry :: q.back,q.count+1,false,
      by simp [← Nat.add_assoc,q.size],h⟩⟩
  throw (.protocol "XSETTINGS" "sequence overflow")

/-- An indivisible ordered write. No other job may claim any of these serials. -/
structure Write (lim : Limits) where
  state : State lim
  seq : Sequence.State
  bytes : ByteArray

/-- Issue only the next watch batch. A pressure fence leaves the original
plan intact. Every batch ends with a reply, including release after errors. -/
def State.poll (s : State lim) (seq : Sequence.State) (caps : Request.Caps) :
    Result (Option (Write lim)) := do
  if s.waiting.isSome || seq.locked then return none
  let jobs := plan s
  if jobs.isEmpty then return none
  -- Reserve a further slot for a clean shutdown without waiting for the
  -- manager reply. A fence uses this same connection, which GrabServer
  -- leaves runnable. Normally only the watch writes during a grab, so
  -- its next batch always starts with an empty sequence after the reply.
  let reserve := if s.phase matches .discover .. | .attributes .. then 1 else 0
  if seq.count + jobs.length + reserve ≥ Sequence.capacity lim then
    let some sent ← seq.issue lim caps (.window .getInputFocus) 0 | return none
    return some ⟨{s with waiting := some sent.serial,fence := true},sent.state,sent.bytes⟩
  let mut q := seq
  let mut state := s
  let mut bytes := ByteArray.empty
  for job in jobs do
    let sent ← match job with
      | .server grab => do
        server q lim caps grab
      | .window op => do
        let some x ← q.issue lim caps (.window op) 0 | throw (.protocol "XSETTINGS" "blocked batch")
        if x.entry.sync then throw (.protocol "XSETTINGS" "unexpected barrier")
        pure x
    match job with
    | .server grab => state := {state with grabbed := grab}
    | .window (.changeWindowAttributes w _) =>
      state := {state with maskSerial := some sent.serial}
      if w == s.root then state := {state with rootSince := some sent.serial}
      else if s.phase matches .release .. then
        state := {state with watch := state.watch.map fun x => {x with since := sent.serial}}
    | _ => pure ()
    q := sent.state
    bytes := bytes ++ sent.bytes
  lim.check .displayReply bytes.size
  return some ⟨{state with waiting := some (q.next - 1),pendingWindow := s.owner,
                            dirty := if s.phase matches .property then false else s.dirty},q,bytes⟩

/-- For orderly shutdown at a packet boundary, send this last ungrab
without waiting for the outstanding reply, then close the connection.
On a locked queue, transport failure, deadline, or partial write, close
immediately instead. Never resume a watch after this final packet. -/
def State.shutdown (s : State lim) (seq : Sequence.State) (caps : Request.Caps) :
    Option Sequence.Sent :=
  if s.grabbed then (server seq lim caps false).toOption else none

/-- Intercept only the watch's own absolute reply serial or the error
of its preceding mask write. Other errors keep the normal Client policy. -/
def State.matchesDelivery (s : State lim) (d : Sequence.Delivery) : Bool :=
  let n := d.state.acknowledged
  d.response.sequence == n.toUInt16 && (s.waiting == some n ||
    (s.maskSerial == some n && d.entry.opcode == 2 && (d.response matches .error _)))

private def valid (s : State lim) (id : UInt32) :=
  SelectionPeer.foreign s.info s.grant id

private def ownerOf (r : Sequence.Response) : UInt32 :=
  match r with
  | .reply ⟨_,.selectionOwner id⟩ => id
  | _ => 0

private def sample (s : State lim) (r : Sequence.Response) : Option Sample := do
  let .reply ⟨_,.property 8 atom 0 bytes⟩ := r | none
  guard (atom == s.propertyAtom && bytes.size ≤ 4 * wordLimit lim)
  let snap ← (XSettings.decode lim bytes).toOption
  return ⟨snap.serial,← snap.preferences.toOption⟩

private def lost (s : State lim) (owner : UInt32) : State lim :=
  let retry := valid s owner && s.retries > 0 && s.rootSince.isSome
  let t : State lim := {clear s with
    dirty := false,retries := s.retries - 1,announced := s.announced || retry}
  if t.watch.isSome then {t with phase := .restore} else {t with phase := .idle}

private def ready (s : State lim) (r : Sequence.Response) : State lim := Id.run do
  let idle : State lim := {s with phase := .idle}
  match s.phase with
  | .root =>
    let .reply ⟨_,.windowAttributes a⟩ := r | return idle
    return {s with phase := .discover (some (a.yourEventMask ||| structureMask))}
  | .discover _ =>
    let id := ownerOf r
    if s.rootSince.isSome && valid s id then return {s with phase := .attributes id}
    return {s with phase := .release none}
  | .attributes id =>
    let .reply ⟨_,.windowAttributes a⟩ := r | return {s with phase := .release none}
    return {s with phase := .release (some (a.yourEventMask ||| managerMask)),
                   watch := some ⟨id,0,a.yourEventMask⟩}
  | .release _ =>
    let id := ownerOf r
    if s.owner != some id then return lost s id
    return {s with phase := .property}
  | .property =>
    if s.watch.isNone then return idle
    if let .error err := r then
      if err.code == .window then
        return {clear idle with watch := none,announced := s.announced || s.retries > 0,
                                dirty := false,retries := s.retries - 1}
    return {s with phase := .verify (sample s r)}
  | .verify snap =>
    let id := ownerOf r
    if s.owner != some id then return lost s id
    if s.dirty || s.announced then return idle
    let some value := snap | return clear idle
    return {idle with serial := some value.serial,preferences := value.prefs,retries := 1}
  | .restore => return {idle with watch := none,dirty := false}
  | .idle => return idle

/-- Consume a correlated delivery. No decode failure during discovery can
skip the release stage. A superseded read never publishes stale values. -/
def State.delivered (s : State lim) (d : Sequence.Delivery) : State lim := Id.run do
  if !s.matchesDelivery d then return s
  if s.maskSerial == some d.state.acknowledged then
    let t : State lim := {s with maskSerial := none}
    if s.phase matches .discover .. then return {t with rootSince := none}
    return {clear t with watch := none,dirty := false}
  let t : State lim := {s with waiting := none,maskSerial := none,fence := false}
  if s.fence then
    if t.watch.isNone && (t.phase matches .restore | .property | .verify ..) then
      return schedule {t with phase := .idle}
    return schedule t
  return schedule (ready t d.response)

/-- Until release is acknowledged, the ungrab bytes may still be pending
in a local transport buffer. Hold *all* application work until then. -/
def State.critical (s : State lim) : Bool :=
  s.grabbed || ((s.phase matches .release _) && s.waiting.isSome)

/-- One full batch can be issued. A pressure fence is itself a batch. -/
def State.writable (s : State lim) (seq : Sequence.State) : Bool :=
  s.waiting.isNone && !seq.locked && seq.count < Sequence.capacity lim && !(plan s).isEmpty

/-- PropertyChangeMask and StructureNotifyMask are shared with INCR while our subscription is live.
After the restore write, the peer must issue its own mask changes again. -/
def State.shared (s : State lim) : Option UInt32 :=
  if (s.phase matches .restore) && s.waiting.isSome && !s.fence then none else s.owner

/-- Remove a temporary INCR interest from the baseline at acquisition.
Add it back only if that peer still needs it at the restore write. -/
def State.coordinate (s : State lim) (peer : Option UInt32) : State lim :=
  if peer.isNone || peer != s.owner || s.waiting.isSome then s else
  let update := fun (f : UInt32 → UInt32) =>
    {s with watch := s.watch.map fun w => {w with other := f w.other}}
  match s.phase with
  | .release _ => update (· &&& 0xffbdffff)
  | .restore => update (· ||| 0x420000)
  | _ => s

/-- BadWindow is recoverable only for a correlated operation on the
foreign settings window. Server grab and root errors remain terminal. -/
def State.recoverable (s : State lim) (d : Sequence.Delivery) : Bool := Id.run do
  if !s.matchesDelivery d || s.fence then return false
  let .error e := d.response | return false
  if e.code != .window then return false
  match s.phase with
  | .attributes id => return e.major == 3 && e.detail == id
  | .property => return e.major == 20 && s.pendingWindow == some e.detail
  | .release _ | .restore => return e.major == 2 && s.pendingWindow == some e.detail
  | _ => return false

/-- No watch transaction can claim a startup response, including an error
for an earlier mask change. This is independent of the preferences. -/
def State.Unissued (s : State lim) : Prop := s.waiting = none ∧ s.maskSerial = none

/-- Installing the settings watch does not issue a request. -/
theorem start_unissued {info : Setup.Info} {screen : Nat} {atoms : Atoms.Cache lim}
    {s : State lim} (ok : start info screen atoms = .ok s) : s.Unissued := by
  simp only [start,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  exact ⟨rfl,rfl⟩

/-- Without a transaction the watch matches no reply or error serial. -/
theorem State.Unissued.unmatched {s : State lim} (h : s.Unissued) (d : Sequence.Delivery) :
    s.matchesDelivery d = false := by
  simp [matchesDelivery,h.1,h.2]

private theorem schedule_unissued {s : State lim} (h : s.Unissued) : (schedule s).Unissued := by
  unfold schedule
  repeat' split
  all_goals exact h

/-- Events can schedule work, but never claim a request serial. -/
theorem State.Unissued.observe {s : State lim} (h : s.Unissued) (n : Nat) (e : ServerEvent) :
    (s.observe n e).Unissued := by
  unfold State.observe
  repeat' split
  all_goals first | exact h | apply schedule_unissued
  all_goals repeat' split
  all_goals exact h


/-! ## Serial allocation on the shared connection (review/PLAN.md §8a) -/

/-- All new entries are outside the RandR reply family, including
synchronization and the two server grab opcodes. -/
def Independent (p : Sequence.Pending) : Prop :=
  ∀ k, p.reply ≠ some (.randr k)

theorem independent_window (op : WindowRequest) (tag : Nat) :
    Independent ((Sequence.Operation.window op).pending tag) := by
  intro k
  let test : Option ReplyKind → Bool := fun r => r matches some (.randr _)
  have core (w : WindowRequest) : test w.reply = false := by cases w <;> rfl
  intro h
  have no := core op
  change op.reply = _ at h
  rw [h] at no
  exact Bool.noConfusion no

theorem independent_issue {q : Sequence.State} {caps op tag} {sent : Sequence.Sent}
    (ok : q.issue lim caps op tag = .ok (some sent))
    (normal : Independent (op.pending tag)) : Independent sent.entry := by
  obtain ⟨_,barrier,entry⟩ := Sequence.State.issue_push ok
  cases h : sent.entry.sync
  · rw [entry h]; exact normal
  rw [barrier h]
  simp [Independent,Sequence.barrier]

/-- Concrete single-entry pushes, with no intervening reads. -/
inductive Appends : Sequence.State → Sequence.State → Prop
  | refl (q) : Appends q q
  | cons {q u t p} (push : Sequence.Push q u p) (safe : Independent p)
      (tail : Appends u t) : Appends q t

theorem Appends.next {q t} (h : Appends q t) : q.next ≤ t.next := by
  induction h with
  | refl => exact Nat.le_refl _
  | cons push _ _ ih => rw [push.next] at ih; omega

/-- The two absolute serials used to intercept deliveries. The preference
snapshot's 32-bit serial is unrelated to the request queue. -/
def State.Claims (s : State lim) (n : Nat) : Prop :=
  s.waiting = some n ∨ s.maskSerial = some n

theorem State.claimed_of_match {s : State lim} {d : Sequence.Delivery}
    (hit : s.matchesDelivery d) : s.Claims d.state.acknowledged := by
  simp only [matchesDelivery,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hit
  exact hit.2.imp_right (fun h => h.1.1)

theorem State.claims_coordinate (s : State lim) (peer : Option UInt32) (n : Nat) :
    (s.coordinate peer).Claims n ↔ s.Claims n := by
  unfold coordinate
  repeat' split
  all_goals rfl

private abbrev Acc (lim : Limits) := Sequence.State × State lim × ByteArray

private def Added (a b : Acc lim) : Prop :=
  Appends a.1 b.1 ∧ a.1.next < b.1.next ∧
  ∀ n, b.2.1.Claims n → a.2.1.Claims n ∨ a.1.next ≤ n ∧ n < b.1.next

private theorem Added.trans {a b c : Acc lim} (h : Added a b) (g : Added b c) :
    Added a c := by
  have chain : ∀ {q u t}, Appends q u → Appends u t → Appends q t := by
    intro q u t left right
    induction left with
    | refl => exact right
    | cons push safe _ ih => exact .cons push safe (ih right)
  refine ⟨chain h.1 g.1,Nat.lt_trans h.2.1 g.2.1,?_⟩
  intro n claim
  rcases g.2.2 n claim with old | fresh
  · exact (h.2.2 n old).imp_right fun hit => ⟨hit.1,Nat.lt_trans hit.2 g.2.1⟩
  exact .inr ⟨Nat.le_trans (Nat.le_of_lt h.2.1) fresh.1,fresh.2⟩

private theorem added_for {jobs : List Op} {a b : Acc lim}
    {f : Op → Acc lim → Result (ForInStep (Acc lim))}
    (ok : forIn jobs a f = .ok b) (work : jobs ≠ [])
    (step : ∀ job x y, f job x = .ok y → ∃ z, y = .yield z ∧ Added x z) :
    Added a b := by
  induction jobs generalizing a with
  | nil => contradiction
  | cons job jobs ih =>
    rw [List.forIn_cons] at ok
    cases run : f job a with
    | error e => simp [run,bind,Except.bind] at ok
    | ok y =>
      obtain ⟨c,rfl,added⟩ := step job a y run
      simp only [run,bind,Except.bind] at ok
      by_cases empty : jobs = []
      · subst jobs
        rw [List.forIn_nil] at ok
        cases ok
        exact added
      exact added.trans (ih ok empty)


private theorem server_push {q : Sequence.State} {caps grab sent}
    (ok : server q lim caps grab = .ok sent) :
    Sequence.Push q sent.state sent.entry ∧ Independent sent.entry := by
  simp only [server,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals exact ⟨⟨rfl,rfl,by simp [Sequence.State.pending]⟩,by simp [Independent]⟩

private theorem added_one {q t : Sequence.State} {before after : State lim} {b c : ByteArray}
    {p} (push : Sequence.Push q t p) (clean : Independent p)
    (claim : ∀ n, after.Claims n → before.Claims n ∨ n = q.next) :
    Added (q,before,b) (t,after,c) := by
  refine ⟨.cons push clean (.refl _),by dsimp; rw [push.next]; omega,?_⟩
  intro n hit
  exact (claim n hit).imp_right fun eq => by dsimp; rw [push.next]; omega

/-- All successful manager batches, including the pressure fence, issue a
nonempty range of fresh absolute serials. A retained mask may be older. -/
theorem State.poll_appends {s : State lim} {q : Sequence.State} {caps w}
    (poll : s.poll q caps = .ok (some w)) :
    Appends q w.seq ∧ q.next < w.seq.next ∧
    ∀ n, w.state.Claims n → s.Claims n ∨ q.next ≤ n ∧ n < w.seq.next := by
  simp only [State.poll,pure,Except.pure] at poll
  split at poll <;> try solve | cases poll
  split at poll <;> try solve | cases poll
  rename_i jobs
  generalize (if s.phase matches .discover .. | .attributes .. then 1 else 0) = reserve at poll
  split at poll
  · simp only [bind,Except.bind] at poll
    repeat' split at poll <;> try solve | cases poll | contradiction
    cases poll
    rename_i sent issued
    have push := (Sequence.State.issue_push issued).1
    have serial := (Sequence.State.issue_ok issued).1
    refine ⟨.cons push (independent_issue issued (independent_window _ _)) (.refl _),
      by dsimp; rw [push.next]; omega,?_⟩
    intro n claim
    rcases claim with h | h
    · have eq := Option.some.inj h
      right; dsimp; rw [push.next]; omega
    exact .inl (.inr h)
  simp only [bind,Except.bind] at poll
  split at poll <;> try solve | cases poll | contradiction
  rename_i result run
  obtain ⟨t,state,bytes⟩ := result
  have progress : Added (q,s,.empty) (t,state,bytes) := by
    apply added_for run (by simpa using jobs)
    intro job x y updated
    obtain ⟨u,watch,data⟩ := x
    cases job with
    | server grab =>
      dsimp only at updated
      split at updated <;> try contradiction
      rename_i sent issued
      cases updated
      obtain ⟨push,clean⟩ := server_push issued
      exact ⟨_,rfl,added_one push clean fun _ h => .inl h⟩
    | window op =>
      dsimp only at updated
      split at updated <;> try contradiction
      rename_i result issued
      cases result with
      | none => contradiction
      | some sent =>
        have push := (Sequence.State.issue_push issued).1
        have serial := (Sequence.State.issue_ok issued).1
        have clean := independent_issue issued (independent_window _ _)
        dsimp only at updated
        repeat' split at updated <;> try contradiction
        all_goals cases updated
        all_goals refine ⟨_,rfl,added_one push clean ?_⟩
        all_goals
          intro n claim
          first
            | exact .inl claim
            | (rcases claim with a | b
               · exact .inl (.inl a)
               exact .inr ((Option.some.inj b).symm.trans serial))
  split at poll <;> try contradiction
  cases poll
  obtain ⟨appends,lt,claims⟩ := progress
  dsimp only at *
  refine ⟨appends,lt,?_⟩
  intro n claim
  rcases claim with h | h
  · have eq := Option.some.inj h
    right; omega
  exact claims n (.inr h)


/-- Watch creation and all non-writing callbacks cannot invent claims. -/
theorem State.Unissued.no_claim {s : State lim} (h : s.Unissued) (n : Nat) :
    ¬ s.Claims n := by simp [Claims,h.1,h.2]

private theorem schedule_claim {s : State lim} {n} :
    (schedule s).Claims n → s.Claims n := by
  unfold schedule
  repeat' split
  all_goals exact id

theorem State.claims_observe {s : State lim} {n seq e} :
    (s.observe seq e).Claims n → s.Claims n := by
  unfold observe
  repeat' split
  all_goals first | exact id | (intro h; have p := schedule_claim h; exact p)

theorem State.claims_otherMask {s : State lim} {n window mask} :
    (s.otherMask window mask).1.Claims n → s.Claims n := by
  unfold otherMask
  repeat' split
  all_goals exact id

private theorem ready_claim {s : State lim} {n r} :
    (ready s r).Claims n → s.Claims n := by
  simp only [ready,Id.run]
  repeat' split
  all_goals first | exact id | (simp only [lost]; split <;> exact id)

theorem State.claims_delivered {s : State lim} {n d} :
    (s.delivered d).Claims n → s.Claims n := by
  simp only [delivered,Id.run]
  repeat' split
  all_goals
    intro h
    try replace h := schedule_claim h
    try replace h := ready_claim h
    first
      | exact h
      | (rcases h with a | b
         · first | exact Or.inl a | contradiction
         contradiction)

/-! ## No batch takes a selection (review/PLAN.md §3c) -/

private theorem planned {s : State lim} {op : WindowRequest} (mem : Op.window op ∈ plan s) :
    (Sequence.Operation.window op).claims = false := by
  unfold plan at mem
  split at mem
  all_goals
    simp only [mask,List.mem_append,List.mem_cons,List.mem_map,Option.mem_toList,Option.map_eq_some_iff,
      Option.bind_eq_some_iff,List.not_mem_nil,or_false,false_or,reduceCtorEq,Op.window.injEq] at mem
  all_goals first
    | (subst mem; rfl)
    | (obtain ⟨_,_,rfl⟩ := mem; rfl; done)
    | (rcases mem with ⟨_,_,rfl⟩ | rfl <;> rfl; done)
    | (rcases mem with ⟨_,_,_,_,rfl⟩ | rfl <;> rfl)

private theorem server_plain {q : Sequence.State} {caps grab sent}
    (ok : server q lim caps grab = .ok sent) : Sequence.Plain sent.bytes := by
  simp only [server,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals
    rename_i encoded _ _
    cases ok
    exact .encoded encoded (by cases grab <;> decide)

private theorem run_plain {jobs : List Op} {a b : Acc lim}
    {f : Op → Acc lim → Result (ForInStep (Acc lim))} (ok : forIn jobs a f = .ok b)
    (begin : Sequence.Unclaiming a.2.2)
    (step : ∀ job ∈ jobs, ∀ x y, f job x = .ok y → ∃ z, y = .yield z ∧
      (Sequence.Unclaiming x.2.2 → Sequence.Unclaiming z.2.2)) : Sequence.Unclaiming b.2.2 := by
  induction jobs generalizing a with
  | nil => rw [List.forIn_nil] at ok; cases ok; exact begin
  | cons job jobs ih =>
    rw [List.forIn_cons] at ok
    cases run : f job a with
    | error e => simp [run,bind,Except.bind] at ok
    | ok y =>
      obtain ⟨c,rfl,more⟩ := step job (.head _) a y run
      simp only [run,bind,Except.bind] at ok
      exact ih ok (more begin) fun job mem => step job (.tail _ mem)

/-- Every batch of the watch is whole requests, and none of them sets the owner of a selection. -/
theorem State.poll_unclaiming {s : State lim} {q : Sequence.State} {caps w}
    (poll : s.poll q caps = .ok (some w)) : Sequence.Unclaiming w.bytes := by
  simp only [State.poll,pure,Except.pure] at poll
  split at poll <;> try solve | cases poll
  split at poll <;> try solve | cases poll
  generalize (if s.phase matches .discover .. | .attributes .. then 1 else 0) = reserve at poll
  split at poll
  · simp only [bind,Except.bind] at poll
    repeat' split at poll <;> try solve | cases poll | contradiction
    cases poll
    rename_i sent issued
    exact (Sequence.State.issue_plain issued rfl).alone
  simp only [bind,Except.bind] at poll
  split at poll <;> try solve | cases poll | contradiction
  rename_i result run
  obtain ⟨t,state,bytes⟩ := result
  have progress : Sequence.Unclaiming bytes := by
    refine run_plain run .none ?_
    intro job mem x y updated
    obtain ⟨u,watch,data⟩ := x
    cases job with
    | server grab =>
      dsimp only at updated
      split at updated <;> try contradiction
      rename_i sent issued
      cases updated
      exact ⟨_,rfl,fun h => h.more (server_plain issued)⟩
    | window op =>
      dsimp only at updated
      split at updated <;> try contradiction
      rename_i result issued
      cases result with
      | none => contradiction
      | some sent =>
        have plain := Sequence.State.issue_plain issued (planned mem)
        dsimp only at updated
        repeat' split at updated <;> try contradiction
        all_goals cases updated
        all_goals exact ⟨_,rfl,fun h => h.more plain⟩
  split at poll <;> try contradiction
  cases poll
  exact progress

end LeanGtk.X11.SettingsWatch
