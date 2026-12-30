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

/-! ## Where the published preferences come from (Plan.md §4.10 B-1, B-3, review/PLAN.md §8a)

The states of a watch from its start, with any events, any deliveries, any writes and any use by the other
selectors. A connection does nothing else with it. -/

/-- One use of the watch by its connection. -/
inductive Step : State lim → State lim → Prop where
  | observe (s : State lim) (n : Nat) (e : ServerEvent) : Step s (s.observe n e)
  | delivered (s : State lim) (d : Sequence.Delivery) : Step s (s.delivered d)
  | poll {s : State lim} {q : Sequence.State} {caps : Request.Caps} {w : Write lim} :
      s.poll q caps = .ok (some w) → Step s w.state
  | coordinate (s : State lim) (peer : Option UInt32) : Step s (s.coordinate peer)

/-- The states of a watch from its start. -/
inductive Reach : State lim → Prop where
  | start {info : Setup.Info} {screen : Nat} {atoms : Atoms.Cache lim} {s : State lim} :
      SettingsWatch.start info screen atoms = .ok s → Reach s
  | step {s t : State lim} : Reach s → Step s t → Reach t

/-- An event that makes a read of the settings of window `id` old: the property of this window changed or was
deleted, the window is gone, or a new manager announced itself. Only events count that the server itself sent
(for the first two), and that came after the subscription. -/
def State.News (s : State lim) (id : UInt32) (n : Nat) (e : ServerEvent) : Prop :=
  e.sequence = some n.toUInt16 ∧
  ((e.sent = false ∧ (∃ w, s.watch = some w ∧ w.id = id ∧ w.since ≠ 0 ∧ w.since ≤ n) ∧
      ((∃ time deleted, e.data = .property id s.propertyAtom time deleted) ∨ e.data = .destroy id id)) ∨
   (e.sent = true ∧ (∃ m, s.rootSince = some m ∧ m ≤ n) ∧
      ∃ a b c d, e.data = .clientMessage s.root s.manager (.words a s.selection b c d)))

/-- A run in which no such event for window `id` arrives. -/
inductive Quiet (id : UInt32) (a : State lim) : State lim → Prop where
  | refl : Quiet id a a
  | observe {s : State lim} {n : Nat} {e : ServerEvent} : Quiet id a s → ¬ s.News id n e → Quiet id a (s.observe n e)
  | delivered {s : State lim} (d : Sequence.Delivery) : Quiet id a s → Quiet id a (s.delivered d)
  | poll {s : State lim} {q : Sequence.State} {caps : Request.Caps} {w : Write lim} : Quiet id a s →
      s.poll q caps = .ok (some w) → Quiet id a w.state
  | coordinate {s : State lim} (peer : Option UInt32) : Quiet id a s → Quiet id a (s.coordinate peer)

/-- Nothing is known that makes the current read old. -/
def State.Fresh (s : State lim) : Prop := s.dirty = false ∧ s.announced = false

/-- The watch of `p` writes exactly this request, which is number `n` on the connection, and waits for its answer. -/
def State.Asks (p : State lim) (n : Nat) (op : WindowRequest) (t : State lim) : Prop :=
  ∃ (q : Sequence.State) (caps : Request.Caps) (w : Write lim) (sent : Sequence.Sent),
    p.poll q caps = .ok (some w) ∧ w.state = t ∧ n = q.next ∧ t.waiting = some n ∧
    q.issue lim caps (.window op) 0 = .ok (some sent) ∧ sent.entry.sync = false ∧ w.bytes = sent.bytes ∧
    w.seq = sent.state

/-- The request for the settings of the watched window, with one atom as name and as type, no deletion, and at most as
many words as the reader takes. -/
def State.wanted (p : State lim) (id : UInt32) : WindowRequest :=
  .getProperty false id p.propertyAtom p.propertyAtom 0 (wordLimit lim).toUInt32

/-- Request `n` reads the settings of window `id`, and `a` is the state right after it was written. -/
def Asked (id : UInt32) (n : Nat) (a : State lim) : Prop :=
  ∃ p, Reach p ∧ p.owner = some id ∧ p.Asks n (p.wanted id) a

/-- In state `s` the read of window `id` that began at `a` still holds. -/
def State.Holds (s : State lim) (id : UInt32) (a : State lim) : Prop :=
  (s.owner = none ∨ s.owner = some id) ∧ (s.Fresh → Quiet id a s)

/-- The answer `d` to request `n` holds a whole property that the reader accepts with this serial and these
preferences. -/
def Answered (b : State lim) (n : Nat) (d : Sequence.Delivery) (serial : UInt32) (prefs : XSettings.Preferences) :
    Prop :=
  d.state.acknowledged = n ∧ d.response.sequence = n.toUInt16 ∧ ∃ seq bytes snap,
    d.response = .reply ⟨seq,.property 8 b.propertyAtom 0 bytes⟩ ∧ bytes.size ≤ 4 * wordLimit lim ∧
    XSettings.decode lim bytes = .ok snap ∧ snap.serial = serial ∧ snap.preferences = .ok prefs

/-- `s` keeps a sample: the settings of window `id`, read since `a`. -/
def State.Sampled (s : State lim) (id : UInt32) (a : State lim) (serial : UInt32) (prefs : XSettings.Preferences) :
    Prop :=
  s.Holds id a ∧ ∃ b n d, Reach b ∧ Asked id n a ∧ b.Holds id a ∧ Answered b n d serial prefs

/-- How this serial and these preferences were published. The settings of window `id` were read. Afterwards the server was asked for
the owner of the selection again, and named the same window. The watch still has this window, and from the write of the
read until this answer no news about it arrived. -/
def Published (serial : UInt32) (prefs : XSettings.Preferences) : Prop :=
  ∃ (c a p t : State lim) (id : UInt32) (n : Nat) (seq : UInt16) (d : Sequence.Delivery), Reach c ∧ c.Sampled id a serial prefs ∧
    c.owner = some id ∧ Quiet id a c ∧ Reach p ∧ p.Sampled id a serial prefs ∧
    p.Asks n (.getSelectionOwner p.selection) t ∧ d.state.acknowledged = n ∧
    d.response = .reply ⟨seq,.selectionOwner id⟩

private structure Inv (s : State lim) : Prop where
  masks : s.maskSerial.isSome → (s.phase matches .discover _ | .release _ | .restore) = true
  settled : s.waiting = none → s.maskSerial = none
  read : s.phase = .property → ∀ n, s.waiting = some n → s.fence = false →
    ∃ id a, Asked id n a ∧ s.Holds id a
  sample : ∀ v, s.phase = .verify (some v) → ∃ id a, s.Sampled id a v.serial v.prefs
  query : ∀ v, s.phase = .verify (some v) → ∀ n, s.waiting = some n → s.fence = false →
    ∃ id a p t, s.Sampled id a v.serial v.prefs ∧ Reach p ∧ p.Sampled id a v.serial v.prefs ∧
      p.Asks n (.getSelectionOwner p.selection) t
  shown : ∀ k, s.serial = some k → Published (lim := lim) k s.preferences
  empty : s.serial = none → s.preferences = {}

private theorem Holds.move {s t : State lim} {id a} (h : s.Holds id a)
    (own : t.owner = none ∨ t.owner = s.owner)
    (more : t.Fresh → s.Fresh ∧ (Quiet id a s → Quiet id a t)) : t.Holds id a := by
  refine ⟨?_,fun f => (more f).2 (h.2 (more f).1)⟩
  rcases own with own | own
  · exact .inl own
  · rw [own]; exact h.1

/-- What an event does to a watch that waits, reads or verifies. -/
private theorem observe_cases {s : State lim} (busy : ∀ x, s.phase = x → x ≠ .idle) (n : Nat) (e : ServerEvent) :
    (((s.observe n e).phase = .discover none ∨ (s.observe n e).phase = .idle) ∧ (s.observe n e).maskSerial = s.maskSerial ∧
      s.waiting = none ∧ (s.observe n e).waiting = none) ∨
    ((s.observe n e).phase = s.phase ∧ (s.observe n e).waiting = s.waiting ∧ (s.observe n e).fence = s.fence ∧
      (s.observe n e).maskSerial = s.maskSerial ∧
      ((s.observe n e).owner = none ∨ (s.observe n e).owner = s.owner) ∧
      ((s.observe n e).Fresh → s.Fresh ∧ ∀ id, (s.owner = none ∨ s.owner = some id) → ¬ s.News id n e)) := by
  have idle : (s.phase matches .idle) = false := by
    cases h : s.phase <;> first | rfl | exact absurd rfl (busy _ h)
  have still (x : State lim) (p : x.phase = s.phase) : schedule x = x := by
    unfold schedule
    rw [p]
    simp only [idle,Bool.not_false,Bool.or_true,↓reduceIte]
  unfold State.observe
  split
  · rename_i seq
    refine .inr ⟨rfl,rfl,rfl,rfl,.inr rfl,fun f => ⟨f,fun id _ news => ?_⟩⟩
    rw [news.1] at seq
    simp at seq
  rename_i seq
  split
  · rename_i w atom a selection b c d data
    split
    · rename_i good
      rw [still {s with announced := true,retries := 1} rfl]
      exact .inr ⟨rfl,rfl,rfl,rfl,.inr rfl,fun f => nomatch f.2⟩
    · rename_i bad
      refine .inr ⟨rfl,rfl,rfl,rfl,.inr rfl,fun f => ⟨f,fun id _ news => bad ?_⟩⟩
      obtain ⟨_,⟨_,_,⟨_,_,h⟩ | h⟩ | ⟨sent,⟨m,root,le⟩,_,_,_,_,h⟩⟩ := news
      · rw [data] at h; cases h
      · rw [data] at h; cases h
      · rw [data] at h; cases h
        simp [sent,root,le]
  · rename_i event window data
    split
    · rename_i good
      by_cases free : (s.waiting.isNone && !s.grabbed) = true
      · refine .inl ?_
        simp only [free,↓reduceIte]
        simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at free
        simp only [schedule,clear,free.1,Option.isSome_none,Bool.not_true,Bool.or_self,Bool.false_eq_true,
          ↓reduceIte]
        exact ⟨.inl trivial,trivial,trivial,trivial⟩
      · simp only [free,Bool.false_eq_true,↓reduceIte]
        rw [still {clear s with watch := none,dirty := false,announced := true,retries := 1} rfl]
        exact .inr ⟨rfl,rfl,rfl,rfl,.inl rfl,fun f => nomatch f.2⟩
    · rename_i bad
      refine .inr ⟨rfl,rfl,rfl,rfl,.inr rfl,fun f => ⟨f,fun id _ news => bad ?_⟩⟩
      obtain ⟨_,⟨sent,⟨w,watch,rfl,nz,le⟩,⟨_,_,h⟩ | h⟩ | ⟨_,_,_,_,_,_,h⟩⟩ := news
      · rw [data] at h; cases h
      · rw [data] at h; cases h
        simp [sent,watch,nz,le]
      · rw [data] at h; cases h
  · rename_i window atom time deleted data
    split
    · rename_i good
      have p : ({if deleted then clear s else s with dirty := true} : State lim).phase = s.phase := by
        split <;> rfl
      rw [still _ p]
      refine .inr ⟨p,?_,?_,?_,.inr ?_,fun f => nomatch f.1⟩ <;> (split <;> rfl)
    · rename_i bad
      refine .inr ⟨rfl,rfl,rfl,rfl,.inr rfl,fun f => ⟨f,fun id _ news => bad ?_⟩⟩
      obtain ⟨_,⟨sent,⟨w,watch,rfl,nz,le⟩,⟨_,_,h⟩ | h⟩ | ⟨_,_,_,_,_,_,h⟩⟩ := news
      · rw [data] at h; cases h
        simp [sent,watch,nz,le]
      · rw [data] at h; cases h
      · rw [data] at h; cases h
  · rename_i no₁ no₂ no₃
    refine .inr ⟨rfl,rfl,rfl,rfl,.inr rfl,fun f => ⟨f,fun id _ news => ?_⟩⟩
    obtain ⟨_,⟨_,_,⟨_,_,h⟩ | h⟩ | ⟨_,_,_,_,_,_,h⟩⟩ := news
    · exact no₃ _ _ _ _ h
    · exact no₂ _ _ h
    · exact no₁ _ _ _ _ _ _ _ h

private theorem observe_shown (s : State lim) (n : Nat) (e : ServerEvent) :
    ((s.observe n e).serial = s.serial ∧ (s.observe n e).preferences = s.preferences) ∨
      ((s.observe n e).serial = none ∧ (s.observe n e).preferences = {}) := by
  have sched (x : State lim) : (schedule x).serial = x.serial ∧ (schedule x).preferences = x.preferences := by
    unfold schedule
    repeat' split
    all_goals exact ⟨rfl,rfl⟩
  unfold State.observe
  repeat' split
  all_goals first
    | exact .inl ⟨rfl,rfl⟩
    | (rw [(sched _).1,(sched _).2]; first
        | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩)

/-- A step that keeps the phase and what is known of the reads keeps the invariant. -/
private theorem Inv.keep {s t : State lim} (h : Inv s) (masks : t.maskSerial = s.maskSerial)
    (phase : t.phase = s.phase) (waiting : t.waiting = s.waiting) (fence : t.fence = s.fence)
    (own : t.owner = none ∨ t.owner = s.owner)
    (more : t.Fresh → s.Fresh ∧ ∀ id a, (s.owner = none ∨ s.owner = some id) → Quiet id a s → Quiet id a t)
    (shown : (t.serial = s.serial ∧ t.preferences = s.preferences) ∨ (t.serial = none ∧ t.preferences = {})) :
    Inv t := by
  have move {id a} (x : s.Holds id a) : t.Holds id a :=
    Holds.move x own fun f => ⟨(more f).1,(more f).2 id a x.1⟩
  refine ⟨by rw [masks,phase]; exact h.masks,by rw [masks,waiting]; exact h.settled,?_,?_,?_,?_,?_⟩
  · intro p n w f
    obtain ⟨id,a,asked,x⟩ := h.read (phase ▸ p) n (waiting ▸ w) (fence ▸ f)
    exact ⟨id,a,asked,move x⟩
  · intro v p
    obtain ⟨id,a,x,y⟩ := h.sample v (phase ▸ p)
    exact ⟨id,a,move x,y⟩
  · intro v p n w f
    obtain ⟨id,a,p',t',⟨x,y⟩,z⟩ := h.query v (phase ▸ p) n (waiting ▸ w) (fence ▸ f)
    exact ⟨id,a,p',t',⟨move x,y⟩,z⟩
  · intro k ser
    rcases shown with ⟨a,b⟩ | ⟨a,_⟩
    · rw [b]; exact h.shown k (a ▸ ser)
    · rw [a] at ser; cases ser
  · intro ser
    rcases shown with ⟨a,b⟩ | ⟨_,b⟩
    · rw [b]; exact h.empty (a ▸ ser)
    · exact b

/-- A state between two reads. -/
private theorem Inv.between {t : State lim}
    (masks : t.maskSerial.isSome → (t.phase matches .discover _ | .release _ | .restore) = true)
    (settled : t.waiting = none → t.maskSerial = none) (read : t.phase = .property → t.waiting = none)
    (verify : ∀ v, t.phase ≠ .verify (some v))
    (shown : ∀ k, t.serial = some k → Published (lim := lim) k t.preferences)
    (empty : t.serial = none → t.preferences = {}) : Inv t :=
  ⟨masks,settled,fun p n w => (by rw [read p] at w; cases w),fun v p => (verify v p).elim,
    fun v p => (verify v p).elim,shown,empty⟩

private theorem schedule_idle {s : State lim} (idle : s.phase = .idle) :
    (schedule s).maskSerial = s.maskSerial ∧ ((schedule s).phase = .idle ∨
      (((schedule s).phase = .property ∨ (schedule s).phase = .discover none) ∧ (schedule s).waiting = none)) := by
  cases w : s.waiting with
  | some =>
    have : schedule s = s := by simp only [schedule,w,Option.isSome_some,Bool.true_or,↓reduceIte]
    rw [this]; exact ⟨rfl,.inl idle⟩
  | none =>
    cases a : s.announced <;> cases b : s.dirty <;> cases e : s.watch <;> simp [schedule,w,idle,a,b,e]

private theorem observe_idle {s : State lim} (idle : s.phase = .idle) (n : Nat) (e : ServerEvent) :
    (s.observe n e).maskSerial = s.maskSerial ∧ ((s.observe n e).phase = .idle ∨
      (((s.observe n e).phase = .property ∨ (s.observe n e).phase = .discover none) ∧
        (s.observe n e).waiting = none)) := by
  unfold State.observe
  repeat' split
  all_goals first
    | exact ⟨rfl,.inl idle⟩
    | exact schedule_idle (s := {s with announced := true,retries := 1}) idle
    | exact schedule_idle (s := {s with dirty := true}) idle
    | exact schedule_idle (s := {clear s with dirty := true}) idle
    | exact schedule_idle (s := {clear s with watch := none,dirty := false,announced := true,retries := 1}) idle
    | exact schedule_idle
        (s := {clear s with watch := none,dirty := false,announced := true,retries := 1,phase := .idle}) rfl

private theorem Inv.observe {s : State lim} (h : Inv s) (n : Nat) (e : ServerEvent) : Inv (s.observe n e) := by
  have shown := observe_shown s n e
  have sh : (∀ k, (s.observe n e).serial = some k → Published (lim := lim) k (s.observe n e).preferences) ∧
      ((s.observe n e).serial = none → (s.observe n e).preferences = {}) := by
    rcases shown with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b]
    · exact ⟨h.shown,h.empty⟩
    · exact ⟨fun _ x => (nomatch x),fun _ => rfl⟩
  by_cases idle : s.phase = .idle
  · have none_ : s.maskSerial = none := by
      cases m : s.maskSerial with
      | none => rfl
      | some => have := h.masks (by rw [m]; rfl); rw [idle] at this; cases this
    obtain ⟨m,p⟩ := observe_idle idle n e
    refine .between (fun x => ?_) (fun _ => m.trans none_) ?_ ?_ sh.1 sh.2
    · rw [m,none_] at x; cases x
    · intro x; rcases p with p | ⟨_,w⟩
      · rw [p] at x; cases x
      · exact w
    · intro v x; rcases p with p | ⟨p | p,_⟩ <;> rw [p] at x <;> cases x
  · rcases observe_cases (s := s) (fun x p q => idle (p.trans q)) n e with
      ⟨p,m,w,w'⟩ | ⟨p,w,f,m,own,more⟩
    · refine .between ?_ (fun _ => m.trans (h.settled w)) (fun _ => w') ?_ sh.1 sh.2
      · intro x; rw [m,h.settled w] at x; cases x
      · intro v x; rcases p with p | p <;> rw [p] at x <;> cases x
    · exact h.keep m p w f own (fun fr => ⟨(more fr).1,fun id a o q => q.observe ((more fr).2 id o)⟩) shown

private theorem Inv.coordinate {s : State lim} (h : Inv s) (peer : Option UInt32) : Inv (s.coordinate peer) := by
  have facts : (s.coordinate peer).phase = s.phase ∧ (s.coordinate peer).maskSerial = s.maskSerial ∧
      (s.coordinate peer).waiting = s.waiting ∧ (s.coordinate peer).fence = s.fence ∧
      (s.coordinate peer).owner = s.owner ∧ (s.coordinate peer).dirty = s.dirty ∧
      (s.coordinate peer).announced = s.announced ∧ (s.coordinate peer).serial = s.serial ∧
      (s.coordinate peer).preferences = s.preferences := by
    unfold State.coordinate
    repeat' split
    all_goals first
      | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      | (refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
         simp only [State.owner,Option.map_map]
         rfl)
  obtain ⟨p,m,w,f,o,d,a,x,y⟩ := facts
  exact h.keep m p w f (.inr o) (fun fr => ⟨⟨d ▸ fr.1,a ▸ fr.2⟩,fun _ _ _ q => q.coordinate peer⟩) (.inl ⟨x,y⟩)

private theorem loop_holds {P : Acc lim → Prop} {jobs : List Op} {a b : Acc lim}
    {f : Op → Acc lim → Result (ForInStep (Acc lim))} (ok : forIn jobs a f = .ok b) (begin : P a)
    (step : ∀ job ∈ jobs, ∀ x y, f job x = .ok y → ∃ z, y = .yield z ∧ (P x → P z)) : P b := by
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

/-- Only the phases that change a subscription write a mask. -/
private theorem masked {s : State lim} {a : UInt32} {b : Values}
    (mem : Op.window (.changeWindowAttributes a b) ∈ plan s) :
    (s.phase matches .discover _ | .release _ | .restore) = true := by
  unfold plan at mem
  split at mem
  all_goals first
    | (rename_i h; rw [h]; done)
    | (exfalso; simp at mem; done)

/-- What a batch leaves alone, and which phases write a mask. -/
private theorem poll_facts {s : State lim} {q : Sequence.State} {caps : Request.Caps} {w : Write lim}
    (ok : s.poll q caps = .ok (some w)) : s.waiting = none ∧ w.state.waiting ≠ none ∧
      w.state.phase = s.phase ∧ w.state.owner = s.owner ∧ w.state.announced = s.announced ∧
      w.state.serial = s.serial ∧ w.state.preferences = s.preferences ∧
      (s.phase = .property ∨ w.state.dirty = s.dirty) ∧
      (w.state.maskSerial.isSome → s.maskSerial.isSome ∨
        (s.phase matches .discover _ | .release _ | .restore) = true) := by
  simp only [State.poll,pure,Except.pure] at ok
  split at ok <;> try solve | cases ok
  rename_i free
  simp only [Bool.or_eq_true,not_or,Bool.not_eq_true,Option.isSome_eq_false_iff,Option.isNone_iff_eq_none] at free
  split at ok <;> try solve | cases ok
  generalize (if s.phase matches .discover .. | .attributes .. then 1 else 0) = reserve at ok
  split at ok
  · simp only [bind,Except.bind] at ok
    repeat' split at ok <;> try solve | cases ok | contradiction
    cases ok
    exact ⟨free.1,by simp,rfl,rfl,rfl,rfl,rfl,.inr rfl,fun h => .inl h⟩
  simp only [bind,Except.bind] at ok
  split at ok <;> try solve | cases ok | contradiction
  rename_i result run
  obtain ⟨u,state,bytes⟩ := result
  have keep : state.phase = s.phase ∧ state.owner = s.owner ∧ state.announced = s.announced ∧
      state.serial = s.serial ∧ state.preferences = s.preferences ∧
      (state.maskSerial.isSome → s.maskSerial.isSome ∨
        (s.phase matches .discover _ | .release _ | .restore) = true) := by
    refine loop_holds (P := fun x : Acc lim => x.2.1.phase = s.phase ∧ x.2.1.owner = s.owner ∧
      x.2.1.announced = s.announced ∧ x.2.1.serial = s.serial ∧ x.2.1.preferences = s.preferences ∧
      (x.2.1.maskSerial.isSome → s.maskSerial.isSome ∨
        (s.phase matches .discover _ | .release _ | .restore) = true)) run
      ⟨rfl,rfl,rfl,rfl,rfl,fun h => .inl h⟩ ?_
    intro job mem x y updated
    obtain ⟨u,watch,data⟩ := x
    cases job with
    | server grab =>
      dsimp only at updated
      split at updated <;> try contradiction
      cases updated
      exact ⟨_,rfl,fun h => h⟩
    | window op =>
      dsimp only at updated
      split at updated <;> try contradiction
      rename_i result issued
      cases result with
      | none => contradiction
      | some sent =>
        by_cases isMask : ∃ a b, op = .changeWindowAttributes a b
        · obtain ⟨_,_,rfl⟩ := isMask
          have here := masked mem
          dsimp only at updated
          repeat' split at updated <;> try contradiction
          all_goals cases updated
          all_goals refine ⟨_,rfl,fun ⟨a,b,c,d,e,f⟩ => ⟨a,?_,c,d,e,fun _ => .inr here⟩⟩
          all_goals first
            | exact b
            | (simp only [State.owner,Option.map_map] at b ⊢; exact b)
        · cases op
          case changeWindowAttributes a b => exact (isMask ⟨a,b,rfl⟩).elim
          all_goals
            dsimp only at updated
            split at updated <;> try contradiction
            cases updated
            exact ⟨_,rfl,fun h => h⟩
  obtain ⟨a,b,c,d,e,f⟩ := keep
  split at ok <;> try contradiction
  cases ok
  refine ⟨free.1,nofun,a,b,c,d,e,?_,f⟩
  cases s.phase <;> first | exact .inl rfl | exact .inr rfl

/-- A read or a query is one request, and its number is the next one of the connection. -/
private theorem poll_asks {s : State lim} {q : Sequence.State} {caps : Request.Caps} {w : Write lim}
    {op : WindowRequest} (ok : s.poll q caps = .ok (some w)) (one : plan s = [.window op])
    (plain : ∀ a b, op ≠ .changeWindowAttributes a b) (open_ : w.state.fence = false) :
    s.Asks q.next op w.state := by
  have whole := ok
  simp only [State.poll,one,pure,Except.pure] at ok
  split at ok <;> try solve | cases ok
  split at ok <;> try solve | cases ok
  generalize (if s.phase matches .discover .. | .attributes .. then 1 else 0) = reserve at ok
  split at ok
  · simp only [bind,Except.bind] at ok
    repeat' split at ok <;> try solve | cases ok | contradiction
    cases ok
    cases open_
  simp only [bind,Except.bind,List.forIn_cons,List.forIn_nil] at ok
  cases issued : q.issue lim caps (.window op) 0 with
  | error => rw [issued] at ok; cases ok
  | ok found =>
  cases found with
  | none => rw [issued] at ok; cases ok
  | some sent =>
  rw [issued] at ok
  dsimp only at ok
  cases sync : sent.entry.sync with
  | true => rw [sync] at ok; cases ok
  | false =>
  have next : sent.state.next - 1 = q.next := by
    rw [(Sequence.State.issue_push issued).1.next]; exact Nat.add_sub_cancel ..
  simp only [sync,Bool.false_eq_true,↓reduceIte] at ok
  cases op
  case changeWindowAttributes => exact (plain _ _ rfl).elim
  all_goals
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i got
    cases got
    dsimp only at ok
    split at ok <;> try contradiction
    cases ok
    exact ⟨q,caps,_,sent,whole,rfl,rfl,congrArg some next,issued,sync,by simp,rfl⟩

private theorem Inv.poll {s : State lim} (reach : Reach s) (h : Inv s) {q : Sequence.State} {caps : Request.Caps}
    {w : Write lim} (ok : s.poll q caps = .ok (some w)) : Inv w.state := by
  obtain ⟨free,busy,phase,own,ann,ser,pre,dirty,masks⟩ := poll_facts ok
  have clean := h.settled free
  have move {v id a} (p : w.state.phase = .verify v) (x : s.Holds id a) : w.state.Holds id a := by
    refine Holds.move x (.inr own) fun f => ⟨⟨?_,ann ▸ f.2⟩,fun q => q.poll ok⟩
    rcases dirty with bad | same
    · rw [← phase,p] at bad; cases bad
    · rw [← same]; exact f.1
  refine ⟨fun x => ?_,fun x => (busy x).elim,fun p n wt f => ?_,fun v p => ?_,fun v p n wt f => ?_,?_,?_⟩
  · rw [phase]
    refine (masks x).resolve_left ?_
    rw [clean]; exact nofun
  · rw [phase] at p
    cases watch : s.watch with
    | none =>
      have : plan s = [] := by unfold plan; rw [p,watch]; rfl
      simp only [State.poll,this,List.isEmpty_nil,↓reduceIte,pure,Except.pure] at ok
      split at ok <;> cases ok
    | some x =>
      have asks := poll_asks (op := s.wanted x.id) ok (by unfold plan; rw [p,watch]; rfl) (fun _ _ => nofun) f
      have num : n = q.next := by
        obtain ⟨_,_,_,_,_,_,eq,wt',_⟩ := asks
        rw [wt] at wt'; exact Option.some.inj wt'
      refine ⟨x.id,w.state,⟨s,reach,by rw [State.owner,watch]; rfl,num ▸ asks⟩,.inr ?_,fun _ => .refl⟩
      rw [own,State.owner,watch]; rfl
  · obtain ⟨id,a,x,y⟩ := h.sample v (phase ▸ p)
    exact ⟨id,a,move p x,y⟩
  · obtain ⟨id,a,x,y⟩ := h.sample v (phase ▸ p)
    have asks := poll_asks (op := .getSelectionOwner s.selection) ok (by unfold plan; rw [← phase,p]) (fun _ _ => nofun) f
    have num : n = q.next := by
      obtain ⟨_,_,_,_,_,_,eq,wt',_⟩ := asks
      rw [wt] at wt'; exact Option.some.inj wt'
    exact ⟨id,a,s,w.state,⟨move p x,y⟩,reach,⟨x,y⟩,num ▸ asks⟩
  · rw [ser,pre]; exact h.shown
  · rw [ser,pre]; exact h.empty

private theorem schedule_facts (x : State lim) : (schedule x).waiting = x.waiting ∧
    (schedule x).maskSerial = x.maskSerial ∧ (schedule x).serial = x.serial ∧
    (schedule x).preferences = x.preferences ∧ (schedule x).owner = x.owner ∧
    ((schedule x = x) ∨ (schedule x).phase = .property ∨ (schedule x).phase = .discover none) := by
  cases w : x.waiting <;> cases p : x.phase <;> cases a : x.announced <;> cases b : x.dirty <;>
    cases e : x.watch <;> simp [schedule,State.owner,w,p,a,b,e]

/-- After an answer nothing is waited for. -/
private theorem Inv.answered {x : State lim} (w : x.waiting = none) (m : x.maskSerial = none)
    (shown : ∀ k, x.serial = some k → Published (lim := lim) k x.preferences)
    (empty : x.serial = none → x.preferences = {})
    (ver : ∀ v, x.phase = .verify (some v) → ∃ id a, (schedule x).Sampled id a v.serial v.prefs) :
    Inv (schedule x) := by
  obtain ⟨w',m',ser,pre,_,phase⟩ := schedule_facts x
  rw [w] at w'
  rw [m] at m'
  refine ⟨fun h => ?_,fun _ => m',fun _ n h => ?_,fun v p => ?_,fun _ _ n h => ?_,?_,?_⟩
  · rw [m'] at h; cases h
  · rw [w'] at h; cases h
  · rcases phase with same | p' | p'
    · exact ver v (same ▸ p)
    · rw [p'] at p; cases p
    · rw [p'] at p; cases p
  · rw [w'] at h; cases h
  · rw [ser,pre]; exact shown
  · rw [ser,pre]; exact empty

private theorem sample_ok {s : State lim} {r : Sequence.Response} {v : Sample} (h : sample s r = some v) :
    ∃ seq bytes snap, r = .reply ⟨seq,.property 8 s.propertyAtom 0 bytes⟩ ∧ bytes.size ≤ 4 * wordLimit lim ∧
      XSettings.decode lim bytes = .ok snap ∧ snap.serial = v.serial ∧ snap.preferences = .ok v.prefs := by
  unfold sample at h
  split at h <;> try contradiction
  rename_i seq atom bytes
  simp only [bind,Option.bind_eq_some_iff,guard,pure,failure] at h
  obtain ⟨_,good,snap,read,prefs,ok,eq⟩ := h
  split at good <;> try contradiction
  rename_i both
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at both
  cases eq
  have parsed {α : Type} {x : Result α} {y : α} (h : x.toOption = some y) : x = .ok y := by
    cases x <;> cases h; rfl
  exact ⟨_,_,snap,by rw [both.1],both.2,parsed read,rfl,parsed ok⟩

/-- The watched window belongs to another program, so it is not the null window. -/
private def Foreign (s : State lim) : Prop :=
  ∀ id, (s.owner = some id ∨ s.phase = .attributes id) → valid s id = true

private theorem owner_answer {s : State lim} {r : Sequence.Response} (ok : valid s (ownerOf r) = true) :
    ∃ seq, r = .reply ⟨seq,.selectionOwner (ownerOf r)⟩ := by
  unfold ownerOf at ok ⊢
  split at ok
  · exact ⟨_,rfl⟩
  · simp [valid,SelectionPeer.foreign] at ok

/-- The answer to the write that the watch waits for. -/
private theorem delivered_answer {s : State lim} {d : Sequence.Delivery} (hit : s.matchesDelivery d = true)
    (mask : ¬ s.maskSerial = some d.state.acknowledged) (fence : s.fence = false) :
    s.delivered d =
      schedule (ready {s with waiting := none,maskSerial := none,fence := false} d.response) := by
  have maskNe : (s.maskSerial == some d.state.acknowledged) = false := by simpa using mask
  simp only [State.delivered,Id.run,pure,hit,maskNe,fence,Bool.not_true,Bool.false_eq_true,↓reduceIte]

/-- The answer to a write that only makes room in the queue. -/
private theorem delivered_fence {s : State lim} {d : Sequence.Delivery} (hit : s.matchesDelivery d = true)
    (mask : ¬ s.maskSerial = some d.state.acknowledged) (fence : s.fence = true) :
    ∃ b : Bool, s.delivered d = schedule (if b then
      {s with waiting := none,maskSerial := none,fence := false,phase := .idle}
      else {s with waiting := none,maskSerial := none,fence := false}) := by
  have maskNe : (s.maskSerial == some d.state.acknowledged) = false := by simpa using mask
  refine ⟨s.watch.isNone && (s.phase matches .restore | .property | .verify ..),?_⟩
  simp only [State.delivered,Id.run,pure,hit,maskNe,fence,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  generalize (s.watch.isNone && _) = b
  cases b <;> rfl

private theorem ready_facts {t : State lim} (r : Sequence.Response) (w : t.waiting = none)
    (m : t.maskSerial = none) : (ready t r).waiting = none ∧ (ready t r).maskSerial = none := by
  unfold ready
  simp only [Id.run,pure]
  repeat' split
  all_goals first
    | exact ⟨w,m⟩
    | (unfold lost; dsimp only; split <;> exact ⟨w,m⟩)

/-- Only the verification publishes; every other answer keeps what is shown, or clears it. -/
private theorem ready_shown {t : State lim} (r : Sequence.Response) :
    ((ready t r).serial = t.serial ∧ (ready t r).preferences = t.preferences) ∨
    ((ready t r).serial = none ∧ (ready t r).preferences = {}) ∨
    (∃ v, t.phase = .verify (some v) ∧ t.owner = some (ownerOf r) ∧ t.Fresh ∧
      (ready t r).serial = some v.serial ∧ (ready t r).preferences = v.prefs) := by
  have lost_ (id) : (lost t id).serial = none ∧ (lost t id).preferences = {} := by
    unfold lost; dsimp only; split <;> exact ⟨rfl,rfl⟩
  cases p : t.phase with
  | verify snap =>
    simp only [ready,p,Id.run,pure]
    split
    · exact .inr (.inl (lost_ _))
    rename_i own
    split
    · exact .inl ⟨rfl,rfl⟩
    rename_i fresh
    simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at fresh
    cases snap with
    | none => exact .inr (.inl ⟨rfl,rfl⟩)
    | some v => exact .inr (.inr ⟨v,rfl,by simpa using own,fresh,rfl,rfl⟩)
  | _ =>
    simp only [ready,p,Id.run,pure]
    repeat' split
    all_goals first
      | exact .inl ⟨rfl,rfl⟩
      | exact .inr (.inl ⟨rfl,rfl⟩)
      | exact .inr (.inl (lost_ _))
      | exact .inl ⟨trivial,trivial⟩

/-- Only the answer to the read gives a sample. -/
private theorem ready_sample {t : State lim} {r : Sequence.Response} {v : Sample}
    (p : (ready t r).phase = .verify (some v)) :
    t.phase = .property ∧ sample t r = some v ∧ ready t r = {t with phase := .verify (some v)} := by
  have lost_ (id) : (lost t id).phase ≠ .verify (some v) := by
    unfold lost; dsimp only; split <;> exact nofun
  cases q : t.phase <;> simp only [ready,q,Id.run,pure] at p ⊢
  all_goals repeat' split at p
  all_goals first
    | exact (lost_ _ p).elim
    | cases p; done
    | (rw [q] at p; cases p; done)
    | skip
  rename_i here _ other
  have got : sample t r = some v := by
    injection p
  refine ⟨trivial,got,?_⟩
  simp only [here,Bool.false_eq_true,↓reduceIte]
  rw [got]

private theorem Inv.delivered {s : State lim} (reach : Reach s) (h : Inv s) (foreign : Foreign s)
    (d : Sequence.Delivery) : Inv (s.delivered d) := by
  by_cases hit : ¬ s.matchesDelivery d = true
  · have eq : s.delivered d = s := by simp only [State.delivered,Id.run,hit]; rfl
    exact h.keep (by rw [eq]) (by rw [eq]) (by rw [eq]) (by rw [eq]) (.inr (by rw [eq]))
      (fun f => ⟨eq ▸ f,fun _ _ _ q => q.delivered d⟩) (.inl (by rw [eq]; exact ⟨rfl,rfl⟩))
  replace hit := Decidable.not_not.mp hit
  by_cases mask : s.maskSerial = some d.state.acknowledged
  · have p := h.masks (by rw [mask]; rfl)
    have maskEq : (s.maskSerial == some d.state.acknowledged) = true := by simpa using mask
    cases q : s.phase <;> rw [q] at p <;> first | (cases p; done) | skip
    all_goals
      simp only [State.delivered,Id.run,pure,hit,maskEq,q,clear,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    · exact .between nofun (fun _ => rfl) nofun nofun h.shown h.empty
    all_goals exact .between nofun (fun _ => rfl) nofun nofun nofun fun _ => rfl
  have waits : s.waiting = some d.state.acknowledged ∧ d.response.sequence = d.state.acknowledged.toUInt16 := by
    simp only [State.matchesDelivery,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hit
    exact ⟨hit.2.resolve_right fun x => mask x.1.1,hit.1⟩
  have quiet {id a} (q : Quiet id a s) : Quiet id a (s.delivered d) := q.delivered d
  cases fence : s.fence with
  | true =>
    obtain ⟨b,eq⟩ := delivered_fence hit mask fence
    rw [eq] at quiet ⊢
    cases b with
    | true => exact .answered rfl rfl h.shown h.empty nofun
    | false =>
      refine .answered rfl rfl h.shown h.empty fun v p => ?_
      obtain ⟨id,a,x,y⟩ := h.sample v p
      have same : schedule {s with waiting := none,maskSerial := none,fence := false} =
          ({s with waiting := none,maskSerial := none,fence := false} : State lim) := by
        have p : s.phase = .verify (some v) := p
        simp only [schedule,p,Bool.not_false,Bool.or_true,↓reduceIte]
      simp only [Bool.false_eq_true,↓reduceIte] at quiet ⊢
      rw [same] at quiet ⊢
      exact ⟨id,a,Holds.move x (.inr rfl) fun f => ⟨f,quiet⟩,y⟩
  | false =>
    rw [delivered_answer hit mask fence] at quiet ⊢
    generalize eq : ({s with waiting := none,maskSerial := none,fence := false} : State lim) = t at quiet ⊢
    have w : t.waiting = none := by rw [← eq]
    have m : t.maskSerial = none := by rw [← eq]
    have phase : t.phase = s.phase := by rw [← eq]
    have own : t.owner = s.owner := by rw [← eq]; rfl
    have fr : t.Fresh = s.Fresh := by rw [← eq]; rfl
    have ser : t.serial = s.serial := by rw [← eq]
    have pre : t.preferences = s.preferences := by rw [← eq]
    have shown := ready_shown (t := t) d.response
    refine .answered (ready_facts _ w m).1 (ready_facts _ w m).2 ?_ ?_ fun v p => ?_
    · intro k is
      rcases shown with ⟨a,b⟩ | ⟨a,b⟩ | ⟨v,p,o,f,a,b⟩
      · rw [b,pre]; exact h.shown k (by rw [← ser,← a]; exact is)
      · rw [a] at is; cases is
      · rw [a] at is; cases is
        rw [b]
        rw [phase] at p
        rw [own] at o
        rw [fr] at f
        obtain ⟨id,a',p',t',x,rp,y,asks⟩ := h.query v p _ waits.1 fence
        have same : ownerOf d.response = id := by
          rcases x.1.1 with none_ | some_
          · rw [none_] at o; cases o
          · rw [some_] at o; exact (Option.some.inj o).symm
        obtain ⟨seq,answer⟩ := owner_answer (foreign _ (.inl o))
        rw [same] at answer o
        exact ⟨s,a',p',t',id,_,seq,d,reach,x,o,x.1.2 f,rp,y,asks,rfl,answer⟩
    · intro is
      rcases shown with ⟨a,b⟩ | ⟨a,b⟩ | ⟨v,p,o,f,a,b⟩
      · rw [b,pre]; exact h.empty (by rw [← ser,← a]; exact is)
      · exact b
      · rw [a] at is; cases is
    · obtain ⟨pp,got,whole⟩ := ready_sample p
      rw [phase] at pp
      obtain ⟨id,a,asked,holds⟩ := h.read pp _ waits.1 fence
      rw [whole] at quiet ⊢
      have same : schedule {t with phase := .verify (some v)} =
          ({t with phase := .verify (some v)} : State lim) := by
        simp only [schedule,Bool.not_false,Bool.or_true,↓reduceIte]
      rw [same] at quiet ⊢
      refine ⟨id,a,Holds.move holds (.inr own) fun f => ⟨fr ▸ f,quiet⟩,s,_,d,reach,asked,holds,rfl,waits.2,?_⟩
      have := sample_ok got
      rw [← eq] at this
      exact this

/-- What a step may do to the setup and to the watched window. -/
private def Follows (s t : State lim) : Prop :=
  t.info = s.info ∧ t.grant = s.grant ∧ ∀ id, (t.owner = some id ∨ t.phase = .attributes id) →
    (s.owner = some id ∨ s.phase = .attributes id) ∨ valid s id = true

private theorem Follows.trans {s t u : State lim} (a : Follows s t) (b : Follows t u) : Follows s u := by
  refine ⟨b.1.trans a.1,b.2.1.trans a.2.1,fun id h => ?_⟩
  rcases b.2.2 id h with h | h
  · exact a.2.2 id h
  · refine .inr ?_
    unfold valid at h ⊢
    rw [a.1,a.2.1] at h; exact h

private theorem schedule_follows (s : State lim) : Follows s (schedule s) := by
  have ⟨_,_,_,_,own,phase⟩ := schedule_facts s
  refine ⟨?_,?_,fun id h => ?_⟩
  · unfold schedule; repeat' split
    all_goals rfl
  · unfold schedule; repeat' split
    all_goals rfl
  · rcases h with h | h
    · exact .inl (.inl (own ▸ h))
    · rcases phase with p | p | p
      · exact .inl (.inr (p ▸ h))
      · rw [p] at h; cases h
      · rw [p] at h; cases h

private theorem ready_follows (s : State lim) (r : Sequence.Response) : Follows s (ready s r) := by
  have lost_ (id) : Follows s (lost s id) := by
    unfold lost; dsimp only; split
    all_goals exact ⟨rfl,rfl,fun _ h => .inl (.inl (h.resolve_right nofun))⟩
  have still {t : State lim} (i : t.info = s.info) (g : t.grant = s.grant) (o : t.owner = none ∨ t.owner = s.owner)
      (p : ∀ id, t.phase ≠ .attributes id) : Follows s t := by
    refine ⟨i,g,fun id h => .inl (.inl ?_)⟩
    have h := h.resolve_right (p id)
    rcases o with o | o <;> rw [o] at h
    · cases h
    · exact h
  cases p : s.phase with
  | discover m =>
    simp only [ready,p,Id.run,pure]
    split
    · rename_i good
      simp only [Bool.and_eq_true] at good
      refine ⟨rfl,rfl,fun id h => ?_⟩
      rcases h with h | h
      · exact .inl (.inl h)
      · cases h; exact .inr good.2
    · exact still rfl rfl (.inr rfl) nofun
  | attributes w =>
    simp only [ready,p,Id.run,pure]
    split
    · refine ⟨rfl,rfl,fun id h => ?_⟩
      rcases h with h | h
      · cases h; exact .inl (.inr p)
      · cases h
    · exact still rfl rfl (.inr rfl) nofun
  | _ =>
    simp only [ready,p,Id.run,pure]
    repeat' split
    all_goals first
      | exact lost_ _
      | exact still rfl rfl (.inr rfl) nofun
      | exact still rfl rfl (.inl rfl) nofun

private theorem poll_fixed {s : State lim} {q : Sequence.State} {caps : Request.Caps} {w : Write lim}
    (ok : s.poll q caps = .ok (some w)) : w.state.info = s.info ∧ w.state.grant = s.grant := by
  simp only [State.poll,pure,Except.pure] at ok
  split at ok <;> try solve | cases ok
  split at ok <;> try solve | cases ok
  generalize (if s.phase matches .discover .. | .attributes .. then 1 else 0) = reserve at ok
  split at ok
  · simp only [bind,Except.bind] at ok
    repeat' split at ok <;> try solve | cases ok | contradiction
    cases ok
    exact ⟨rfl,rfl⟩
  simp only [bind,Except.bind] at ok
  split at ok <;> try solve | cases ok | contradiction
  rename_i result run
  obtain ⟨u,state,bytes⟩ := result
  have keep : state.info = s.info ∧ state.grant = s.grant := by
    refine loop_holds (P := fun x : Acc lim => x.2.1.info = s.info ∧ x.2.1.grant = s.grant) run ⟨rfl,rfl⟩ ?_
    intro job _ x y updated
    obtain ⟨u,watch,data⟩ := x
    repeat' split at updated <;> try contradiction
    all_goals cases updated
    all_goals exact ⟨_,rfl,fun h => h⟩
  split at ok <;> try contradiction
  cases ok
  exact keep

private theorem Step.follows {s t : State lim} (h : Step s t) : Follows s t := by
  have same {t : State lim} (i : t.info = s.info) (g : t.grant = s.grant) (o : t.owner = none ∨ t.owner = s.owner)
      (p : t.phase = .idle ∨ t.phase = s.phase) : Follows s t := by
    refine ⟨i,g,fun id h => .inl ?_⟩
    rcases h with h | h
    · rcases o with o | o <;> rw [o] at h
      · cases h
      · exact .inl h
    · rcases p with p | p <;> rw [p] at h
      · cases h
      · exact .inr h
  cases h with
  | observe n e =>
    unfold State.observe
    repeat' split
    all_goals first
      | exact same rfl rfl (.inr rfl) (.inr rfl)
      | refine Follows.trans ?_ (schedule_follows _)
    all_goals first
      | exact same rfl rfl (.inr rfl) (.inr rfl)
      | exact same rfl rfl (.inl rfl) (.inr rfl)
      | exact same rfl rfl (.inl rfl) (.inl rfl)
  | delivered d =>
    unfold State.delivered
    simp only [Id.run,pure]
    repeat' split
    all_goals first
      | exact same rfl rfl (.inr rfl) (.inr rfl)
      | exact same rfl rfl (.inl rfl) (.inr rfl)
      | refine Follows.trans ?_ (schedule_follows _)
    all_goals first
      | exact same rfl rfl (.inr rfl) (.inr rfl)
      | exact same rfl rfl (.inr rfl) (.inl rfl)
      | exact Follows.trans (t := {s with waiting := none,maskSerial := none,fence := false})
          (same rfl rfl (.inr rfl) (.inr rfl)) (ready_follows _ _)
  | poll ok =>
    obtain ⟨_,_,phase,own,_⟩ := poll_facts ok
    exact same (poll_fixed ok).1 (poll_fixed ok).2 (.inr own) (.inr phase)
  | coordinate peer =>
    unfold State.coordinate
    repeat' split
    all_goals first
      | exact same rfl rfl (.inr rfl) (.inr rfl)
      | (refine same rfl rfl (.inr ?_) (.inr rfl)
         simp only [State.owner,Option.map_map]
         rfl)

private theorem Reach.foreign {s : State lim} (h : Reach s) : Foreign s := by
  induction h with
  | start ok =>
    simp only [SettingsWatch.start,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    intro id h
    rcases h with h | h <;> cases h
  | step _ st ih =>
    have f := st.follows
    intro id h
    have ok : valid _ id = true := (f.2.2 id h).elim (ih id) fun h => h
    unfold valid at ok ⊢
    rw [f.1,f.2.1]; exact ok

private theorem Reach.inv {s : State lim} (h : Reach s) : Inv s := by
  induction h with
  | start ok =>
    simp only [SettingsWatch.start,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    exact .between nofun (fun _ => rfl) nofun nofun nofun fun _ => rfl
  | step r st ih =>
    cases st with
    | observe n e => exact ih.observe n e
    | delivered d => exact ih.delivered r r.foreign d
    | poll ok => exact ih.poll r ok
    | coordinate peer => exact ih.coordinate peer

/-- Preferences that are shown come from a whole read of the settings of the window which the server named as the owner
both before and after. -/
theorem Reach.published {s : State lim} (h : Reach s) {serial : UInt32} (shown : s.serial = some serial) :
    Published (lim := lim) serial s.preferences := h.inv.shown serial shown

/-- Without a serial there are no preferences. -/
theorem Reach.unpublished {s : State lim} (h : Reach s) (none_ : s.serial = none) : s.preferences = {} :=
  h.inv.empty none_

/-! ### A refused answer -/

/-- The watch waits for the answer to its read of the settings, which is request `n`. -/
def State.Reading (s : State lim) (n : Nat) : Prop :=
  s.phase = .property ∧ s.waiting = some n ∧ s.fence = false

/-- The request that the watch waits for is its own, and not one that only makes room in the queue. -/
def State.Direct (s : State lim) : Prop := s.fence = false

/-- The last read gave nothing that can be shown. The owner is still asked again. -/
def State.Refused (s : State lim) : Prop := s.phase = .verify none

private theorem Reading.matched {s : State lim} {d : Sequence.Delivery} (inv : Inv s) {n : Nat}
    (reading : s.Reading n) (hit : s.matchesDelivery d = true) :
    d.state.acknowledged = n ∧ d.response.sequence = n.toUInt16 ∧
      ¬ s.maskSerial = some d.state.acknowledged := by
  have mask : ¬ s.maskSerial = some d.state.acknowledged := by
    intro m
    have p := inv.masks (by rw [m]; rfl)
    rw [reading.1] at p; cases p
  simp only [State.matchesDelivery,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hit
  have w := hit.2.resolve_right fun x => mask x.1.1
  rw [reading.2.1] at w
  cases w
  exact ⟨rfl,hit.1,mask⟩

/-- No answer to the read shows anything new. An answer that is not a whole readable property leaves nothing behind that
could be shown later: the watch lets the window go, or it goes on without a sample. -/
theorem Reach.read_answer {s : State lim} (h : Reach s) {n : Nat} (reading : s.Reading n) {d : Sequence.Delivery}
    (hit : s.matchesDelivery d = true) :
    (((s.delivered d).serial = s.serial ∧ (s.delivered d).preferences = s.preferences) ∨
      ((s.delivered d).serial = none ∧ (s.delivered d).preferences = {})) ∧
    ((¬ ∃ serial prefs, Answered s n d serial prefs) →
      (s.delivered d).Refused ∨ (s.delivered d).owner = none) := by
  obtain ⟨number,seq,mask⟩ := Reading.matched h.inv reading hit
  rw [delivered_answer hit mask reading.2.2]
  generalize eq : ({s with waiting := none,maskSerial := none,fence := false} : State lim) = t
  have phase : t.phase = .property := by rw [← eq]; exact reading.1
  have ser : t.serial = s.serial := by rw [← eq]
  have pre : t.preferences = s.preferences := by rw [← eq]
  obtain ⟨_,_,ser',pre',own',phase'⟩ := schedule_facts (ready t d.response)
  constructor
  · rw [ser',pre',← ser,← pre]
    rcases ready_shown (t := t) d.response with a | a | ⟨v,p,_⟩
    · exact .inl a
    · exact .inr a
    · rw [phase] at p; cases p
  · intro bad
    have none_ : sample t d.response = none := by
      cases got : sample t d.response with
      | none => rfl
      | some v =>
        have := sample_ok got
        rw [← eq] at this
        exact (bad ⟨_,_,number,seq,this⟩).elim
    rw [own']
    unfold State.Refused
    cases watch : t.watch with
    | none =>
      refine .inr ?_
      simp only [ready,phase,watch,Id.run,pure,Option.isNone_none,↓reduceIte,State.owner,Option.map_none]
    | some x =>
      simp only [ready,phase,watch,none_,Id.run,pure,Option.isNone_some,Bool.false_eq_true,↓reduceIte]
      split
      · split
        · exact .inr rfl
        · exact .inl (by simp only [schedule,Bool.not_false,Bool.or_true,↓reduceIte])
      · exact .inl (by simp only [schedule,Bool.not_false,Bool.or_true,↓reduceIte])

/-- When the owner is confirmed after a refused read, nothing is shown, also no older value. Only news that came in
between leaves the older value, and then the settings are read again. -/
theorem Reach.refused {s : State lim} (h : Reach s) (refused : s.Refused) {d : Sequence.Delivery}
    (hit : s.matchesDelivery d = true) (plain : s.Direct) (fresh : s.Fresh) :
    (s.delivered d).serial = none ∧ (s.delivered d).preferences = {} := by
  have mask : ¬ s.maskSerial = some d.state.acknowledged := by
    intro m
    have p := h.inv.masks (by rw [m]; rfl)
    rw [refused] at p; cases p
  rw [delivered_answer hit mask plain]
  generalize eq : ({s with waiting := none,maskSerial := none,fence := false} : State lim) = t
  have phase : t.phase = .verify none := by rw [← eq]; exact refused
  have fr : t.dirty = false ∧ t.announced = false := by rw [← eq]; exact fresh
  obtain ⟨_,_,ser',pre',_⟩ := schedule_facts (ready t d.response)
  rw [ser',pre']
  simp only [ready,phase,fr.1,fr.2,Id.run,pure,Bool.or_self,Bool.false_eq_true,↓reduceIte]
  split
  · unfold lost; dsimp only; split <;> exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

/-! ### An accepted answer -/

/-- The last read gave this serial and these preferences. They are shown only when the owner is confirmed. -/
def State.Accepted (s : State lim) (serial : UInt32) (prefs : XSettings.Preferences) : Prop :=
  s.phase = .verify (some ⟨serial,prefs⟩)

/-- Asking for the owner again changes neither result of the read, nor what is shown. -/
theorem State.poll_keeps {s : State lim} {q : Sequence.State} {caps : Request.Caps} {w : Write lim}
    (ok : s.poll q caps = .ok (some w)) : (w.state.Refused ↔ s.Refused) ∧
      (∀ serial prefs, w.state.Accepted serial prefs ↔ s.Accepted serial prefs) ∧
      w.state.serial = s.serial ∧ w.state.preferences = s.preferences := by
  obtain ⟨_,_,phase,_,_,ser,pre,_⟩ := poll_facts ok
  unfold State.Refused State.Accepted
  rw [phase]
  exact ⟨.rfl,fun _ _ => .rfl,ser,pre⟩

/-- A readable property is kept for the confirmation. -/
theorem Reach.accepted {s : State lim} (h : Reach s) {n : Nat} (reading : s.Reading n) {d : Sequence.Delivery}
    (hit : s.matchesDelivery d = true) {id : UInt32} (own : s.owner = some id) {serial : UInt32}
    {prefs : XSettings.Preferences} (good : Answered s n d serial prefs) :
    (s.delivered d).Accepted serial prefs ∧ (s.delivered d).owner = some id := by
  obtain ⟨_,_,mask⟩ := Reading.matched h.inv reading hit
  obtain ⟨_,_,seq,bytes,snap,answer,size,read,rfl,ok⟩ := good
  rw [delivered_answer hit mask reading.2.2,answer]
  generalize eq : ({s with waiting := none,maskSerial := none,fence := false} : State lim) = t
  have phase : t.phase = .property := by rw [← eq]; exact reading.1
  have atom : t.propertyAtom = s.propertyAtom := by rw [← eq]
  have own' : t.owner = some id := by rw [← eq]; exact own
  have got : sample t (.reply ⟨seq,.property 8 s.propertyAtom 0 bytes⟩) = some ⟨snap.serial,prefs⟩ := by
    simp only [sample,atom,beq_self_eq_true,size,decide_true,Bool.and_self,guard,↓reduceIte,read,ok,Except.toOption,
      bind,Option.bind,pure]
  have some_ : t.watch.isNone = false := by
    unfold State.owner at own'
    cases x : t.watch <;> rw [x] at own' <;> first | rfl | cases own'
  simp only [ready,phase,got,some_,Id.run,pure,Bool.false_eq_true,↓reduceIte,schedule,Bool.not_false,
    Bool.or_true,State.Accepted]
  exact ⟨trivial,own'⟩

/-- When the server then names the same owner, and no news came in, exactly this value is shown. -/
theorem Reach.confirmed {s : State lim} (h : Reach s) {serial : UInt32} {prefs : XSettings.Preferences}
    (accepted : s.Accepted serial prefs) {d : Sequence.Delivery} (hit : s.matchesDelivery d = true)
    (plain : s.Direct) (fresh : s.Fresh) {id : UInt32} (own : s.owner = some id) {seq : UInt16}
    (answer : d.response = .reply ⟨seq,.selectionOwner id⟩) :
    (s.delivered d).serial = some serial ∧ (s.delivered d).preferences = prefs := by
  have mask : ¬ s.maskSerial = some d.state.acknowledged := by
    intro m
    have p := h.inv.masks (by rw [m]; rfl)
    rw [accepted] at p; cases p
  rw [delivered_answer hit mask plain,answer]
  generalize eq : ({s with waiting := none,maskSerial := none,fence := false} : State lim) = t
  have phase : t.phase = .verify (some ⟨serial,prefs⟩) := by rw [← eq]; exact accepted
  have fr : t.dirty = false ∧ t.announced = false := by rw [← eq]; exact fresh
  have own' : t.owner = some id := by rw [← eq]; exact own
  obtain ⟨_,_,ser',pre',_⟩ := schedule_facts (ready t (.reply ⟨seq,.selectionOwner id⟩))
  rw [ser',pre']
  simp only [ready,phase,fr.1,fr.2,own',ownerOf,Id.run,pure,bne_self_eq_false,Bool.or_self,Bool.false_eq_true,
    ↓reduceIte]
  exact ⟨trivial,trivial⟩

end LeanGtk.X11.SettingsWatch
