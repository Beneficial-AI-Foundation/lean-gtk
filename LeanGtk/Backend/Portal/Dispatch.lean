import LeanGtk.App.Windows
import LeanGtk.Backend.DBus.Pump
import LeanGtk.Backend.Portal.Commands

/-! # Window-owned desktop portal dispatch (Plan.md §4.9–11, C-1, C-3)

One operation per authenticated connection. Keep the next receipt with
its producer until canStart. Feed only Session events from the pump. An
owner reply or match acknowledgement never sends a desktop call. On
needsCheck, submit a fresh settled snapshot and runtime-relative clock.
Before starting the resulting write, including every retry at offset zero,
apply firstByte to the latest snapshot. On failure drop the connection,
never just the prefix of a D-Bus message. Bound stalls at the driver.

**File dialogs.** An `openDialog` is such an operation until the portal has returned the handle of its
request. Then it moves to `State.shown` and the operation is over: `canStart` holds again, so the
connection serves other commands, and no deadline runs while the user thinks. One dialog can be shown at
a time. A second request is `.failed` at once, as on Windows and macOS.

A dialog ends once, with a `Completion.dialog` that names its `DialogRequest`:

* by the `Response` on its own handle (`FileChooser.Pending.answer`), which may come before the reply;
* with `.failed` if there is no portal, no file chooser, a refused call, an expired activation, a folder
  that the portal cannot choose, or if the portal or the bus goes away;
* with `.cancelled` if its window has gone. Then `org.freedesktop.portal.Request.Close` takes it off the
  screen. No window is left to get that answer. `State.farewell` does the same when the program ends.

For a folder the version of the file chooser is asked first. That question shows nothing, so it needs no
check at its first byte; the call that shows the dialog does.
-/

namespace LeanGtk.Portal.Dispatch
open DBus
open WindowRoster (Owner)
open LeanGtk.Commands (Receipt)

variable {σ μ ε : Type} {lim : Limits}

private def desktop := "org.freedesktop.portal.Desktop"
private def track : UInt32 := 0x5052544c
/-- Nobody waits for the replies to requests with this tag. -/
private def chore : UInt32 := 0x43484f52
private def watch : Session.Rule :=
  ⟨Client.bus,Client.bus,"NameOwnerChanged",some "/org/freedesktop/DBus","sss"⟩
private def bad := Error.protocol "Desktop portal"
private def absent : Error := .notFound "desktop portal"
private def second : Error := .unsupported "a second file dialog"

/-- Immutable source of the outstanding request. The handle token must be
fresh and unpredictable for each OpenURI call and each file dialog. -/
structure Job (μ ε : Type) where
  owner : Owner
  receipt : Receipt μ ε
  peer : Commands.Peer

/-- The current originating lifetime. A same-key replacement, closing
window or stopping program cannot stand in for the original owner. -/
def live (windows : Windows.State σ μ lim) (owner : Owner) : Option (Windows.WindowState μ lim) := do
  guard (!windows.stopping && windows.roster.live owner)
  let w ← windows.windows[owner]?
  guard (!w.closing && !w.closed)
  return w

/-- Use the latest of the window, global and host clocks. -/
def ledger (windows : Windows.State σ μ lim) (now : Instant) (w : Windows.WindowState μ lim) :=
  w.host.route.activation.tick lim (max now windows.global.clock.now)

/-- The payload was prepared for this job at some moment at which its window was live and its
activation was accepted. -/
def Accepted (lim : Limits) (j : Job μ ε) (payload : Commands.Payload) : Prop :=
  ∃ (σ : Type) (windows : Windows.State σ μ lim) (now : Instant) (w : Windows.WindowState μ lim)
    (r : Commands.Prepared), live windows j.owner = some w ∧
    Commands.prepare lim (ledger windows now w) j.peer j.receipt = .ok r ∧ r.payload = payload

-- `written` says that the call has left this side. Only then can anything else happen to the state.
private inductive Phase (lim : Limits) (job : Option (Job μ ε)) where
  | watchAck | idle | resolving | asking | resolved
  | matching (rule : Session.Rule)
  | ready
  | calling (payload : Commands.Payload) (written : Bool)
      (origin : ∀ j, job = some j → Accepted lim j payload)
  | responding (pending : OpenUri.Pending)
  | removing (rule : Session.Rule)
  | drainResolve
  | drainMatch (rule : Session.Rule)

/-- A dialog that the portal has confirmed and the user has not answered. It can only be made from an
accepted job, the call prepared for it, and the reply that confirmed its handle. -/
structure Shown (μ ε : Type) (lim : Limits) where
  private mk ::
  job : Job μ ε
  request : FileChooser.Request
  pending : FileChooser.Pending
  origin : Accepted lim job (.dialog request)
  confirmed : ∃ serial reply, request.confirm serial reply = .ok pending

/-- A single outstanding control or call serial. The active match is set
only after the matching AddMatch reply. Keep at most one early signal. -/
structure State (μ ε : Type) (lim : Limits) where
  private mk ::
  private caller : String := ""
  job : Option (Job μ ε) := none
  private phase : Phase lim job := .watchAck
  active : Option Session.Rule := none
  private serial : UInt32 := 0
  private early : Option Session.Event := none
  /-- The dialog on the screen. Its match stays installed beside the one of the operation. -/
  shown : Option (Shown μ ε lim) := none
  /-- How many dialogs have failed. Those lost with the connection are not counted. -/
  refused : Nat := 0
  /-- Why the first of them did. -/
  refusal : Option Error := none

/-- The caller retains unconsumed records in original order. -/
def State.canStart (s : State μ ε lim) := s.phase matches .idle

/-- Supply a new snapshot to plan the match or authorize the final call. -/
def State.needsCheck (s : State μ ε lim) := s.phase matches .resolved | .ready

/-- Only the first byte of a privileged write requires a fresh gate. It
holds from the emission until the next event or snapshot, both of which
the pump delivers only after the whole write. -/
def State.callPending (s : State μ ε lim) := s.phase matches .calling _ false _

/-- Submissions consume a pair from Windows.Output.records. A check can
also revoke a lost owner while waiting for a response or control reply. -/
inductive Input (σ μ ε : Type) (lim : Limits) where
  | submit (windows : Windows.State σ μ lim) (now : Instant) (source : Owner × Receipt μ ε)
      (handleToken : String := "") (parent : String := "")
  | check (windows : Windows.State σ μ lim) (now : Instant)
  | abort

/-- Completion is addressed to the original lifetime, never a source of activation. -/
inductive Completion where
  | denied (owner : Owner)
  | notified (owner : Owner)
  | opened (owner : Owner) (outcome : OpenUri.Outcome)
  /-- A file dialog has ended. `outcome.dialog` is the request of the program. A dialog never ends with
  `denied`: whatever stands in its way is `.failed` with the reason. -/
  | dialog (owner : Owner) (outcome : FileChooser.Completion)

/-- The window that gets the message. -/
def Completion.owner : Completion → Owner
  | .denied o | .notified o | .opened o _ | .dialog o _ => o

/-- The dialog that a command asks for, with its window. -/
def asked (owner : Owner) (r : Receipt μ ε) : List (Owner × DialogRequest) :=
  match r.request with
  | .privileged _ (.openDialog d) => [(owner,d)]
  | _ => []

/-- The dialog that a completion ends, with its window. -/
def Completion.ends : Completion → List (Owner × DialogRequest)
  | .dialog o c => [(o,c.dialog)]
  | _ => []

/-- The dialogs that still need an answer: the one in preparation and the one on the screen. -/
def State.waiting (s : State μ ε lim) : List (Owner × DialogRequest) :=
  (match s.job with | some j => asked j.owner j.receipt | none => []) ++
    match s.shown with | some w => [(w.job.owner,w.pending.dialog)] | none => []

/-- What to tell the window when its command ends without the portal's answer. For a dialog no reason
means that its window has gone. -/
def ended (owner : Owner) (r : Receipt μ ε) (reason : Option Error) : Completion :=
  match r.request with
  | .privileged _ (.openDialog d) => .dialog owner (match reason with
    | some e => .failed d e
    | none => .cancelled d)
  | _ => .denied owner

/-- A pump transaction for the single pending operation. -/
abbrev Decision (μ ε : Type) (lim : Limits) := Pump.Decision (State μ ε lim) Completion

private def State.control (s : State μ ε lim) (phase : Phase lim s.job) (request : Pump.Request) :
    Decision μ ε lim :=
  {model := {s with phase,serial := 0},commands := #[.send track request]}

/-- Record the actual pump-assigned serial for the current operation. -/
def State.issued (s : State μ ε lim) (tag serial : UInt32) : State μ ε lim :=
  if tag == track && s.serial == 0 then {s with serial} else s

private def State.note (s : State μ ε lim) (result : Completion) : State μ ε lim :=
  match result with
  | .dialog _ (.failed _ e) => {s with refused := s.refused + 1,refusal := s.refusal <|> some e}
  | _ => s

private def State.written (s : State μ ε lim) : State μ ε lim :=
  match s.phase with
  | .calling payload _ origin => {s with phase := .calling payload true origin}
  | _ => s

private def State.stopping (s : State μ ε lim) (cancel : Bool) : Array Pump.Command :=
  if cancel && s.serial != 0 then #[.cancel s.serial] else #[]

private def State.retire (s : State μ ε lim) (result : Completion)
    (cancel := false) : Decision μ ε lim :=
  let cleared : State μ ε lim :=
    {s with phase := .idle,job := none,active := none,serial := 0,early := none}.note result
  match s.active with
  | some rule => {
      model := {cleared with phase := .removing rule}
      commands := s.stopping cancel ++ #[.send track (.unsubscribe rule)],messages := #[result]}
  | none => {model := cleared,commands := s.stopping cancel,messages := #[result]}

/-- Take a dialog off the screen. No reply is wanted, and no `Response` follows. -/
def dismiss (rule : Session.Rule) : Client.Call :=
  {destination := rule.sender,path := rule.path.getD "/",interface := some "org.freedesktop.portal.Request"
   member := "Close",noReply := true}

private def dismissal : Commands.Payload → Array Pump.Command
  | .dialog request => #[.send chore (.call (dismiss request.rule))]
  | _ => #[]

-- Control calls must drain. Forget the receipt immediately, and undo
-- any subsequently acknowledged subscription before admitting a new job.
private def State.abort (s : State μ ε lim) (reason : Option Error := none) : Decision μ ε lim :=
  match s.job with
  | none => {model := s}
  | some j =>
    let result := ended j.owner j.receipt reason
    match s.phase with
    | .resolving => {model := {s with phase := .drainResolve,job := none}.note result,messages := #[result]}
    | .matching rule =>
      {model := {s with phase := .drainMatch rule,job := none}.note result,messages := #[result]}
    | .asking => s.retire result true
    | .calling payload _ _ =>
      let d := s.retire result true
      {d with commands := dismissal payload ++ d.commands}
    | _ => s.retire result

private def authorizedReceipt (lim : Limits) (a : Activation.State) (r : Receipt μ ε)
    (token parent : String) : Bool := Id.run do
  let .privileged t op := r.request | return false
  let .ok (.privileged actual payload) := r.command.execute lim a | return false
  if t != actual || op != payload then return false
  let bytes ← match op with
    | .openURI uri => pure uri.utf8ByteSize
    | .notify n => pure (n.id.utf8ByteSize + n.title.utf8ByteSize + n.body.utf8ByteSize)
    | .removeNotification id => pure id.utf8ByteSize
    | .openDialog d => pure d.title.utf8ByteSize
    | _ => return false
  return bytes + token.utf8ByteSize + parent.utf8ByteSize ≤ lim.displayReply

private def State.refuse (s : State μ ε lim) (source : Owner × Receipt μ ε) (reason : Option Error) :
    Decision μ ε lim :=
  let result := ended source.1 source.2 reason
  {model := s.note result,messages := #[result]}

private def State.submit (s : State μ ε lim) (windows : Windows.State σ μ lim)
    (now : Instant) (source : Owner × Receipt μ ε) (token parent : String) :
    Result (Decision μ ε lim) :=
  if !s.canStart || s.job.isSome then .error (bad "portal busy")
  else match live windows source.1 with
  | none => .ok (s.refuse source none)
  | some w =>
    if s.shown.isSome && !(asked source.1 source.2).isEmpty then .ok (s.refuse source (some second))
    else if !authorizedReceipt lim (ledger windows now w) source.2 token parent then
      .ok (s.refuse source (some Cmd.denied))
    else .ok {
      model := {s with job := some ⟨source.1,source.2,⟨"",s.caller,token,parent,0⟩⟩,phase := .resolving,serial := 0}
      commands := #[.send track (.resolve desktop)]}

/-- The payload's exact method call. -/
def method : Commands.Payload → Client.Call
  | .uri request => request.call
  | .notification call => call
  | .dialog request => request.call

/-- URI requests and dialogs require their exact acknowledged match. -/
def ruleFor : Commands.Payload → Option Session.Rule
  | .uri request => some request.rule
  | .notification _ => none
  | .dialog request => some request.rule

/-- Rebuild the actual payload from the current ledger and original
receipt. Only a matched URI, a matched dialog or a resolved notification can reach this point. -/
def State.authorize (s : State μ ε lim) (windows : Windows.State σ μ lim)
    (now : Instant) : Option Commands.Prepared := do
  let j ← s.job
  let w ← live windows j.owner
  let r ← (Commands.prepare lim (ledger windows now w) j.peer j.receipt).toOption
  guard (s.active == ruleFor r.payload)
  return r

private theorem State.authorize_ok {s : State μ ε lim} {windows : Windows.State σ μ lim}
    {now : Instant} {r : Commands.Prepared} (ok : s.authorize windows now = some r) :
    ∃ j w, s.job = some j ∧ live windows j.owner = some w ∧
      Commands.prepare lim (ledger windows now w) j.peer j.receipt = .ok r ∧
      s.active = ruleFor r.payload := by
  cases hj : s.job with
  | none => simp [authorize,hj] at ok
  | some j =>
    cases hw : live windows j.owner with
    | none => simp [authorize,hj,hw] at ok
    | some w =>
      cases hr : Commands.prepare lim (ledger windows now w) j.peer j.receipt with
      | error err => simp [authorize,hj,hw,hr,Except.toOption] at ok
      | ok q =>
        by_cases ha : s.active = ruleFor q.payload
        · simp [authorize,hj,hw,hr,Except.toOption,ha,guard] at ok
          subst ok
          exact ⟨j,w,rfl,hw,hr,ha⟩
        · simp [authorize,hj,hw,hr,Except.toOption,ha,guard,failure] at ok

private theorem State.authorize_origin {s : State μ ε lim} {windows : Windows.State σ μ lim}
    {now : Instant} {r : Commands.Prepared} (ok : s.authorize windows now = some r) :
    ∀ j, s.job = some j → Accepted lim j r.payload := by
  intro j hj
  obtain ⟨k,w,hk,hw,hr,_⟩ := authorize_ok ok
  cases hj.symm.trans hk
  exact ⟨σ,windows,now,w,r,hw,hr,rfl⟩

/-- Recheck the pending write at offset zero. A stale immutable pump batch
must be abandoned by closing its connection before sending any byte. -/
def State.firstByte (s : State μ ε lim) (windows : Windows.State σ μ lim) (now : Instant) : Bool :=
  s.callPending && (s.authorize windows now).isSome

/-- The only transition that emits a portal method. The caller retires
the operation when authorization fails in the ready phase. -/
def State.emit (s : State μ ε lim) (windows : Windows.State σ μ lim) (now : Instant) :
    Option (Decision μ ε lim) :=
  match s.phase with
  | .ready => match h : s.authorize windows now with
    | some r => some (s.control (.calling r.payload false (authorize_origin h)) (.call (method r.payload)))
    | none => none
  | _ => none

private def State.begin (s : State μ ε lim) (a : Activation.State) (j : Job μ ε) : Decision μ ε lim :=
  match Commands.prepare lim a j.peer j.receipt with
  | .error e => s.abort (some e)
  | .ok prepared => match ruleFor prepared.payload with
    | none => s.abort (some Cmd.denied)
    | some rule => s.control (.matching rule) (.subscribe rule)

private def State.advance (s : State μ ε lim) (windows : Windows.State σ μ lim) (now : Instant) :
    Decision μ ε lim :=
  match s.job with
  | none => {model := s}
  | some j => match live windows j.owner with
    | none => s.abort
    | some w =>
      let a := ledger windows now w
      let expired := !authorizedReceipt lim a j.receipt j.peer.handleToken j.peer.parent
      match s.phase with
      | .ready => match s.emit windows now with
        | some d => d
        | none => s.abort (some Cmd.denied)
      | .calling .. | .responding _ => {model := s}
      | .resolved => if expired then s.abort (some Cmd.denied) else s.begin a j
      | _ => if expired then s.abort (some Cmd.denied) else {model := s}

-- The dialog on the screen is over. Its operation is over already, so nothing waits for these replies.
private def State.finish (s : State μ ε lim) (w : Shown μ ε lim) (outcome : FileChooser.Completion)
    (before : Array Pump.Command := #[]) : Decision μ ε lim :=
  let result := Completion.dialog w.job.owner outcome
  {model := {s with shown := none}.note result
   commands := before ++ #[.send chore (.unsubscribe w.pending.rule)],messages := #[result]}

private def append (first next : Decision μ ε lim) : Decision μ ε lim :=
  {next with commands := first.commands ++ next.commands,messages := first.messages ++ next.messages}

private def State.gone (s : State μ ε lim) (windows : Windows.State σ μ lim) : Option (Shown μ ε lim) :=
  s.shown.filter fun w => (live windows w.job.owner).isNone

/- A dialog whose window has gone is closed. If the operation is due for its own check, that is left to
the next turn, so a batch with a protected call has nothing else in it. -/
private def State.check (s : State μ ε lim) (windows : Windows.State σ μ lim) (now : Instant) :
    Decision μ ε lim :=
  let s := s.written
  match s.gone windows with
  | none => s.advance windows now
  | some w =>
    let d := s.finish w (.cancelled w.pending.dialog)
      #[.send chore (.call (dismiss w.pending.rule))]
    if s.needsCheck then d else append d (d.model.advance windows now)

/-- Control and desktop requests are separate turns. The pump must have
drained its previous batch before accepting one of these updates. -/
def State.application (s : State μ ε lim) : Input σ μ ε lim → Result (Decision μ ε lim)
  | .submit windows now source token parent => s.submit windows now source token parent
  | .check windows now => .ok (s.check windows now)
  | .abort => .ok s.written.abort

private def State.response (s : State μ ε lim) (j : Job μ ε) (p : OpenUri.Pending)
    (event : Session.Event) : Decision μ ε lim :=
  match p.response event with
  | .ok outcome => s.retire (.opened j.owner outcome)
  | .error _ => s.retire (.denied j.owner)

-- A signal for the operation in progress.
private def State.hear (s : State μ ε lim) (sender : String) (m : Wire.Message) : Decision μ ε lim :=
  match s.job,s.active with
  | some j,some rule =>
    if !rule.accepts sender m then {model := s} else
    match s.phase with
    | .calling (.uri _) _ _ | .calling (.dialog _) _ _ =>
      if s.early.isSome then s.abort (some (bad "two answers"))
      else {model := {s with early := some (.signal sender m)}}
    | .responding p =>
      if (asked j.owner j.receipt).isEmpty then s.response j p (.signal sender m)
      else s.abort (some (bad "wrong answer"))
    | _ => {model := s}
  | _,_ => {model := s}

/- The bus says that this unique name no longer has the portal. A portal that has gone cannot answer. -/
private def State.lost (s : State μ ε lim) (old : String) : Decision μ ε lim :=
  let d : Decision μ ε lim := match s.shown with
    | some w => if w.pending.rule.sender == old then s.finish w (.failed w.pending.dialog absent)
      else {model := s}
    | none => {model := s}
  match s.job with
  | some j => if j.peer.owner == old then append d (d.model.abort (some absent)) else d
  | none => d

private def State.signal (s : State μ ε lim) (sender : String) (m : Wire.Message) :
    Decision μ ε lim :=
  if watch.accepts sender m then
    match m.body with
    | [.atom (.string name),.atom (.string old),.atom (.string fresh)] =>
      if name == desktop && old != fresh then s.lost old else {model := s}
    | _ => {model := s}
  else match s.shown with
    | none => s.hear sender m
    | some w => match w.pending.answer lim (.signal sender m) with
      | some outcome => s.finish w outcome
      | none => s.hear sender m

-- The dialog leaves the operation, unless its answer is already here.
private def State.confirmed (s : State μ ε lim) (j : Job μ ε) (hj : s.job = some j)
    (req : FileChooser.Request) (origin : ∀ j, s.job = some j → Accepted lim j (.dialog req))
    (event : Session.Event) : Decision μ ε lim :=
  match h : req.confirm s.serial event with
  | .error e => s.retire (ended j.owner j.receipt (some e))
  | .ok p =>
    if s.shown.isSome then s.retire (ended j.owner j.receipt (some second))
    else match s.early with
      | some signal => s.retire (.dialog j.owner ((p.answer lim signal).getD
          (.failed p.dialog (bad "wrong answer"))))
      | none => {model := {s with
          phase := .idle,job := none,active := none,serial := 0
          shown := some ⟨j,req,p,origin j hj,⟨_,_,h⟩⟩}}

private def State.returned (s : State μ ε lim) (payload : Commands.Payload)
    (origin : ∀ j, s.job = some j → Accepted lim j payload)
    (event : Session.Event) : Result (Decision μ ε lim) :=
  match hj : s.job,payload with
  | none,_ => .error (bad "missing operation")
  | some j,.notification _ =>
    if (Notify.acknowledge j.peer.owner s.serial event).isOk &&
        (asked j.owner j.receipt).isEmpty then .ok (s.retire (.notified j.owner))
    else .ok (s.retire (ended j.owner j.receipt (some (bad "wrong reply"))))
  | some j,.uri req =>
    match req.confirm s.serial event,s.early with
    | .error e,_ => .ok (s.retire (ended j.owner j.receipt (some e)))
    | .ok p,some signal =>
      if (asked j.owner j.receipt).isEmpty then .ok (s.response j p signal)
      else .ok (s.retire (ended j.owner j.receipt (some (bad "wrong reply"))))
    | .ok p,none => .ok {model := {s with phase := .responding p,serial := 0}}
  | some j,.dialog req => .ok (s.confirmed j hj req origin event)

private def State.failed (s : State μ ε lim) : Result (Decision μ ε lim) :=
  match s.phase,s.job with
  | .watchAck,_ | .removing _,_ => .error (bad "cannot maintain portal match")
  | .drainResolve,_ | .drainMatch _,_ => .ok {model := {s with phase := .idle,serial := 0}}
  | _,none => .error (bad "unexpected failure")
  | .resolving,some j => .ok (s.retire (ended j.owner j.receipt (some absent)))
  | _,some j => .ok (s.retire (ended j.owner j.receipt (some (bad "the call was refused"))))

-- The unique name of the portal is known. Only a folder needs one more question.
private def State.resolved (s : State μ ε lim) (peer : String) : Result (Decision μ ε lim) :=
  match s.job with
  | none => .error (bad "missing resolution")
  | some j =>
    if !Wire.validUniqueName peer then .ok (s.retire (ended j.owner j.receipt (some absent)))
    else
      let next := {j with peer := {j.peer with owner := peer}}
      match j.receipt.request with
      | .privileged _ (.openDialog d) =>
        if d.mode = .directory then match FileChooser.askVersion peer with
          | .ok call => .ok (State.control {s with phase := .idle,job := some next} .asking (.call call))
          | .error e => .ok (s.retire (ended j.owner j.receipt (some e)))
        else .ok {model := {s with phase := .resolved,job := some next,serial := 0}}
      | .privileged _ (.openURI _) => .ok {model := {s with phase := .resolved,job := some next,serial := 0}}
      | _ => .ok {model := {s with phase := .ready,job := some next,serial := 0}}

private def State.versioned (s : State μ ε lim) (event : Session.Event) : Result (Decision μ ε lim) :=
  match s.job with
  | none => .error (bad "missing operation")
  | some j => match FileChooser.readVersion j.peer.owner s.serial event with
    | .error e => .ok (s.retire (ended j.owner j.receipt (some e)))
    | .ok version => .ok {model := {s with
        phase := .resolved,serial := 0,job := some {j with peer := {j.peer with version}}}}

private def State.replied (s : State μ ε lim) (event : Session.Event) : Result (Decision μ ε lim) :=
  let idle : Decision μ ε lim := {model := s}
  let next := {s with serial := 0}
  match event,s.phase with
  | .failed i _,_ => if i == s.serial then s.failed else .ok idle
  | .changed i rule true,.watchAck =>
    if i != s.serial || rule != watch then .ok idle
    else .ok {model := {next with phase := .idle}}
  | .owner i name peer,.resolving =>
    if i != s.serial || name != desktop then .ok idle else s.resolved peer
  | .owner i name _,.drainResolve =>
    if i != s.serial || name != desktop then .ok idle
    else .ok {model := {next with phase := .idle}}
  | .changed i actual true,.matching rule =>
    if i != s.serial || actual != rule then .ok idle
    else .ok {model := {next with phase := .ready,active := some rule}}
  | .changed i actual true,.drainMatch rule =>
    if i != s.serial || actual != rule then .ok idle
    else .ok (next.control (.removing rule) (.unsubscribe rule))
  | .changed i actual false,.removing rule =>
    if i != s.serial || actual != rule then .ok idle
    else .ok {model := {next with phase := .idle}}
  | .returned i _,.asking => if i != s.serial then .ok idle else s.versioned event
  | .returned i _,.calling payload _ origin =>
    if i != s.serial then .ok idle else s.returned payload origin event
  | _,_ => .ok idle

/-- Only pass authenticated session events. Correlate every control serial
and exact rule. Never follow a replaced service owner for a pending job. -/
def State.receive (s : State μ ε lim) (event : Session.Event) : Result (Decision μ ε lim) :=
  match event with
  | .signal sender m => .ok (s.written.signal sender m)
  | event => if s.serial == 0 then .ok {model := s.written} else s.written.replied event

/-- The transport discards the connection model on disconnect. -/
def State.disconnected (s : State μ ε lim) : Array Completion :=
  let reason := Error.protocol "D-Bus" "the connection to the portal was lost"
  (match s.job with | some j => #[ended j.owner j.receipt (some reason)] | none => #[]) ++
    match s.shown with
    | some w => #[.dialog w.job.owner (.failed w.pending.dialog reason)]
    | none => #[]

/-- What to send when the program ends: take the dialog off the screen, also one whose call has not been
answered yet. -/
def State.farewell (s : State μ ε lim) : Array Pump.Command :=
  (match s.phase with | .calling payload _ _ => dismissal payload | _ => #[]) ++
    match s.shown with
    | some w => #[.send chore (.call (dismiss w.pending.rule))]
    | none => #[]

/-- Dedicated portal service. There are rule slots for the portal's owner, the operation and the shown
dialog. The largest batch closes a dialog, cancels a call and removes two matches. -/
def config (σ μ ε : Type) (lim : Limits) (address : Address) :
    Pump.Config (State μ ε lim) (Input σ μ ε lim) Completion where
  address
  initial := {}
  startup s caller := do
    lim.check .eventQueue 5
    return State.control {s with caller} .watchAck (.subscribe watch)
  issued := State.issued
  receive := State.receive
  application := State.application
  disconnected := State.disconnected
  farewell := State.farewell

/-- The pump's final method command is tied to the exact original receipt,
the live origin ledger and, for OpenURI, the acknowledged match. -/
theorem State.emitted (s : State μ ε lim) (windows : Windows.State σ μ lim)
    (now : Instant) (d : Decision μ ε lim) (ok : s.emit windows now = some d) :
    ∃ j w r tag, s.job = some j ∧ live windows j.owner = some w ∧
      Commands.prepare lim (ledger windows now w) j.peer j.receipt = .ok r ∧
      s.active = ruleFor r.payload ∧ d.commands = #[.send tag (.call (method r.payload))] ∧
      d.model.job = some j ∧ d.model.firstByte windows now = true := by
  unfold emit at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i r h
  obtain ⟨j,w,hj,hw,hr,ha⟩ := authorize_ok h
  cases ok
  refine ⟨j,w,r,track,hj,hw,hr,ha,rfl,hj,?_⟩
  have same : ∀ phase serial, authorize {s with phase,serial} windows now = s.authorize windows now :=
    fun _ _ => rfl
  simp [firstByte,callPending,control,same,h]

/-- The first-byte test inspects the retained source again at this
particular snapshot and time, including after any delay in the driver. -/
theorem State.rechecked (s : State μ ε lim) (windows : Windows.State σ μ lim)
    (now : Instant) (ok : s.firstByte windows now = true) :
    ∃ j w r, s.job = some j ∧ live windows j.owner = some w ∧
      Commands.prepare lim (ledger windows now w) j.peer j.receipt = .ok r ∧
      s.active = ruleFor r.payload := by
  obtain ⟨r,h⟩ := Option.isSome_iff_exists.mp ((Bool.and_eq_true _ _).mp ok).2
  obtain ⟨j,w,hj,hw,hr,ha⟩ := authorize_ok h
  exact ⟨j,w,r,hj,hw,hr,ha⟩

/-! ### File dialogs: one answer each, and where a grant comes from

Every function above that makes a decision keeps `Fair`. The theorems for
`Spec/Security/PortalDialogLoop.lean` stand at the end, because these functions are private. -/

/-- A call of the file chooser itself. The question for its version and `Request.Close` are none. -/
def Chooses (c : Client.Call) : Prop := c.interface = some "org.freedesktop.portal.FileChooser"

/-- Where a grant came from. It belongs to an accepted job of this window, the call prepared for it and
the reply that confirmed its handle, and `event` is the answer or, if that came first, the reply. -/
def Granted (μ ε : Type) (lim : Limits) (event : Session.Event) (owner : Owner) (g : Grant) : Prop :=
  ∃ (j : Job μ ε) (req : FileChooser.Request) (serial : UInt32) (reply response : Session.Event)
    (p : FileChooser.Pending), j.owner = owner ∧ Accepted lim j (.dialog req) ∧
    req.confirm serial reply = .ok p ∧ p.answer lim response = some (.selected g) ∧
    (response = event ∨ reply = event)

private def front : Option (Job μ ε) → List (Owner × DialogRequest)
  | some j => asked j.owner j.receipt
  | none => []

private def back : Option (Shown μ ε lim) → List (Owner × DialogRequest)
  | some w => [(w.job.owner,w.pending.dialog)]
  | none => []

private theorem State.waiting_eq (s : State μ ε lim) : s.waiting = front s.job ++ back s.shown := rfl

private structure Fair (before : List (Owner × DialogRequest)) (calls : Client.Call → Prop)
    (grants : Owner → Grant → Prop) (d : Decision μ ε lim) : Prop where
  once : (d.messages.toList.flatMap Completion.ends ++ d.model.waiting).Perm before
  quiet : ∀ tag c, Pump.Command.send tag (.call c) ∈ d.commands → Chooses c → calls c
  source : ∀ o g, Completion.dialog o (.selected g) ∈ d.messages → grants o g

private abbrev never : Client.Call → Prop := fun _ => False

private theorem dismiss_quiet (rule : Session.Rule) : ¬ Chooses (dismiss rule) := by
  simp [Chooses,dismiss]

private theorem ends_ended (o : Owner) (r : Receipt μ ε) (reason : Option Error) :
    (ended o r reason).ends = asked o r := by
  unfold ended asked
  split
  · cases reason <;> rfl
  · rfl

private theorem ended_source (o : Owner) (r : Receipt μ ε) (reason : Option Error) (p : Owner) (g : Grant) :
    Completion.dialog p (.selected g) ≠ ended o r reason := by
  unfold ended
  split
  · cases reason <;> simp
  · simp

private theorem State.note_job (s : State μ ε lim) (c : Completion) : (s.note c).job = s.job := by
  unfold note; split <;> rfl

private theorem State.note_shown (s : State μ ε lim) (c : Completion) : (s.note c).shown = s.shown := by
  unfold note; split <;> rfl

private theorem State.written_waiting (s : State μ ε lim) : s.written.waiting = s.waiting := by
  unfold written; split <;> rfl

private theorem Fair.same {s : State μ ε lim} {before calls grants} (h : s.waiting = before) :
    Fair before calls grants ({model := s} : Decision μ ε lim) :=
  ⟨by simp [h],nofun,nofun⟩

private theorem Fair.weaken {before} {calls calls' : Client.Call → Prop} {grants grants' : Owner → Grant → Prop}
    {d : Decision μ ε lim} (h : Fair before calls grants d) (hc : ∀ c, calls c → calls' c)
    (hg : ∀ o g, grants o g → grants' o g) : Fair before calls' grants' d :=
  ⟨h.once,fun t c m f => hc c (h.quiet t c m f),fun o g m => hg o g (h.source o g m)⟩

private theorem State.retire_fair (s : State μ ε lim) (result : Completion) (cancel : Bool) {calls grants}
    (ends : result.ends = front s.job) (source : ∀ o g, Completion.dialog o (.selected g) = result → grants o g) :
    Fair s.waiting calls grants (s.retire result cancel) := by
  have none_waiting : ∀ t : State μ ε lim, t.job = none → t.shown = s.shown →
      (List.flatMap Completion.ends [result] ++ t.waiting).Perm s.waiting := by
    intro t ht hs
    simp [waiting_eq,ht,hs,ends,front]
  have silent : ∀ t c, Pump.Command.send t (.call c) ∉ s.stopping cancel := by
    intro t c m
    unfold stopping at m
    split at m <;> simp at m
  unfold retire
  dsimp only
  split
  · refine ⟨none_waiting _ (by simp [note_job]) (by simp [note_shown]),?_,?_⟩
    · intro t c m
      rcases Array.mem_append.mp m with m | m
      · exact absurd m (silent t c)
      · simp at m
    · intro o g m
      exact source o g (by simpa using m)
  · refine ⟨none_waiting _ (by simp [note_job]) (by simp [note_shown]),?_,?_⟩
    · exact fun t c m => absurd m (silent t c)
    · intro o g m
      exact source o g (by simpa using m)

private theorem State.retire_ended (s : State μ ε lim) (j : Job μ ε) (hj : s.job = some j)
    (reason : Option Error) (cancel : Bool) {calls grants} :
    Fair s.waiting calls grants (s.retire (ended j.owner j.receipt reason) cancel) :=
  s.retire_fair _ _ (by rw [ends_ended,hj]; rfl) fun o g h => absurd h (ended_source _ _ _ o g)

private theorem State.abort_fair (s : State μ ε lim) (reason : Option Error) {calls grants} :
    Fair s.waiting calls grants (s.abort reason) := by
  have drained : ∀ (t : State μ ε lim) (j : Job μ ε), s.job = some j → t.job = none → t.shown = s.shown →
      Fair s.waiting calls grants
        ({model := t.note (ended j.owner j.receipt reason),
          messages := #[ended j.owner j.receipt reason]} : Decision μ ε lim) := by
    intro t j hj ht hs
    refine ⟨?_,nofun,fun o g m => absurd (by simpa using m) (ended_source _ _ _ o g)⟩
    simp [waiting_eq,note_job,note_shown,ht,hs,hj,ends_ended,front]
  unfold abort
  split
  · exact .same rfl
  · rename_i j hj
    dsimp only
    split
    · exact drained _ j hj rfl rfl
    · exact drained _ j hj rfl rfl
    · exact s.retire_ended j hj _ _
    · rename_i payload _ _ _
      have h : Fair s.waiting calls grants _ := s.retire_ended j hj reason true
      refine ⟨h.once,?_,h.source⟩
      intro t c m f
      rcases Array.mem_append.mp m with m | m
      · unfold dismissal at m
        split at m
        · simp only [Array.mem_singleton,Pump.Command.send.injEq,Pump.Request.call.injEq] at m
          exact absurd (m.2 ▸ f) (dismiss_quiet _)
        · simp at m
      · exact h.quiet t c m f
    · exact s.retire_ended j hj _ _

private theorem State.control_fair (s : State μ ε lim) (phase : Phase lim s.job) (r : Pump.Request)
    {calls : Client.Call → Prop} {grants} (h : ∀ c, r = .call c → Chooses c → calls c) :
    Fair s.waiting calls grants (s.control phase r) := by
  refine ⟨?_,?_,nofun⟩
  · simp [control,waiting_eq]
  · intro t c m
    simp only [control,Array.mem_singleton,Pump.Command.send.injEq] at m
    exact h c m.2.symm

private theorem State.finish_fair (s : State μ ε lim) (w : Shown μ ε lim) (hw : s.shown = some w)
    (outcome : FileChooser.Completion) (before : Array Pump.Command) {calls grants}
    (same : outcome.dialog = w.pending.dialog)
    (quiet : ∀ tag c, Pump.Command.send tag (.call c) ∈ before → ¬ Chooses c)
    (source : ∀ g, outcome = .selected g → grants w.job.owner g) :
    Fair s.waiting calls grants (s.finish w outcome before) := by
  refine ⟨?_,?_,?_⟩
  · simp only [finish,List.flatMap_cons,List.flatMap_nil,List.append_nil,waiting_eq,note_job,note_shown,
      hw,back,Completion.ends,same]
    exact List.perm_append_comm
  · intro t c m f
    simp only [finish] at m
    rcases Array.mem_append.mp m with m | m
    · exact absurd f (quiet t c m)
    · simp at m
  · intro o g m
    simp only [finish,Array.mem_singleton,Completion.dialog.injEq] at m
    exact m.1 ▸ source g m.2.symm

private theorem append_fair {before middle} {a b : Decision μ ε lim} {calls grants}
    (ha : Fair before calls grants a) (hm : a.model.waiting = middle) (hb : Fair middle calls grants b) :
    Fair before calls grants (append a b) := by
  subst hm
  refine ⟨?_,?_,?_⟩
  · simp only [append,Array.toList_append,List.flatMap_append,List.append_assoc]
    exact (List.Perm.append_left _ hb.once).trans ha.once
  · intro t c m
    rcases Array.mem_append.mp m with m | m
    · exact ha.quiet t c m
    · exact hb.quiet t c m
  · intro o g m
    rcases Array.mem_append.mp m with m | m
    · exact ha.source o g m
    · exact hb.source o g m

/-- What the call of a dialog needs: it is the payload of the operation in progress, accepted at this
moment, and it still has to pass `firstByte`. -/
def Sends (windows : Windows.State σ μ lim) (now : Instant) (d : Decision μ ε lim) (c : Client.Call) : Prop :=
  ∃ j w r req tag, live windows j.owner = some w ∧
    Commands.prepare lim (ledger windows now w) j.peer j.receipt = .ok r ∧ r.payload = .dialog req ∧
    c = req.call ∧ d.commands = #[.send tag (.call c)] ∧ d.model.job = some j ∧
    d.model.callPending = true ∧ d.model.firstByte windows now = true

private theorem State.emit_fair (s : State μ ε lim) (windows : Windows.State σ μ lim) (now : Instant)
    (d : Decision μ ε lim) (ok : s.emit windows now = some d) {grants} :
    Fair s.waiting (Sends windows now d) grants d := by
  obtain ⟨j,w,r,tag,hj,hw,hr,_,cmd,job,first⟩ := s.emitted windows now d ok
  have kept : Fair s.waiting (fun _ => True) grants d := by
    unfold emit at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact s.control_fair _ _ fun _ _ _ => trivial
  refine ⟨kept.once,?_,kept.source⟩
  intro t c m f
  rw [cmd] at m
  simp only [Array.mem_singleton,Pump.Command.send.injEq,Pump.Request.call.injEq] at m
  have hc := m.2
  have pending := ((Bool.and_eq_true _ _).mp first).1
  have matched := (Commands.prepare_ok _ _ _ _ _ hr).2.2
  unfold Commands.Prepared.Matches at matched
  split at matched
  · rename_i _ _ _ _ payload
    rw [hc,payload] at f
    simp [Chooses,method,OpenUri.prepare_interface matched] at f
  · rename_i _ _ _ _ payload
    rw [hc,payload] at f
    simp [Chooses,method,Notify.add_interface matched] at f
  · rename_i _ _ _ _ payload
    rw [hc,payload] at f
    simp [Chooses,method,Notify.remove_interface matched] at f
  · rename_i _ _ req _ payload
    exact ⟨j,w,r,req,tag,hw,hr,payload,by rw [hc,payload]; rfl,by rw [cmd,hc],job,pending,first⟩
  · contradiction

private theorem State.begin_fair (s : State μ ε lim) (a : Activation.State) (j : Job μ ε) {calls grants} :
    Fair s.waiting calls grants (s.begin a j) := by
  unfold begin
  split
  · exact s.abort_fair _
  · split
    · exact s.abort_fair _
    · exact s.control_fair _ _ nofun

private theorem State.advance_fair (s : State μ ε lim) (windows : Windows.State σ μ lim) (now : Instant)
    {grants} : Fair s.waiting (Sends windows now (s.advance windows now)) grants (s.advance windows now) := by
  unfold advance
  split
  · exact .same rfl
  split
  · exact s.abort_fair _
  dsimp only
  split
  · split
    · exact s.emit_fair windows now _ (by assumption)
    · exact s.abort_fair _
  · exact .same rfl
  · exact .same rfl
  · split
    · exact s.abort_fair _
    · exact s.begin_fair _ _
  · split
    · exact s.abort_fair _
    · exact .same rfl

-- Without a check that is due nothing is called.
private theorem State.advance_quiet (s : State μ ε lim) (windows : Windows.State σ μ lim) (now : Instant)
    (rest : s.needsCheck = false) {calls grants} : Fair s.waiting calls grants (s.advance windows now) := by
  unfold advance
  split
  · exact .same rfl
  split
  · exact s.abort_fair _
  dsimp only
  split
  · rename_i ready
    simp [needsCheck,ready] at rest
  · exact .same rfl
  · exact .same rfl
  · split
    · exact s.abort_fair _
    · exact s.begin_fair _ _
  · split
    · exact s.abort_fair _
    · exact .same rfl

private theorem State.finish_checks (s : State μ ε lim) (w : Shown μ ε lim) (o before) :
    (s.finish w o before).model.needsCheck = s.needsCheck := by
  obtain ⟨_,_,phase,_⟩ := s
  unfold finish note
  dsimp only
  split <;> (cases phase <;> rfl)

private theorem State.check_fair (s : State μ ε lim) (windows : Windows.State σ μ lim) (now : Instant)
    {grants} : Fair s.waiting (Sends windows now (s.check windows now)) grants (s.check windows now) := by
  rw [← s.written_waiting]
  unfold check
  dsimp only
  split
  · exact s.written.advance_fair windows now
  · rename_i w gone
    have hw : s.written.shown = some w := (Option.filter_eq_some_iff.mp gone).1
    have done : ∀ {calls grants}, Fair s.written.waiting calls grants
        (s.written.finish w (.cancelled w.pending.dialog) #[.send chore (.call (dismiss w.pending.rule))]) := by
      intro calls grants
      refine s.written.finish_fair w hw _ _ rfl ?_ nofun
      intro t c m
      simp only [Array.mem_singleton,Pump.Command.send.injEq,Pump.Request.call.injEq] at m
      exact m.2 ▸ dismiss_quiet _
    split
    · exact done
    · rename_i rest
      exact append_fair done rfl (State.advance_quiet _ windows now (by
        rw [State.finish_checks]; simpa using rest))

private theorem State.submit_fair (s : State μ ε lim) (windows : Windows.State σ μ lim) (now : Instant)
    (source : Owner × Receipt μ ε) (token parent : String) (d : Decision μ ε lim)
    (ok : s.submit windows now source token parent = .ok d) {calls grants} :
    Fair (asked source.1 source.2 ++ s.waiting) calls grants d := by
  have refused : ∀ reason, Fair (asked source.1 source.2 ++ s.waiting) calls grants (s.refuse source reason) := by
    intro reason
    refine ⟨?_,nofun,fun o g m => absurd (by simpa [refuse] using m) (ended_source _ _ _ o g)⟩
    simp [refuse,waiting_eq,note_job,note_shown,ends_ended]
  unfold submit at ok
  split at ok <;> try contradiction
  rename_i free
  split at ok
  · cases ok; exact refused _
  split at ok
  · cases ok; exact refused _
  split at ok
  · cases ok; exact refused _
  cases ok
  have hj : s.job = none := by
    cases h : s.job with
    | none => rfl
    | some _ => simp [h] at free
  refine ⟨by simp [waiting_eq,hj,front],?_,nofun⟩
  intro t c m
  simp at m

private theorem State.response_fair (s : State μ ε lim) (j : Job μ ε) (hj : s.job = some j)
    (other : asked j.owner j.receipt = []) (p : OpenUri.Pending) (event : Session.Event) {calls grants} :
    Fair s.waiting calls grants (s.response j p event) := by
  unfold response
  split
  · exact s.retire_fair _ _ (by rw [hj]; exact other.symm) nofun
  · exact s.retire_fair _ _ (by rw [hj]; exact other.symm) nofun

private theorem State.hear_fair (s : State μ ε lim) (sender : String) (m : Wire.Message) {calls grants} :
    Fair s.waiting calls grants (s.hear sender m) := by
  unfold hear
  split
  · rename_i j rule hj _
    split
    · exact .same rfl
    split
    · split
      · exact s.abort_fair _
      · exact .same rfl
    · split
      · exact s.abort_fair _
      · exact .same rfl
    · split
      · rename_i other
        exact s.response_fair j hj (by simpa using other) _ _
      · exact s.abort_fair _
    · exact .same rfl
  · exact .same rfl

private theorem State.lost_fair (s : State μ ε lim) (old : String) {calls grants} :
    Fair s.waiting calls grants (s.lost old) := by
  unfold lost
  have first : ∀ {calls grants}, Fair s.waiting calls grants (match s.shown with
      | some w => if w.pending.rule.sender == old then s.finish w (.failed w.pending.dialog absent)
        else {model := s}
      | none => {model := s} : Decision μ ε lim) := by
    intro calls grants
    split
    · rename_i w hw
      split
      · exact s.finish_fair w hw _ _ rfl nofun nofun
      · exact .same rfl
    · exact .same rfl
  dsimp only
  split
  · split
    · exact append_fair first rfl (State.abort_fair _ _)
    · exact first
  · exact first

private theorem answer_dialog {p : FileChooser.Pending} {e : Session.Event} {c : FileChooser.Completion}
    (h : p.answer lim e = some c) : c.dialog = p.dialog := by
  unfold FileChooser.Pending.answer at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  unfold FileChooser.outcome
  split
  · split
    · split
      · rename_i ok
        obtain ⟨_,_,_,_,_,same,_⟩ := FileChooser.chosen_ok ok
        exact same
      · rfl
    · split <;> rfl
  · rfl

private theorem State.signal_fair (s : State μ ε lim) (sender : String) (m : Wire.Message) {calls} :
    Fair s.waiting calls (Granted μ ε lim (.signal sender m)) (s.signal sender m) := by
  unfold signal
  split
  · split
    · split
      · exact s.lost_fair _
      · exact .same rfl
    · exact .same rfl
  · split
    · exact s.hear_fair _ _
    · rename_i w hw
      split
      · rename_i outcome answered
        refine s.finish_fair w hw _ _ (answer_dialog answered) nofun ?_
        intro g eq
        obtain ⟨serial,reply,confirmed⟩ := w.confirmed
        exact ⟨w.job,w.request,serial,reply,_,w.pending,rfl,w.origin,confirmed,by rw [answered,eq],.inl rfl⟩
      · exact s.hear_fair _ _

private theorem dialog_of_accepted {j : Job μ ε} {req : FileChooser.Request}
    (h : Accepted lim j (.dialog req)) : asked j.owner j.receipt = [(j.owner,req.dialog)] := by
  obtain ⟨_,_,_,_,r,_,ok,payload⟩ := h
  obtain ⟨request,_,matched⟩ := Commands.prepare_ok _ _ _ _ _ ok
  unfold Commands.Prepared.Matches at matched
  rw [payload] at matched
  split at matched <;> try contradiction
  rename_i d req' op same
  cases same
  rw [asked,request,op]
  simp only [(FileChooser.prepare_ok matched).1]

private theorem State.confirmed_fair (s : State μ ε lim) (j : Job μ ε) (hj : s.job = some j)
    (req : FileChooser.Request) (origin : ∀ j, s.job = some j → Accepted lim j (.dialog req))
    (event : Session.Event) {calls} :
    Fair s.waiting calls (Granted μ ε lim event) (s.confirmed j hj req origin event) := by
  have made := dialog_of_accepted (origin j hj)
  unfold confirmed
  split
  · exact s.retire_ended j hj _ _
  · rename_i p h
    have same := (req.confirm_ok h).1
    split
    · exact s.retire_ended j hj _ _
    · rename_i free
      split
      · rename_i signal _
        refine s.retire_fair _ _ ?_ ?_
        · rw [hj]
          change [_] = asked j.owner j.receipt
          rw [made,← same]
          cases answered : p.answer lim signal with
          | none => rfl
          | some c => simp only [Option.getD_some,answer_dialog answered]
        · intro o g eq
          cases answered : p.answer lim signal with
          | none => rw [answered] at eq; cases eq
          | some c =>
            rw [answered] at eq
            simp only [Option.getD_some,Completion.dialog.injEq] at eq
            obtain ⟨rfl,rfl⟩ := eq
            exact ⟨j,req,_,event,signal,p,rfl,origin j hj,h,answered,.inr rfl⟩
      · refine ⟨?_,nofun,nofun⟩
        have empty : s.shown = none := by
          cases hs : s.shown with
          | none => rfl
          | some _ => simp [hs] at free
        simp [waiting_eq,hj,empty,front,back,made,same]

private theorem State.returned_fair (s : State μ ε lim) (payload : Commands.Payload)
    (origin : ∀ j, s.job = some j → Accepted lim j payload) (event : Session.Event) (d : Decision μ ε lim)
    (ok : s.returned payload origin event = .ok d) {calls} :
    Fair s.waiting calls (Granted μ ε lim event) d := by
  unfold returned at ok
  split at ok
  · contradiction
  · have hj := ‹s.job = some _›
    split at ok
    · rename_i done
      cases ok
      refine s.retire_fair _ _ ?_ nofun
      rw [hj]
      exact (List.isEmpty_iff.mp ((Bool.and_eq_true _ _).mp done).2).symm
    · cases ok; exact s.retire_ended _ hj _ _
  · have hj := ‹s.job = some _›
    split at ok
    · cases ok; exact s.retire_ended _ hj _ _
    · split at ok
      · rename_i other
        cases ok
        exact s.response_fair _ hj (by simpa using other) _ _
      · cases ok; exact s.retire_ended _ hj _ _
    · cases ok; exact .same rfl
  · cases ok
    exact s.confirmed_fair _ _ _ _ event

private theorem State.failed_fair (s : State μ ε lim) (d : Decision μ ε lim) (ok : s.failed = .ok d)
    {calls grants} : Fair s.waiting calls grants d := by
  unfold failed at ok
  split at ok <;> try contradiction
  · cases ok; exact .same rfl
  · cases ok; exact .same rfl
  · rename_i hj; cases ok; exact s.retire_ended _ hj _ _
  · rename_i hj _ _ _ _ _; cases ok; exact s.retire_ended _ hj _ _

private theorem askVersion_quiet {owner : String} {c : Client.Call}
    (ok : FileChooser.askVersion owner = .ok c) : ¬ Chooses c := by
  simp only [FileChooser.askVersion,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  simp [Chooses]

private theorem State.resolved_fair (s : State μ ε lim) (peer : String) (d : Decision μ ε lim)
    (ok : s.resolved peer = .ok d) {calls grants} : Fair s.waiting calls grants d := by
  unfold resolved at ok
  split at ok
  · contradiction
  rename_i j hj
  split at ok
  · cases ok; exact s.retire_ended j hj _ _
  dsimp only at ok
  have same : ∀ t : State μ ε lim, t.job = some {j with peer := {j.peer with owner := peer}} →
      t.shown = s.shown → t.waiting = s.waiting := by
    intro t ht hs
    rw [waiting_eq,waiting_eq,ht,hs,hj]
    rfl
  split at ok
  · split at ok
    · split at ok
      · rename_i call asking
        cases ok
        rw [← same {s with phase := .idle,job := _} rfl rfl]
        exact State.control_fair _ _ _ fun c eq f => by
          cases eq
          exact absurd f (askVersion_quiet asking)
      · cases ok; exact s.retire_ended j hj _ _
    · cases ok; exact .same (same {s with phase := .resolved,job := _,serial := 0} rfl rfl)
  · cases ok; exact .same (same {s with phase := .resolved,job := _,serial := 0} rfl rfl)
  · cases ok; exact .same (same {s with phase := .ready,job := _,serial := 0} rfl rfl)

private theorem State.versioned_fair (s : State μ ε lim) (event : Session.Event) (d : Decision μ ε lim)
    (ok : s.versioned event = .ok d) {calls grants} : Fair s.waiting calls grants d := by
  unfold versioned at ok
  split at ok
  · contradiction
  rename_i j hj
  split at ok
  · cases ok; exact s.retire_ended j hj _ _
  · cases ok
    refine .same ?_
    rw [waiting_eq,waiting_eq,hj]
    rfl

private theorem State.replied_fair (s : State μ ε lim) (event : Session.Event) (d : Decision μ ε lim)
    (ok : s.replied event = .ok d) {calls} : Fair s.waiting calls (Granted μ ε lim event) d := by
  unfold replied at ok
  dsimp only at ok
  split at ok
  · split at ok
    · exact s.failed_fair d ok
    · cases ok; exact .same rfl
  · split at ok <;> (cases ok; exact .same rfl)
  · split at ok
    · cases ok; exact .same rfl
    · exact s.resolved_fair _ d ok
  · split at ok <;> (cases ok; exact .same rfl)
  · split at ok <;> (cases ok; exact .same rfl)
  · split at ok
    · cases ok; exact .same rfl
    · cases ok; exact State.control_fair {s with serial := 0} _ _ nofun
  · split at ok <;> (cases ok; exact .same rfl)
  · split at ok
    · cases ok; exact .same rfl
    · exact s.versioned_fair _ d ok
  · split at ok
    · cases ok; exact .same rfl
    · exact s.returned_fair _ _ _ d ok
  · cases ok; exact .same rfl

private theorem State.receive_fair (s : State μ ε lim) (event : Session.Event) (d : Decision μ ε lim)
    (ok : s.receive event = .ok d) : Fair s.waiting never (Granted μ ε lim event) d := by
  rw [← s.written_waiting]
  unfold receive at ok
  split at ok
  · cases ok; exact s.written.signal_fair _ _
  · split at ok
    · cases ok; exact .same rfl
    · exact s.written.replied_fair _ d ok

/-- What a snapshot or a new command does to the dialogs. The call of a dialog leaves only in a check,
and then it is the whole batch. -/
theorem State.application_fair (s : State μ ε lim) (input : Input σ μ ε lim) (d : Decision μ ε lim)
    (ok : s.application input = .ok d) :
    (d.messages.toList.flatMap Completion.ends ++ d.model.waiting).Perm ((match input with
      | .submit _ _ source _ _ => asked source.1 source.2
      | _ => []) ++ s.waiting) ∧
    (∀ tag c, Pump.Command.send tag (.call c) ∈ d.commands → Chooses c →
      ∃ windows now, input = .check windows now ∧ Sends windows now d c) ∧
    ∀ o g, Completion.dialog o (.selected g) ∉ d.messages := by
  cases input with
  | submit windows now source token parent =>
    have h := s.submit_fair windows now source token parent d ok (calls := never) (grants := fun _ _ => False)
    exact ⟨h.once,fun t c m f => (h.quiet t c m f).elim,h.source⟩
  | check windows now =>
    cases ok
    have h := s.check_fair windows now (grants := fun _ _ => False)
    exact ⟨h.once,fun t c m f => ⟨windows,now,rfl,h.quiet t c m f⟩,h.source⟩
  | abort =>
    cases ok
    have h := s.written.abort_fair none (calls := never) (grants := fun _ _ => False)
    exact ⟨s.written_waiting ▸ h.once,fun t c m f => (h.quiet t c m f).elim,h.source⟩

/-- What an event from the bus does to the dialogs. It never sends the call of a dialog. -/
theorem State.receive_dialogs (s : State μ ε lim) (event : Session.Event) (d : Decision μ ε lim)
    (ok : s.receive event = .ok d) :
    (d.messages.toList.flatMap Completion.ends ++ d.model.waiting).Perm s.waiting ∧
    (∀ tag c, Pump.Command.send tag (.call c) ∈ d.commands → ¬ Chooses c) ∧
    ∀ o g, Completion.dialog o (.selected g) ∈ d.messages → Granted μ ε lim event o g :=
  have h := s.receive_fair event d ok
  ⟨h.once,h.quiet,h.source⟩

/-- The end of the connection answers every dialog that still waits. -/
theorem State.disconnected_dialogs (s : State μ ε lim) :
    s.disconnected.toList.flatMap Completion.ends = s.waiting := by
  unfold disconnected
  rw [waiting_eq]
  have one : ∀ (o : Owner) (r : Receipt μ ε) e, List.flatMap Completion.ends [ended o r e] = asked o r := by
    intro o r e
    simp [ends_ended]
  cases s.job <;> cases s.shown <;> simp only [Array.toList_append,List.flatMap_append,front,back,one] <;> rfl

/-- And it does so with `.failed`. -/
theorem State.disconnected_failed (s : State μ ε lim) (owner : Owner) (d : DialogRequest)
    (h : (owner,d) ∈ s.waiting) : ∃ reason, Completion.dialog owner (.failed d reason) ∈ s.disconnected := by
  refine ⟨.protocol "D-Bus" "the connection to the portal was lost",?_⟩
  unfold disconnected
  rw [waiting_eq] at h
  apply Array.mem_append.mpr
  rcases List.mem_append.mp h with h | h
  · left
    cases hj : s.job with
    | none => simp [hj,front] at h
    | some j =>
      simp only [hj,front] at h
      unfold asked at h
      split at h
      · rename_i request
        simp only [List.mem_singleton,Prod.mk.injEq] at h
        simp only [ended,request,h.1,h.2,Array.mem_singleton]
      · simp at h
  · right
    cases hw : s.shown with
    | none => simp [hw,back] at h
    | some w =>
      simp only [hw,back,List.mem_singleton,Prod.mk.injEq] at h
      simp only [h.1,h.2,Array.mem_singleton]

/-- There are at most two of them. -/
theorem State.disconnected_size (s : State μ ε lim) : s.disconnected.size ≤ 2 := by
  unfold disconnected
  cases s.job <;> cases s.shown <;> simp

/-- The answer to the dialog on the screen ends it, whatever else is in progress. -/
theorem State.receive_answer (s : State μ ε lim) (w : Shown μ ε lim) (sender : String) (m : Wire.Message)
    (outcome : FileChooser.Completion) (hw : s.shown = some w)
    (answered : w.pending.answer lim (.signal sender m) = some outcome) :
    ∃ d, s.receive (.signal sender m) = .ok d ∧ d.messages = #[.dialog w.job.owner outcome] ∧
      d.model.shown = none ∧ d.model.job = s.job := by
  have kept : s.written.shown = s.shown ∧ s.written.job = s.job := by
    unfold written; split <;> exact ⟨rfl,rfl⟩
  have rule : w.pending.rule.accepts sender m = true := by
    unfold FileChooser.Pending.answer at answered
    dsimp only at answered
    split at answered
    · assumption
    · contradiction
  have member : w.pending.rule.member = "Response" := by
    obtain ⟨_,_,confirmed⟩ := w.confirmed
    obtain ⟨_,_,_,_,r,_,ok,payload⟩ := w.origin
    have matched := (Commands.prepare_ok _ _ _ _ _ ok).2.2
    unfold Commands.Prepared.Matches at matched
    rw [payload] at matched
    split at matched <;> try contradiction
    rename_i same
    cases same
    rw [(w.request.confirm_ok confirmed).2,(FileChooser.prepare_ok matched).2.1]
  have other : watch.accepts sender m = false := by
    cases h : watch.accepts sender m with
    | false => rfl
    | true =>
      simp only [Session.Rule.accepts,Bool.and_eq_true,beq_iff_eq] at h rule
      have a := h.1.1.2
      have b := rule.1.1.2
      rw [a,member] at b
      exact absurd (Option.some.inj b) (by decide)
  refine ⟨_,rfl,?_,?_,?_⟩ <;>
    simp [signal,other,kept.1,hw,answered,finish,note_job,note_shown,kept.2]

private theorem State.retire_shown (s : State μ ε lim) (result cancel) :
    (s.retire result cancel).model.shown = s.shown := by
  unfold retire
  dsimp only
  split <;> simp [note_shown]

private theorem State.abort_shown (s : State μ ε lim) (reason) : (s.abort reason).model.shown = s.shown := by
  unfold abort
  split
  · rfl
  · dsimp only
    split <;> simp [note_shown,retire_shown]

private theorem State.signal_shown (s : State μ ε lim) (sender : String) (m : Wire.Message)
    (h : s.shown = none) : (s.signal sender m).model.shown = none := by
  have heard : (s.hear sender m).model.shown = none := by
    unfold hear response
    repeat' split
    all_goals simp [retire_shown,abort_shown,h]
  unfold signal lost
  simp only [h]
  repeat' split
  all_goals simp [append,abort_shown,h,heard]

/-- While a dialog waits for the user the connection is free: the reply that confirms its handle ends the
operation, unless the answer is already there. So other commands go on, and no deadline runs. -/
theorem State.shown_free (s : State μ ε lim) (event : Session.Event) (d : Decision μ ε lim)
    (ok : s.receive event = .ok d) (before : s.shown = none) (after : d.model.shown ≠ none) :
    d.model.canStart = true ∧ d.model.needsCheck = false ∧ d.model.job = none ∧ d.messages = #[] ∧
      d.commands = #[] := by
  have kept : s.written.shown = none := by
    unfold written; split <;> exact before
  unfold receive at ok
  generalize s.written = t at kept ok
  split at ok
  · cases ok; exact absurd (State.signal_shown _ _ _ kept) after
  split at ok
  · cases ok; exact absurd kept after
  have retired : ∀ result, (t.retire result).model.shown = none := fun _ => (retire_shown ..).trans kept
  unfold replied at ok
  dsimp only at ok
  split at ok
  · split at ok
    · unfold failed at ok
      split at ok <;> first
        | contradiction
        | (cases ok; exact absurd kept after)
        | (cases ok; exact absurd (retired _) after)
    · cases ok; exact absurd kept after
  · split at ok <;> (cases ok; exact absurd kept after)
  · split at ok
    · cases ok; exact absurd kept after
    · unfold resolved at ok
      dsimp only at ok
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact absurd kept after)
        | (cases ok; exact absurd (retired _) after)
  · split at ok <;> (cases ok; exact absurd kept after)
  · split at ok <;> (cases ok; exact absurd kept after)
  · split at ok <;> (cases ok; exact absurd kept after)
  · split at ok <;> (cases ok; exact absurd kept after)
  · split at ok
    · cases ok; exact absurd kept after
    · unfold versioned at ok
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact absurd kept after)
        | (cases ok; exact absurd (retired _) after)
  · split at ok
    · cases ok; exact absurd kept after
    · unfold returned response at ok
      split at ok
      · contradiction
      · split at ok <;> (cases ok; exact absurd (retired _) after)
      · repeat' split at ok
        all_goals first
          | (cases ok; exact absurd (retired _) after)
          | (cases ok; exact absurd kept after)
      · cases ok
        revert after
        unfold confirmed
        split
        · exact fun after => absurd (retired _) after
        · split
          · exact fun after => absurd (retired _) after
          · split
            · exact fun after => absurd (retired _) after
            · exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩
  · cases ok; exact absurd kept after

/-- A per-window ledger history. Include application-wide serial reservations
for gestures in sibling windows. These never grant authority locally. -/
inductive Action where
  | reserve (serial : Nat)
  | clock (time : Instant)
  | input (event : Event)

/-- Apply one authorization change. Application commands do not modify the ledger. -/
def advance (lim : Limits) (a : Activation.State) : Action → Activation.State
  | .reserve n => a.reserve n
  | .clock t => a.tick lim t
  | .input e => (a.observe e).1

/-- Replay a window's own ledger history in chronological order. -/
def replay (lim : Limits) (history : List Action) :=
  history.foldl (advance lim) Activation.State.initial

/-- A matching real gesture at an earlier position of this window's trace. -/
def Mint (lim : Limits) (history : List Action) (token : UserActivation) (time : Instant) : Prop :=
  ∃ pre e post, history = pre ++ .input e :: post ∧ Activation.genuine e = true ∧
    ((replay lim pre).observe e).2 = some token ∧ (replay lim pre).now = time

/-! ## Job origins and protected batches (review/PLAN.md §3c) -/

/-- The retained method for which the next write has to pass the gate. -/
private def Phase.pending? {job : Option (Job μ ε)} : Phase lim job → Option Commands.Payload
  | .calling payload false _ => some payload
  | _ => none

/-- Method stored during the protected write. -/
def State.pending? (s : State μ ε lim) := s.phase.pending?

theorem State.pending_eq (s : State μ ε lim) : s.pending?.isSome = s.callPending := by
  unfold pending? Phase.pending? callPending
  cases s.phase <;> try rfl
  rename_i written _
  cases written <;> rfl

/-- Assigning a transport serial preserves the exact source, the displayed
dialog, the pending payload and every subsequent first-byte check. -/
theorem State.issued_pending (s : State μ ε lim) (tag serial : UInt32) :
    let next := s.issued tag serial
    next.job = s.job ∧ next.shown = s.shown ∧ next.pending? = s.pending? ∧
    ∀ (windows : Windows.State σ μ lim) now,
      next.firstByte windows now = s.firstByte windows now := by
  unfold issued
  split <;> exact ⟨rfl,rfl,rfl,fun _ _ => by simp only [firstByte,← pending_eq] <;> rfl⟩

/-- No fresh dispatch. The operation and dialog can be retired independently. -/
structure Quiet (s t : State μ ε lim) : Prop where
  job : t.job = none ∨ t.job = s.job
  shown : t.shown = none ∨ t.shown = s.shown
  pending : t.pending? = none

private theorem Quiet.trans {s t u : State μ ε lim} (h : Quiet s t) (k : Quiet t u) :
    Quiet s u :=
  ⟨k.job.elim Or.inl (fun e => e.symm ▸ h.job),k.shown.elim Or.inl
    (fun e => e.symm ▸ h.shown),k.pending⟩

private theorem State.note_pending (s : State μ ε lim) (c : Completion) :
    (s.note c).pending? = s.pending? := by
  unfold note; split <;> rfl

private theorem State.written_jobs (s : State μ ε lim) :
    s.written.job = s.job ∧ s.written.shown = s.shown ∧ s.written.pending? = none := by
  unfold written
  split
  · exact ⟨rfl,rfl,rfl⟩
  · refine ⟨rfl,rfl,?_⟩
    unfold pending? Phase.pending?
    rename_i h
    split
    · rename_i payload origin eq
      exact absurd eq (h payload false origin)
    · rfl

private theorem State.retire_jobs (s : State μ ε lim) (result cancel) :
    (s.retire result cancel).model.job = none ∧ (s.retire result cancel).model.pending? = none := by
  unfold retire
  dsimp only
  split <;> simp only [note_job,note_pending,true_and] <;> rfl

private theorem State.retired (s : State μ ε lim) (result cancel) :
    Quiet s (s.retire result cancel).model :=
  ⟨.inl (s.retire_jobs result cancel).1,.inr (s.retire_shown result cancel),
    (s.retire_jobs result cancel).2⟩

private theorem State.aborted (s : State μ ε lim) (reason) (clean : s.pending? = none) :
    (s.abort reason).model.job = none ∧ Quiet s (s.abort reason).model := by
  unfold abort
  split
  · exact ⟨by assumption,.inr rfl,.inr rfl,clean⟩
  · dsimp only
    split <;> first
      | exact ⟨(s.retire_jobs _ _).1,s.retired _ _⟩
      | (simp [note_job]; exact ⟨.inl (by simp [note_job]),.inr (by simp [note_shown]),
          by rw [note_pending]; rfl⟩)

private theorem State.finished (s : State μ ε lim) (w : Shown μ ε lim) (outcome before)
    (clean : s.pending? = none) : Quiet s (s.finish w outcome before).model := by
  unfold finish
  exact ⟨.inr ((note_job ..).trans rfl),.inl ((note_shown ..).trans rfl),
    (note_pending ..).trans clean⟩

private theorem State.heard (s : State μ ε lim) (sender : String) (m : Wire.Message)
    (clean : s.pending? = none) : Quiet s (s.hear sender m).model := by
  unfold hear response
  repeat' split
  all_goals first
    | exact s.retired _ _
    | exact (s.aborted _ clean).2
    | exact ⟨.inr rfl,.inr rfl,clean⟩

private theorem State.lost_jobs (s : State μ ε lim) (old : String) (clean : s.pending? = none) :
    Quiet s (s.lost old).model := by
  unfold lost
  have first : Quiet s (match s.shown with
      | some w => if w.pending.rule.sender == old then s.finish w (.failed w.pending.dialog absent)
        else {model := s}
      | none => {model := s} : Decision μ ε lim).model := by
    repeat' split
    all_goals first | exact s.finished _ _ _ clean | exact ⟨.inr rfl,.inr rfl,clean⟩
  dsimp only
  split
  · split
    · exact first.trans (State.aborted _ _ first.pending).2
    · exact first
  · exact first

private theorem State.signalled (s : State μ ε lim) (sender : String) (m : Wire.Message)
    (clean : s.pending? = none) : Quiet s (s.signal sender m).model := by
  unfold signal
  repeat' split
  all_goals first
    | exact s.lost_jobs _ clean
    | exact s.heard _ _ clean
    | exact s.finished _ _ _ clean
    | exact ⟨.inr rfl,.inr rfl,clean⟩

/-- A response may retire a job, fill in its authenticated peer name or
version, or move it to the confirmed dialog slot. It cannot substitute a
different owner, command, activation, caller, handle token or parent. -/
inductive Received (s : State μ ε lim) (event : Session.Event) (t : State μ ε lim) : Prop where
  | quiet : Quiet s t → Received s event t
  | resolved (j : Job μ ε) (serial : UInt32) (peer : String) :
      event = .owner serial desktop peer → Wire.validUniqueName peer = true →
      s.job = some j → t.job = some {j with peer := {j.peer with owner := peer}} →
      t.shown = s.shown → t.pending? = none → Received s event t
  | version (j : Job μ ε) (serial version : UInt32) :
      FileChooser.readVersion j.peer.owner serial event = .ok version →
      s.job = some j → t.job = some {j with peer := {j.peer with version}} →
      t.shown = s.shown → t.pending? = none → Received s event t
  | confirmed (w : Shown μ ε lim) :
      s.job = some w.job → t.job = none → s.shown = none → t.shown = some w →
      t.pending? = none → Received s event t

private theorem State.returned_jobs (s : State μ ε lim) (payload : Commands.Payload)
    (origin : ∀ j, s.job = some j → Accepted lim j payload)
    (event : Session.Event) (d : Decision μ ε lim) (ok : s.returned payload origin event = .ok d) :
    Received s event d.model := by
  unfold returned response at ok
  split at ok
  · contradiction
  · split at ok <;> (cases ok; exact .quiet (s.retired _ _))
  · repeat' split at ok
    all_goals cases ok
    all_goals first | exact .quiet (s.retired _ _) | exact .quiet ⟨.inr rfl,.inr rfl,rfl⟩
  · cases ok
    unfold confirmed
    split
    · exact .quiet (s.retired _ _)
    split
    · exact .quiet (s.retired _ _)
    rename_i free
    split
    · exact .quiet (s.retired _ _)
    exact .confirmed _ (by assumption) rfl (by simpa using free) rfl rfl

private theorem State.resolved_jobs (s : State μ ε lim) (serial : UInt32) (peer : String)
    (d : Decision μ ε lim) (ok : s.resolved peer = .ok d) :
    Received s (.owner serial desktop peer) d.model := by
  unfold resolved at ok
  split at ok
  · contradiction
  rename_i j job
  split at ok
  · cases ok; exact .quiet (s.retired _ _)
  rename_i valid
  dsimp only at ok
  repeat' split at ok
  all_goals cases ok
  all_goals first
    | exact .quiet (s.retired _ _)
    | exact .resolved j serial peer rfl (by simpa using valid) job rfl rfl rfl

private theorem State.replied_jobs (s : State μ ε lim) (event : Session.Event) (d : Decision μ ε lim)
    (ok : s.replied event = .ok d) (clean : s.pending? = none) : Received s event d.model := by
  unfold replied at ok
  dsimp only at ok
  split at ok
  · split at ok
    · unfold failed at ok
      split at ok <;> first
        | contradiction
        | (cases ok; exact .quiet (s.retired _ _))
        | (cases ok; exact .quiet ⟨.inr rfl,.inr rfl,rfl⟩)
    · cases ok; exact .quiet ⟨.inr rfl,.inr rfl,clean⟩
  · split at ok <;> cases ok <;> exact .quiet ⟨.inr rfl,.inr rfl,by first | rfl | exact clean⟩
  · split at ok
    · cases ok; exact .quiet ⟨.inr rfl,.inr rfl,clean⟩
    · rename_i accepted
      simp at accepted
      rw [accepted.2]
      exact s.resolved_jobs _ _ _ ok
  · split at ok <;> cases ok <;> exact .quiet ⟨.inr rfl,.inr rfl,by first | rfl | exact clean⟩
  · split at ok <;> cases ok <;> exact .quiet ⟨.inr rfl,.inr rfl,by first | rfl | exact clean⟩
  · split at ok <;> cases ok <;> exact .quiet ⟨.inr rfl,.inr rfl,by first | rfl | exact clean⟩
  · split at ok <;> cases ok <;> exact .quiet ⟨.inr rfl,.inr rfl,by first | rfl | exact clean⟩
  · split at ok
    · cases ok; exact .quiet ⟨.inr rfl,.inr rfl,clean⟩
    · unfold versioned at ok
      split at ok
      · contradiction
      rename_i j job
      split at ok
      · cases ok; exact .quiet (s.retired _ _)
      rename_i version answer
      cases ok
      exact .version j _ version answer job rfl rfl rfl
  · split at ok
    · cases ok; exact .quiet ⟨.inr rfl,.inr rfl,clean⟩
    · exact s.returned_jobs _ _ _ _ ok
  · cases ok; exact .quiet ⟨.inr rfl,.inr rfl,clean⟩

/-- Session replies and signals do not enqueue another protected batch. -/
theorem State.receive_jobs (s : State μ ε lim) (event : Session.Event) (d : Decision μ ε lim)
    (ok : s.receive event = .ok d) : Received s event d.model := by
  obtain ⟨job,shown,clean⟩ := s.written_jobs
  have prior : Quiet s s.written := ⟨.inr job,.inr shown,clean⟩
  unfold receive at ok
  split at ok
  · cases ok; exact .quiet (prior.trans (s.written.signalled _ _ clean))
  split at ok
  · cases ok; exact .quiet prior
  cases s.written.replied_jobs event d ok clean with
  | quiet h => exact .quiet (prior.trans h)
  | resolved j i peer eq valid old next keep off =>
    exact .resolved j i peer eq valid (job.symm.trans old) next (keep.trans shown) off
  | version j i ver answer old next keep off =>
    exact .version j i ver answer (job.symm.trans old) next (keep.trans shown) off
  | confirmed w old next empty installed off =>
    exact .confirmed w (job.symm.trans old) next (shown.symm.trans empty) installed off

/-- A protected batch is a single method for the same retained job. Its
payload is the one stored for retry. -/
def Protected (s : State μ ε lim) (windows : Windows.State σ μ lim) (now : Instant)
    (d : Decision μ ε lim) : Prop :=
  ∃ j w r tag, s.job = some j ∧ live windows j.owner = some w ∧
    Commands.prepare lim (ledger windows now w) j.peer j.receipt = .ok r ∧
    d.commands = #[.send tag (.call (method r.payload))] ∧ d.model.job = some j ∧
    d.model.shown = s.shown ∧ d.model.active = ruleFor r.payload ∧
    d.model.pending? = some r.payload ∧ d.model.firstByte windows now = true

private theorem State.protected_emit (s : State μ ε lim) (windows : Windows.State σ μ lim)
    (now : Instant) (d : Decision μ ε lim) (ok : s.emit windows now = some d) :
    Protected s windows now d := by
  have first := s.emitted windows now d ok
  unfold emit at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i r authorized
  obtain ⟨j,w,job,found,prepared,active⟩ := authorize_ok authorized
  cases ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,permitted⟩ := first
  exact ⟨j,w,r,track,job,found,prepared,rfl,job,rfl,active,rfl,permitted⟩

private theorem State.advance_jobs (s : State μ ε lim) (windows : Windows.State σ μ lim)
    (now : Instant) (clean : s.pending? = none) :
    Quiet s (s.advance windows now).model ∨
      s.needsCheck = true ∧ Protected s windows now (s.advance windows now) ∧
      s.emit windows now = some (s.advance windows now) := by
  unfold advance
  split
  · exact .inl ⟨.inr rfl,.inr rfl,clean⟩
  split
  · exact .inl (s.aborted _ clean).2
  dsimp only
  split
  · rename_i ready
    split
    · exact .inr ⟨by simp [needsCheck,ready],s.protected_emit _ _ _ (by assumption),by assumption⟩
    · exact .inl (s.aborted _ clean).2
  · exact .inl ⟨.inr rfl,.inr rfl,clean⟩
  · exact .inl ⟨.inr rfl,.inr rfl,clean⟩
  · split
    · exact .inl (s.aborted _ clean).2
    unfold «begin»
    repeat' split
    all_goals first
      | exact .inl (s.aborted _ clean).2
      | exact .inl ⟨.inr rfl,.inr rfl,rfl⟩
  · split
    · exact .inl (s.aborted _ clean).2
    · exact .inl ⟨.inr rfl,.inr rfl,clean⟩

private theorem State.written_emit (s : State μ ε lim) (windows : Windows.State σ μ lim)
    (now : Instant) : s.written.emit windows now = s.emit windows now := by
  unfold written
  split
  · rename_i _ _ _ phase
    simp [emit,phase]
  · rfl

private theorem State.checked_jobs (s : State μ ε lim) (windows : Windows.State σ μ lim)
    (now : Instant) : Quiet s (s.check windows now).model ∨
      Protected s windows now (s.check windows now) ∧ s.emit windows now = some (s.check windows now) := by
  obtain ⟨job,shown,clean⟩ := s.written_jobs
  have prior : Quiet s s.written := ⟨.inr job,.inr shown,clean⟩
  unfold check
  dsimp only
  split
  · rcases s.written.advance_jobs windows now clean with quiet | ⟨_,protectedCall,emitted⟩
    · exact .inl (prior.trans quiet)
    unfold Protected at protectedCall
    rw [job,shown] at protectedCall
    exact .inr ⟨protectedCall,(s.written_emit windows now).symm.trans emitted⟩
  · rename_i w _
    have done := s.written.finished w (.cancelled w.pending.dialog)
      #[.send chore (.call (dismiss w.pending.rule))] clean
    split
    · exact .inl (prior.trans done)
    rename_i rest
    rcases State.advance_jobs _ windows now done.pending with quiet | ⟨needs,_⟩
    · exact .inl ((prior.trans done).trans quiet)
    rw [finish_checks] at needs
    contradiction

private theorem authorized_origin (lim : Limits) (a : Activation.State) (r : Receipt μ ε)
    (token parent : String) (ok : authorizedReceipt lim a r token parent = true) :
    ∃ t op, r.request = .privileged t op ∧ r.command = Cmd.guarded t op ∧
      a.accepts lim t = true := by
  simp only [authorizedReceipt,Id.run,pure,bind] at ok
  split at ok <;> try contradiction
  rename_i t op request
  split at ok <;> try contradiction
  rename_i actual payload checked
  split at ok <;> try contradiction
  rename_i same
  simp at same
  obtain ⟨rfl,rfl⟩ := same
  exact ⟨_,_,request,Cmd.execute_checked _ _ _ _ _ checked⟩

/-- A successful submit either refuses precisely the supplied receipt,
without installing a job, or accepts that exact command under the live
owner's ledger. Peer resolution starts with the supplied handle and parent. -/
theorem State.submitted (s : State μ ε lim) (windows : Windows.State σ μ lim) (now : Instant)
    (source : Owner × Receipt μ ε) (token parent : String) (d : Decision μ ε lim)
    (ok : s.application (.submit windows now source token parent) = .ok d) :
    s.canStart = true ∧ s.job = none ∧ d.model.shown = s.shown ∧ d.model.pending? = none ∧
    ((d.model.job = none ∧ d.commands = #[] ∧
      ∃ reason, d.messages = #[ended source.1 source.2 reason]) ∨
    (∃ w t op, live windows source.1 = some w ∧ source.2.request = .privileged t op ∧
      source.2.command = Cmd.guarded t op ∧ (ledger windows now w).accepts lim t = true ∧
      d.model.job = some ⟨source.1,source.2,⟨"",s.caller,token,parent,0⟩⟩ ∧
      d.commands = #[.send track (.resolve desktop)] ∧ d.messages = #[])) := by
  change s.submit windows now source token parent = .ok d at ok
  unfold submit at ok
  split at ok <;> try contradiction
  rename_i free
  simp at free
  have clean : s.pending? = none := by
    have idle := free.1
    unfold canStart at idle
    split at idle <;> try contradiction
    rename_i eq
    rw [pending?,eq]
    rfl
  have refused (reason : Option Error) (h : d = s.refuse source reason) :
      d.model.shown = s.shown ∧ d.model.pending? = none ∧ d.model.job = none ∧
      d.commands = #[] ∧ ∃ reason, d.messages = #[ended source.1 source.2 reason] := by
    rw [h]
    exact ⟨s.note_shown _,(s.note_pending _).trans clean,(s.note_job _).trans free.2,rfl,reason,rfl⟩
  refine ⟨free.1,free.2,?_⟩
  split at ok
  · cases ok; obtain ⟨h,c,f⟩ := refused _ rfl; exact ⟨h,c,.inl f⟩
  rename_i w found
  split at ok
  · cases ok; obtain ⟨h,c,f⟩ := refused _ rfl; exact ⟨h,c,.inl f⟩
  split at ok
  · cases ok; obtain ⟨h,c,f⟩ := refused _ rfl; exact ⟨h,c,.inl f⟩
  rename_i allowed
  cases ok
  obtain ⟨t,op,request,command,accepted⟩ := authorized_origin lim (ledger windows now w)
    source.2 token parent (by simpa using allowed)
  exact ⟨rfl,rfl,.inr ⟨w,t,op,found,request,command,accepted,rfl,rfl,rfl⟩⟩

/-- Exact application alternatives. A refusal keeps no attempted job.
Checks never swap jobs. Only a check may begin a protected method. -/
theorem State.application_jobs (s : State μ ε lim) (input : Input σ μ ε lim)
    (d : Decision μ ε lim) (ok : s.application input = .ok d) :
    Quiet s d.model ∨
    (∃ windows now source token parent caller,
      input = .submit windows now source token parent ∧ s.job = none ∧
      d.model.job = some ⟨source.1,source.2,⟨"",caller,token,parent,0⟩⟩ ∧
      d.model.shown = s.shown ∧ d.model.pending? = none) ∨
    (∃ windows now, input = .check windows now ∧ Protected s windows now d) := by
  cases input with
  | submit windows now source token parent =>
    obtain ⟨_,empty,shown,clean,refused | submitted⟩ := s.submitted _ _ _ _ _ _ ok
    · exact .inl ⟨.inl refused.1,.inr shown,clean⟩
    obtain ⟨_,_,_,_,_,_,_,job,_⟩ := submitted
    exact .inr (.inl ⟨_,_,_,_,_,_,rfl,empty,job,shown,clean⟩)
  | check windows now =>
    cases ok
    exact (s.checked_jobs windows now).imp_right fun h => .inr ⟨_,_,rfl,h.1⟩
  | abort =>
    cases ok
    obtain ⟨job,shown,clean⟩ := s.written_jobs
    have prior : Quiet s s.written := ⟨.inr job,.inr shown,clean⟩
    exact .inl (prior.trans (s.written.aborted _ clean).2)

/-- The protected phase tag on an application result identifies an
actual check and a singleton batch, even alongside dialog cancellation. -/
theorem State.application_pending (s : State μ ε lim) (input : Input σ μ ε lim)
    (d : Decision μ ε lim) (ok : s.application input = .ok d) (pending : d.model.callPending = true) :
    ∃ windows now, input = .check windows now ∧ Protected s windows now d := by
  rw [← pending_eq] at pending
  rcases s.application_jobs input d ok with quiet | ⟨_,_,_,_,_,_,_,_,_,_,clean⟩ | sent
  · simp [quiet.pending] at pending
  · simp [clean] at pending
  · exact sent

/-- A newly pending application decision is exactly the result of the
original model's emit function. No preceding dismissal, cancellation or
other output can be prepended to this batch. -/
theorem State.application_emit (s : State μ ε lim) (input : Input σ μ ε lim)
    (d : Decision μ ε lim) (ok : s.application input = .ok d) (pending : d.model.callPending = true) :
    ∃ windows now, input = .check windows now ∧ s.emit windows now = some d ∧
      Protected s windows now d := by
  obtain ⟨windows,now,rfl,protectedCall⟩ := s.application_pending input d ok pending
  cases ok
  rcases s.checked_jobs windows now with quiet | ⟨_,emitted⟩
  · rw [← pending_eq,quiet.pending] at pending
    contradiction
  · exact ⟨_,_,rfl,emitted,protectedCall⟩

/-- Session callbacks cannot install a batch that needs a first-byte check. -/
theorem State.receive_pending (s : State μ ε lim) (event : Session.Event) (d : Decision μ ε lim)
    (ok : s.receive event = .ok d) : d.model.callPending = false := by
  rw [← pending_eq]
  have clean : d.model.pending? = none := by
    cases s.receive_jobs event d ok with
    | quiet h => exact h.pending
    | _ => assumption
  rw [clean]
  rfl

/-- On connection loss only the retained job and shown dialog get
disconnect completions. There is no outgoing job in this result. -/
theorem State.disconnected_exact (s : State μ ε lim) :
    let reason := Error.protocol "D-Bus" "the connection to the portal was lost"
    s.disconnected.toList =
      (s.job.toList.map fun j => ended j.owner j.receipt (some reason)) ++
      (s.shown.toList.map fun w => .dialog w.job.owner (.failed w.pending.dialog reason)) := by
  cases job : s.job <;> cases shown : s.shown <;> simp [disconnected,job,shown]

/-- Starting or restarting a connection always starts without a retained
command or a protected write, even before the watch is acknowledged. -/
theorem startup_jobs (address : Address) (caller : String) (d : Decision μ ε lim)
    (ok : (config σ μ ε lim address).startup (config σ μ ε lim address).initial caller = .ok d) :
    d.model.job = none ∧ d.model.shown = none ∧ d.model.pending? = none := by
  simp only [config,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨rfl,rfl,rfl⟩

/-- Rechecking with a different activation state can fail. Two successful
preparations of one peer and receipt always build exactly the same request. -/
theorem prepare_unique {a b : Activation.State} {peer : Commands.Peer} {receipt : Receipt μ ε}
    {r q : Commands.Prepared} (first : Commands.prepare lim a peer receipt = .ok r)
    (second : Commands.prepare lim b peer receipt = .ok q) : r = q := by
  obtain ⟨hr,cr,_⟩ := Commands.prepare_ok _ _ _ _ _ first
  obtain ⟨hq,cq,_⟩ := Commands.prepare_ok _ _ _ _ _ second
  have eq : receipt.command.execute lim a = receipt.command.execute lim b := by
    rw [cr,cq]
    have same := hr.symm.trans hq
    injection same with tok op
    rw [tok,op]
  unfold Commands.prepare at first second
  rw [eq] at first
  exact Except.ok.inj (first.symm.trans second)

/-- The freshly authorized payload is exactly the pending method. -/
theorem State.pending_matches (s : State μ ε lim) {j : Job μ ε} (job : s.job = some j)
    {payload : Commands.Payload} (pending : s.pending? = some payload)
    {a : Activation.State} {r : Commands.Prepared}
    (prepared : Commands.prepare lim a j.peer j.receipt = .ok r) : r.payload = payload := by
  unfold pending? Phase.pending? at pending
  split at pending <;> try contradiction
  rename_i _ origin _
  cases pending
  obtain ⟨_,_,_,_,q,_,prior,same⟩ := origin j job
  exact (congrArg Commands.Prepared.payload (prepare_unique prepared prior)).trans same

/-! ## Non-pending command allowlist (review/PLAN.md §3c) -/

/-- The complete list of permitted housekeeping commands. Only two
forms are method calls, with exact payloads and tags. No signals,
method exports or arbitrary resolution requests occur here. -/
inductive Control : Pump.Command → Prop where
  | cancel (serial : UInt32) (nonzero : serial ≠ 0) : Control (.cancel serial)
  | resolve : Control (.send track (.resolve "org.freedesktop.portal.Desktop"))
  | subscribe (rule : Session.Rule) : Control (.send track (.subscribe rule))
  | unsubscribe (rule : Session.Rule) : Control (.send track (.unsubscribe rule))
  | removeShown (rule : Session.Rule) : Control (.send chore (.unsubscribe rule))
  | version {peer : String} {call : Client.Call} (ok : FileChooser.askVersion peer = .ok call) :
      Control (.send track (.call call))
  | close (rule : Session.Rule) : Control (.send chore (.call (dismiss rule)))

/-- A batch composed entirely of allowlisted control commands. -/
def Controls (batch : Array Pump.Command) : Prop := ∀ cmd ∈ batch, Control cmd

private theorem Controls.empty : Controls #[] := by simp [Controls]

private theorem Controls.one {cmd} (h : Control cmd) : Controls #[cmd] := by
  intro x mem
  cases Array.mem_singleton.mp mem
  exact h

private theorem Controls.append {a b : Array Pump.Command} (left : Controls a)
    (right : Controls b) : Controls (a ++ b) :=
  fun cmd mem => (Array.mem_append.mp mem).elim (left cmd) (right cmd)

/-- Every operation supported by portal preparation uses one of these
interfaces. Interface membership alone does not authorize a call. -/
def PrivilegedMethod (call : Client.Call) : Prop :=
  call.interface = some "org.freedesktop.portal.OpenURI" ∨
  call.interface = some "org.freedesktop.portal.Notification" ∨
  call.interface = some "org.freedesktop.portal.FileChooser"

/-- Neither a property query nor a dismissal can be a privileged method. -/
theorem Control.not_privileged {tag : UInt32} {call : Client.Call}
    (allowed : Control (.send tag (.call call))) : ¬ PrivilegedMethod call := by
  cases allowed with
  | version ok =>
    simp only [FileChooser.askVersion,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    cases ok
    simp [PrivilegedMethod]
  | close => simp [PrivilegedMethod,dismiss]

/-- Exact preparation excludes all allowlisted control methods. -/
theorem matched_method {peer : Commands.Peer} {r : Commands.Prepared}
    (matched : r.Matches lim peer) : PrivilegedMethod (method r.payload) := by
  unfold Commands.Prepared.Matches at matched
  split at matched <;> try contradiction
  · rename_i _ _ _ payload
    rw [payload]
    exact .inl (OpenUri.prepare_interface matched)
  · rename_i _ _ _ payload
    rw [payload]
    exact .inr (.inl (Notify.add_interface matched))
  · rename_i _ _ _ payload
    rw [payload]
    exact .inr (.inl (Notify.remove_interface matched))
  · rename_i _ _ _ payload
    rw [payload]
    exact .inr (.inr (congrArg Client.Call.interface (FileChooser.prepare_ok matched).2.2.1))

private theorem State.stop_controls (s : State μ ε lim) (cancel) :
    Controls (s.stopping cancel) := by
  unfold stopping
  split
  · rename_i ok
    exact .one (.cancel _ (by simpa using ((Bool.and_eq_true ..).mp ok).2))
  · exact .empty

private theorem State.retire_controls (s : State μ ε lim) (result cancel) :
    Controls (s.retire result cancel).commands := by
  unfold retire
  dsimp only
  split
  · exact (s.stop_controls cancel).append (.one (.unsubscribe _))
  · exact s.stop_controls cancel

private theorem dismissal_controls (payload : Commands.Payload) : Controls (dismissal payload) := by
  cases payload <;> first | exact .empty | exact .one (.close _)

private theorem State.abort_controls (s : State μ ε lim) (reason) :
    Controls (s.abort reason).commands := by
  unfold abort
  split
  · exact .empty
  dsimp only
  split <;> first
    | exact .empty
    | exact s.retire_controls _ _
    | exact (dismissal_controls _).append (s.retire_controls _ _)

private theorem State.finish_controls (s : State μ ε lim) (w : Shown μ ε lim)
    (outcome before) (prior : Controls before) : Controls (s.finish w outcome before).commands :=
  prior.append (.one (.removeShown _))

private theorem State.advance_controls (s : State μ ε lim) (windows : Windows.State σ μ lim)
    (now : Instant) : Controls (s.advance windows now).commands ∨
      s.needsCheck = true ∧ (s.advance windows now).model.callPending = true := by
  unfold advance
  split
  · exact .inl .empty
  split
  · exact .inl (s.abort_controls _)
  dsimp only
  split
  · rename_i ready
    split
    · rename_i d ok
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,pending,_⟩ := s.protected_emit _ _ d ok
      exact .inr ⟨by simp [needsCheck,ready],by rw [← pending_eq,pending]; rfl⟩
    · exact .inl (s.abort_controls _)
  · exact .inl .empty
  · exact .inl .empty
  · split
    · exact .inl (s.abort_controls _)
    unfold «begin»
    repeat' split
    all_goals first | exact .inl (s.abort_controls _) | exact .inl (.one (.subscribe _))
  · split
    · exact .inl (s.abort_controls _)
    · exact .inl .empty

private theorem State.check_controls (s : State μ ε lim) (windows : Windows.State σ μ lim)
    (now : Instant) (off : (s.check windows now).model.callPending = false) :
    Controls (s.check windows now).commands := by
  unfold check at off ⊢
  dsimp only at off ⊢
  split
  · rename_i present
    simp only [present] at off
    exact (s.written.advance_controls windows now).resolve_right fun h => by
      rw [h.2] at off
      contradiction
  · rename_i w _
    have done := s.written.finish_controls w (.cancelled w.pending.dialog)
      #[.send chore (.call (dismiss w.pending.rule))] (.one (.close _))
    split
    · exact done
    rename_i rest
    exact done.append ((State.advance_controls _ windows now).resolve_right fun h => by
      have needs := h.1
      rw [finish_checks] at needs
      contradiction)

/-- An application callback sets the protected flag exactly for a
non-control batch. This includes refusal, revocation, abort and all
combinations with an independently closing dialog. -/
theorem State.application_controls (s : State μ ε lim) (input : Input σ μ ε lim)
    (d : Decision μ ε lim) (ok : s.application input = .ok d) :
    Controls d.commands ↔ d.model.callPending = false := by
  constructor
  · intro controls
    apply Bool.eq_false_iff.mpr
    intro pending
    obtain ⟨_,_,_,_,_,_,tag,_,_,prepared,batch,_⟩ := s.application_pending input d ok pending
    rw [batch] at controls
    exact (controls _ (Array.mem_singleton.mpr rfl)).not_privileged
      (matched_method (Commands.prepare_ok _ _ _ _ _ prepared).2.2)
  intro off
  cases input with
  | submit windows now source token parent =>
    obtain ⟨_,_,_,_,refused | accepted⟩ := s.submitted _ _ _ _ _ _ ok
    · rw [refused.2.1]
      exact .empty
    obtain ⟨_,_,_,_,_,_,_,_,batch,_⟩ := accepted
    rw [batch]
    exact .one .resolve
  | check windows now =>
    cases ok
    exact s.check_controls windows now off
  | abort =>
    cases ok
    exact s.written.abort_controls _

/-- A privileged method anywhere in the application batch is the sole
command. The same check produced the prepared request and pending job. -/
theorem State.application_method (s : State μ ε lim) (input : Input σ μ ε lim)
    (d : Decision μ ε lim) (ok : s.application input = .ok d) (tag : UInt32)
    (call : Client.Call) (sent : Pump.Command.send tag (.call call) ∈ d.commands)
    (privileged : PrivilegedMethod call) :
    ∃ windows now j w r, input = .check windows now ∧ s.job = some j ∧
      live windows j.owner = some w ∧ Commands.prepare lim (ledger windows now w)
        j.peer j.receipt = .ok r ∧ d.commands = #[.send tag (.call call)] ∧
      call = method r.payload ∧ d.model.job = some j ∧ d.model.pending? = some r.payload ∧
      d.model.firstByte windows now = true := by
  cases pending : d.model.callPending with
  | false =>
    have controls := (s.application_controls input d ok).mpr pending
    exact absurd privileged (controls _ sent).not_privileged
  | true =>
    obtain ⟨windows,now,checked,j,w,r,t,job,found,prepared,batch,next,_,_,payload,first⟩ :=
      s.application_pending input d ok pending
    rw [batch] at sent
    obtain ⟨rfl,eq⟩ := Pump.Command.send.inj (Array.mem_singleton.mp sent)
    cases eq
    exact ⟨windows,now,j,w,r,checked,job,found,prepared,batch,rfl,next,payload,first⟩

private theorem State.hear_controls (s : State μ ε lim) (sender : String) (m : Wire.Message) :
    Controls (s.hear sender m).commands := by
  unfold hear response
  repeat' split
  all_goals first | exact .empty | exact s.retire_controls _ _ | exact s.abort_controls _

private theorem State.lost_controls (s : State μ ε lim) (old : String) :
    Controls (s.lost old).commands := by
  unfold lost
  have first : Controls (match s.shown with
      | some w => if w.pending.rule.sender == old then s.finish w (.failed w.pending.dialog absent)
        else {model := s}
      | none => {model := s} : Decision μ ε lim).commands := by
    repeat' split
    all_goals first | exact s.finish_controls _ _ _ .empty | exact .empty
  dsimp only
  split
  · split
    · exact first.append (State.abort_controls _ _)
    · exact first
  · exact first

private theorem State.signal_controls (s : State μ ε lim) (sender : String) (m : Wire.Message) :
    Controls (s.signal sender m).commands := by
  unfold signal
  repeat' split
  all_goals first
    | exact .empty
    | exact s.lost_controls _
    | exact s.hear_controls _ _
    | exact s.finish_controls _ _ _ .empty

private theorem State.returned_controls (s : State μ ε lim) (payload : Commands.Payload)
    (origin : ∀ j, s.job = some j → Accepted lim j payload)
    (event : Session.Event) (d : Decision μ ε lim) (ok : s.returned payload origin event = .ok d) :
    Controls d.commands := by
  unfold returned response at ok
  split at ok
  · contradiction
  · split at ok <;> (cases ok; exact s.retire_controls _ _)
  · repeat' split at ok
    all_goals cases ok
    all_goals first | exact .empty | exact s.retire_controls _ _
  · cases ok
    unfold confirmed
    repeat' split
    all_goals first | exact .empty | exact s.retire_controls _ _

private theorem State.resolved_controls (s : State μ ε lim) (peer : String)
    (d : Decision μ ε lim) (ok : s.resolved peer = .ok d) : Controls d.commands := by
  unfold resolved at ok
  split at ok
  · contradiction
  split at ok
  · cases ok; exact s.retire_controls _ _
  dsimp only at ok
  split at ok
  · split at ok
    · split at ok
      · rename_i call version
        cases ok
        exact .one (.version version)
      · cases ok; exact s.retire_controls _ _
    · cases ok; exact .empty
  · cases ok; exact .empty
  · cases ok; exact .empty

private theorem State.replied_controls (s : State μ ε lim) (event : Session.Event)
    (d : Decision μ ε lim) (ok : s.replied event = .ok d) : Controls d.commands := by
  unfold replied at ok
  dsimp only at ok
  split at ok
  · split at ok
    · unfold failed at ok
      split at ok <;> first
        | contradiction
        | (cases ok; exact .empty)
        | (cases ok; exact s.retire_controls _ _)
    · cases ok; exact .empty
  · split at ok <;> (cases ok; exact .empty)
  · split at ok
    · cases ok; exact .empty
    · exact s.resolved_controls _ _ ok
  · split at ok <;> (cases ok; exact .empty)
  · split at ok <;> (cases ok; exact .empty)
  · split at ok
    · cases ok; exact .empty
    · cases ok; exact .one (.unsubscribe _)
  · split at ok <;> (cases ok; exact .empty)
  · split at ok
    · cases ok; exact .empty
    · unfold versioned at ok
      split at ok
      · contradiction
      split at ok
      · cases ok; exact s.retire_controls _ _
      · cases ok; exact .empty
  · split at ok
    · cases ok; exact .empty
    · exact s.returned_controls _ _ _ _ ok
  · cases ok; exact .empty

/-- Every command created by a bus event is allowlisted, even if that
event supplies the owner, version or match needed by a later call. -/
theorem State.receive_controls (s : State μ ε lim) (event : Session.Event)
    (d : Decision μ ε lim) (ok : s.receive event = .ok d) : Controls d.commands := by
  unfold receive at ok
  split at ok
  · cases ok; exact s.written.signal_controls _ _
  split at ok
  · cases ok; exact .empty
  exact s.written.replied_controls event d ok

/-- Startup and reconnect send only the name-owner subscription. -/
theorem startup_controls (address : Address) (s : State μ ε lim) (caller : String)
    (d : Decision μ ε lim) (ok : (config σ μ ε lim address).startup s caller = .ok d) :
    d.commands = #[.send track (.subscribe watch)] ∧ Controls d.commands := by
  simp only [config,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨rfl,.one (.subscribe _)⟩

/-- Shutdown may only dismiss dialogs, even in the middle of a method.
Disconnect itself produces only completions, as in disconnected_exact. -/
theorem State.farewell_controls (s : State μ ε lim) : Controls s.farewell := by
  unfold farewell
  apply Controls.append
  · split
    · exact dismissal_controls _
    · exact .empty
  · split
    · exact .one (.close _)
    · exact .empty

/-! The complete grant also exposes shutdown callbacks outside the decision loop. -/

/-- Every farewell command, including one for a call still in flight,
is precisely a Request.Close dismissal. -/
theorem State.farewell_only (s : State μ ε lim) (cmd : Pump.Command) (mem : cmd ∈ s.farewell) :
    ∃ rule, cmd = .send chore (.call (dismiss rule)) := by
  unfold farewell at mem
  rcases Array.mem_append.mp mem with current | shown
  · split at current
    · unfold dismissal at current
      split at current <;> simp at current
      exact ⟨_,current⟩
    · simp at current
  · split at shown
    · exact ⟨_,Array.mem_singleton.mp shown⟩
    · simp at shown

/-- At the actual pump configuration, startup, bus callbacks and farewell
are always control traffic. A non-pending application decision is exactly
a control batch. The disconnect callback returns just the two optional
completion sources of the old connection. -/
theorem config_controls (address : Address) (s : State μ ε lim) :
    let cfg := config σ μ ε lim address
    (∀ caller d, cfg.startup s caller = .ok d → Controls d.commands) ∧
    (∀ event d, cfg.receive s event = .ok d → Controls d.commands) ∧
    (∀ input d, cfg.application s input = .ok d →
      (Controls d.commands ↔ d.model.callPending = false)) ∧
    Controls (cfg.farewell s) ∧
    (let reason := Error.protocol "D-Bus" "the connection to the portal was lost"
     (cfg.disconnected s).toList =
       (s.job.toList.map fun j => ended j.owner j.receipt (some reason)) ++
       (s.shown.toList.map fun w => .dialog w.job.owner (.failed w.pending.dialog reason))) :=
  ⟨fun caller d ok => (startup_controls address s caller d (σ := σ) ok).2,
    s.receive_controls,s.application_controls,s.farewell_controls,s.disconnected_exact⟩

/-- Proof interface for the private correlation serial. Zero means that
there is no serial assigned yet. -/
def State.Tracks (s : State μ ε lim) (serial : UInt32) : Prop :=
  s.serial = serial

/-- Each model has exactly one correlation serial, including the idle value. -/
theorem State.tracks_exists (s : State μ ε lim) : ∃ n, s.Tracks n ∧ ∀ m, s.Tracks m → m = n :=
  ⟨s.serial,rfl,fun _ h => Eq.symm h⟩

/-- The tracking tag records a serial only when the slot is free. -/
theorem State.tracks_issued {s : State μ ε lim} {prior : UInt32} (h : s.Tracks prior)
    (tag serial : UInt32) :
    (s.issued tag serial).Tracks (if tag == 0x5052544c && prior == 0 then serial else prior) := by
  unfold Tracks at h ⊢
  subst prior
  unfold issued track
  split <;> rfl

/-- A protected emission prepares a free correlation slot and exactly one
method carrying the tracking tag. -/
theorem State.emit_tracking {s : State μ ε lim} {windows : Windows.State σ μ lim}
    {now : Instant} {d : Decision μ ε lim} (ok : s.emit windows now = some d) :
    d.model.Tracks 0 ∧ ∃ call, d.commands = #[.send 0x5052544c (.call call)] := by
  unfold emit at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨rfl,_,rfl⟩

end LeanGtk.Portal.Dispatch
