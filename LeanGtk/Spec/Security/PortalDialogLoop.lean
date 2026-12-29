import LeanGtk.Backend.X11.Portal

/-! # The file dialog of the portal in the X11 loop (Plan.md §4.11 C-1 and C-3)

These statements are about `Portal.Dispatch.State` and `Driver.Loop.State`, whose functions
`Driver.runWithPortals` runs. `Security/PortalDialog` says what a call and an answer contain, and
`portal_source` that a receipt comes from a command of the program. They hold for every state of the
service, not only for those of one run. That the socket asks `Loop.State.permit` before the first byte is
the contract of the host operation `checkedWrite`, which is outside what is proved. -/

namespace LeanGtk.Spec
open Portal Portal.Dispatch DBus

/-- PRIMARY SPEC
C-1. The service sends a call to the file chooser of the portal in one case only: a check of the present
windows, for the command in progress, which is an accepted `openDialog` from a window that is still open,
with a token that is still accepted at this moment. The call is exactly the one prepared for that dialog,
and nothing else is in the batch. Until its first byte has gone, `firstByte` must hold, and that again
needs the window to be open and the token to be accepted, at that later time. An event from the bus never
makes the service send such a call. The question for the version, which only a folder needs, goes to
another interface and shows nothing. -/
def portal_dialog_sent : Prop :=
  ∀ (σ μ ε : Type) (lim : Limits) (s : State μ ε lim) (d : Decision μ ε lim) (tag : UInt32) (c : Client.Call),
    .send tag (.call c) ∈ d.commands → c.interface = some "org.freedesktop.portal.FileChooser" →
    (∀ input : Input σ μ ε lim, s.application input = .ok d →
      ∃ windows now j w token dialog request, input = .check windows now ∧ d.model.job = some j ∧
        live windows j.owner = some w ∧ j.receipt.command = .openDialog token dialog ∧
        j.receipt.request = .privileged token (.openDialog dialog) ∧
        (ledger windows now w).accepts lim token = true ∧
        FileChooser.prepare lim j.peer.owner j.peer.caller j.peer.handleToken dialog j.peer.parent
          j.peer.version = .ok request ∧
        c = request.call ∧ d.commands.size = 1 ∧ d.model.callPending = true ∧
        ∀ (later : Windows.State σ μ lim) (time : Instant), d.model.firstByte later time = true →
          ∃ w, live later j.owner = some w ∧ (ledger later time w).accepts lim token = true) ∧
    ∀ event, s.receive event ≠ .ok d

/-- PRIMARY SPEC
C-1. While a call that needs a permission has not begun, the loop of `Driver.runWithPortals` permits the
write only if `firstByte` holds for the windows of the display and the time that it is asked about, and never
while this display closes or has work left to do. That the loop asks about the present display and the
present time is not part of this statement. -/
def portal_dialog_permit : Prop :=
  ∀ (σ μ ε ρ : Type) (address : Address) (complete : Completion → Option μ)
    (s : Driver.Loop.State (State μ ε .default) σ μ ε ρ)
    (b : Driver.Loop.Service (State μ ε .default) σ μ ε)
    (x : X11.Multi.State σ μ ε ρ .default) (out : X11.Multi.Output μ ε) (t : Instant),
    s.service = some b → b.hooks = (Driver.Loop.portals σ μ ε address complete).hooks →
    b.pump.model.callPending = true → s.permit x out t = true →
    x.closing = false ∧ out.more = false ∧ ∃ rt, x.runtime = some rt ∧ rt.busy = false ∧
      b.pump.model.firstByte rt.state (t - x.epoch) = true

/-- PRIMARY SPEC
C-1, C-3. A grant comes only out of an event from the bus, and there is all of this behind it: an accepted
`openDialog` of the window that gets the grant, with a token that some state of the windows accepts at some
time (`portal_dialog_sent` says of each call that its token was accepted when it was made); the call prepared
for it; the reply that confirmed the handle of this call; and a `Response` signal from the
same portal on that handle. The event is this signal or, if the signal came first, the reply. The grant
names the dialog of that command, and its path is a valid path with a type that the dialog allows. -/
def portal_dialog_origin : Prop :=
  ∀ (σ μ ε : Type) (lim : Limits) (s : State μ ε lim) (d : Decision μ ε lim)
    (owner : WindowRoster.Owner) (g : Grant),
    .dialog owner (.selected g) ∈ d.messages →
    (∀ input : Input σ μ ε lim, s.application input ≠ .ok d) ∧
    ∀ event, s.receive event = .ok d →
      ∃ (σ : Type) (windows : Windows.State σ μ lim) (now : Instant) (w : Windows.WindowState μ lim)
        (j : Job μ ε) (token : UserActivation) (request : FileChooser.Request) (serial : UInt32)
        (reply response : Session.Event) (p : FileChooser.Pending) (m : Wire.Message),
        j.owner = owner ∧ live windows owner = some w ∧ j.receipt.command = .openDialog token g.dialog ∧
        j.receipt.request = .privileged token (.openDialog g.dialog) ∧
        (ledger windows now w).accepts lim token = true ∧
        FileChooser.prepare lim j.peer.owner j.peer.caller j.peer.handleToken g.dialog j.peer.parent
          j.peer.version = .ok request ∧
        request.confirm serial reply = .ok p ∧ p.answer lim response = some (.selected g) ∧
        response = .signal j.peer.owner m ∧ Export.text m 1 = some request.handle ∧
        Export.text m 3 = some "Response" ∧ (response = event ∨ reply = event) ∧
        FileDrop.validPath g.path = true ∧ g.dialog.allows g.path = true

/-- PRIMARY SPEC
C-3. No dialog is lost and none is answered twice. In every step of the service the dialogs that it ends
and those that still wait are, each as often, the ones that waited before and the one that was submitted.
When the connection to the bus is lost, exactly those that wait are ended, all with `.failed`. A step that
gives an error is such a loss: the loop then drops the service and uses the state from before. -/
def portal_dialog_once : Prop :=
  ∀ (σ μ ε : Type) (lim : Limits) (s : State μ ε lim) (d : Decision μ ε lim),
    (∀ windows now source token parent,
      s.application (.submit (σ := σ) windows now source token parent) = .ok d →
      (d.messages.toList.flatMap Completion.ends ++ d.model.waiting).Perm
        (asked source.1 source.2 ++ s.waiting)) ∧
    (∀ windows now, s.application (.check (σ := σ) windows now) = .ok d →
      (d.messages.toList.flatMap Completion.ends ++ d.model.waiting).Perm s.waiting) ∧
    (∀ event, s.receive event = .ok d →
      (d.messages.toList.flatMap Completion.ends ++ d.model.waiting).Perm s.waiting) ∧
    s.disconnected.toList.flatMap Completion.ends = s.waiting ∧
    ∀ owner dialog, (owner,dialog) ∈ s.waiting →
      ∃ reason, .dialog owner (.failed dialog reason) ∈ s.disconnected

/-- PRIMARY SPEC
C-3. If the portal answers the dialog on the screen, then in that same step the program gets this answer
for the window of the dialog, and nothing else, and the dialog is over. A command that is in progress at
that time stays in progress. -/
def portal_dialog_answered : Prop :=
  ∀ (μ ε : Type) (lim : Limits) (s : State μ ε lim) (w : Shown μ ε lim) (sender : String)
    (m : Wire.Message) (outcome : FileChooser.Completion),
    s.shown = some w → w.pending.answer lim (.signal sender m) = some outcome →
    ∃ d, s.receive (.signal sender m) = .ok d ∧ d.messages = #[.dialog w.job.owner outcome] ∧
      d.model.shown = none ∧ d.model.job = s.job

/-- SECONDARY SPEC
C-3. A dialog that waits for the user does not hold up the service. The event that puts it on the screen
ends the command: the next one can start, no check is due, and nothing is sent. The loop has a deadline
for a command in progress only, so the dialog can stay open for any time. -/
def portal_dialog_unhurried : Prop :=
  ∀ (μ ε : Type) (lim : Limits) (s : State μ ε lim) (event : Session.Event) (d : Decision μ ε lim),
    s.receive event = .ok d → s.shown = none → d.model.shown ≠ none →
    d.model.canStart = true ∧ d.model.needsCheck = false ∧ d.model.job = none ∧
      d.messages = #[] ∧ d.commands = #[]

/-- PRIMARY SPEC
C-3. When the loop of `Driver.runWithPortals` loses its connection, each dialog that waits gets a `.failed`
for its own window: the one in preparation, the one on the screen, and each that still stood in the queue.
It is left out only if the program's own function gives no message for it. This needs room for the
notices: at most `Limits.eventQueue` with those that wait already. -/
def portal_dialog_lost : Prop :=
  ∀ (σ μ ε ρ : Type) (address : Address) (complete : Completion → Option μ)
    (s : Driver.Loop.State (State μ ε .default) σ μ ε ρ)
    (b : Driver.Loop.Service (State μ ε .default) σ μ ε) (e : Error),
    let grant := Driver.Loop.portals σ μ ε address complete
    s.service = some b → b.hooks = grant.hooks → b.disconnect = grant.config.disconnected →
    s.notices.length + b.queue.size + 2 ≤ Limits.default.eventQueue →
    (s.failed e).service.isNone ∧
    ∀ owner dialog, ((owner,dialog) ∈ b.pump.model.waiting ∨
        ∃ item ∈ b.queue, (owner,dialog) ∈ asked item.1 item.2) →
      ∃ reason, ∀ msg, complete (.dialog owner (.failed dialog reason)) = some msg →
        .message owner msg ∈ (s.failed e).notices

end LeanGtk.Spec
