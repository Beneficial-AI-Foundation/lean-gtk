import LeanGtk.App.Hello
import LeanGtk.Spec.Privacy.SelectionObservation
import LeanGtk.Backend.X11.Restricted

/-! # Restricted application handoffs (Plan.md §4.11 C-0, C-2, C-5, review/PLAN.md §1b)

These are the decisions and output channels at the shared window boundary.
A request can still be declined by the backend. A frame can still fail to
reach the screen. Discovery traffic is outside the application inventory.
-/

namespace LeanGtk.Spec
open Windows Windows.Restricted

/-- Check the decision itself, even for a receipt with a placeholder command. -/
def Allowed (cfg : Profile) {μ ε : Type} (r : Commands.Receipt μ ε) : Prop :=
  ∀ c, Capability.receipt r = some c → c ∈ cfg.policy.grants

/-- Include the serialized transfer slot and automatic channels such as the
first frame, wakeups, task cancellation and shutdown. -/
def HandoffAllowed (cfg : Profile) {σ μ ε ρ : Type} {lim : Limits}
    (m : Machine σ μ ε ρ lim) (out : Windows.Output μ ε) : Prop :=
  Carries (Allowed cfg) m out ∧
    (∀ c ∈ (Capability.windows out).channels, c ∈ cfg.policy.grants) ∧
    (∀ _f ∈ out.frames, Capability.display ∈ cfg.policy.grants)

/-- PRIMARY SPEC
C-0, C-5. Without field permission a direct paste reply fails before the
window budget, even with an exact ticket or a separate clipboard read grant.
Neither the session entry nor the backend adapter returns an edited machine,
a message or a callback. With permission the adapter retains ordinary busy
and admission checks and runs the restricted continuation. -/
def profile_paste_input : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (o : WindowRoster.Owner) (ticket : Nat) (text : String),
    let input : Windows.Input μ ρ := .pasted o ticket text
    (Capability.fieldPaste ∉ cfg.policy.grants →
      (∀ s : Session cfg σ μ ε ρ lim,
        Restricted.step p s input mode = .error (reason .fieldPaste)) ∧
      ∀ m : Machine σ μ ε ρ lim,
        stepMachine cfg p m input mode = .error (reason .fieldPaste)) ∧
    (Capability.fieldPaste ∈ cfg.policy.grants →
      ∀ m : Machine σ μ ε ρ lim, stepMachine cfg p m input mode = (do
        if m.busy then throw (.invalidArgument "resume the pending window input first")
        let (t,errors) ← Windows.accept m input
        let (next,out) := resumeMachine cfg p t mode
        return (next,{out with errors := errors.toArray ++ out.errors})))

/-- PRIMARY SPEC
C-0, C-5. A restricted field completion uses the slot ticket and checks owner and
busy state. It behaves as the ordinary completion with the supplied text if
granted, and as a cancellation otherwise. A successful cancellation frees the
slot without changing the window state or scheduling any work. -/
def profile_paste_completion : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Profile) (s : Session cfg σ μ ε ρ lim)
    (o : WindowRoster.Owner) (text : Option String),
    let result := s.completePaste o text
    result.map Session.machine = s.machine.completePaste o
      (if Capability.fieldPaste ∈ cfg.policy.grants then text else none) ∧
    (Capability.fieldPaste ∉ cfg.policy.grants → ∀ next, result = .ok next →
      next.machine = {s.machine with clipboard := none} ∧ next.machine.todo = [])

/-- PRIMARY SPEC
C-0, C-5. Only an authorized ordinary read slot may receive a message through
the restricted clipboard callback. A write or field ticket cannot carry one.
A mismatched owner or busy machine still fails the ordinary completion checks.
For a permitted read this checks the channel, not the source of the message. -/
def profile_clipboard_callback : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Profile) (s : Session cfg σ μ ε ρ lim)
    (o : WindowRoster.Owner) (msg : Option μ),
    let result := s.completeClipboard o msg
    let permitted := Capability.clipboardRead ∈ cfg.policy.grants ∧
      ∃ owner r reply, s.machine.clipboard = some (owner,r) ∧
        r.request = .clipboardRead reply
    (permitted → result.map Session.machine = s.machine.completeClipboard o msg) ∧
    (¬ permitted → result.map Session.machine = s.machine.completeClipboard o none ∧
      ∀ next, result = .ok next →
        next.machine = {s.machine with clipboard := none} ∧ next.machine.todo = [])

/-- SECONDARY SPEC
C-0. The restricted publication boundary forwards every cancellation when
tasks are permitted. Otherwise it forwards none and reports any attempted
cancellation with a fixed error, even for a foreign backend machine. -/
def profile_cancellations : Prop :=
  ∀ (μ ε : Type) (cfg : Profile) (out : Windows.Output μ ε),
    let sent := release cfg out
    if Capability.task ∈ cfg.policy.grants then
      sent.cancelTasks = out.cancelTasks ∧ sent.errors = out.errors
    else sent.cancelTasks = #[] ∧ sent.errors =
      if out.cancelTasks.isEmpty then out.errors else out.errors.push (reason .task)

/-- SECONDARY SPEC
C-0. Given a permitted incoming slot, the restricted backend continuation
preserves slot authorization and releases only permitted decisions and
output channels, even after backpressure or a last close. -/
def profile_resume_allowed : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Profile) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (mode : Runtime.Mode μ),
    (∀ x ∈ m.clipboard, Allowed cfg x.2) →
      let b := resumeMachine cfg p m mode
      HandoffAllowed cfg b.1 b.2

/-- PRIMARY SPEC
C-0. Every successful restricted startup, with either clipboard mode,
releases only permitted requests, including the first publication. -/
def profile_start_allowed : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Profile) (p : Program σ μ ε ρ)
    (settings : Runtime.Config μ lim) (mode : Runtime.Mode μ) (serialize : Bool)
    (s : Session cfg σ μ ε ρ lim) (out : Windows.Output μ ε),
    Restricted.start cfg p settings mode serialize = .ok (s,out) →
      HandoffAllowed cfg s.machine out

/-- SECONDARY SPEC
C-0. X11 initializes without application outputs or a pending transfer.
Any successful call to its installed launch function, including from a
later state with the same bindings, returns permitted first handoffs. -/
def x11_profile_start_allowed : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Profile) (p : Program σ μ ε ρ)
    (config : X11.Backend.Config μ lim) (name data : ByteArray) (mode : Runtime.Mode μ) (now : Instant)
    (s : X11.Multi.State σ μ ε ρ lim) (out : X11.Multi.Output μ ε),
    X11.Multi.startRestricted cfg p config name data mode now = .ok (s,out) →
      X11.Multi.Configured s cfg p mode ∧ s.profile? = some cfg ∧ s.runtime = none ∧
      s.awaiting = false ∧ out.outputs = #[] ∧
      ∀ (t : X11.Multi.State σ μ ε ρ lim) (settings : Runtime.Config μ lim)
        (m : Machine σ μ ε ρ lim) (first : Windows.Output μ ε),
        t.bindings = s.bindings → t.bindings.2.2.1 settings = .ok (m,first) →
          HandoffAllowed cfg m first

open X11.Multi

variable {σ μ ε ρ : Type} {lim : Limits}

/-- The ready-to-deliver application record list and every automatic output
channel. This does not classify incoming or unsolicited X11 traffic. -/
def ReportAllowed (cfg : Profile) (out : Windows.Output μ ε) : Prop :=
  (∀ x ∈ out.records.toList, Allowed cfg x.2) ∧
    ∀ c ∈ (Capability.windows out).channels, c ∈ cfg.policy.grants

/-- Each observed submission corresponds to the successful selection call
with this slot's actual owner, decision, input wire and returned wire. -/
def SubmissionAllowed (cfg : Profile) (e : Edge σ μ ε ρ lim) : Prop :=
  Submission e →
    let before := e.1.1
    let after := e.2.value.1
    ∃ wire rt o r w cap, before.session = some wire ∧ before.runtime = some rt ∧
      rt.clipboard = some (o,r) ∧ before.awaiting = false ∧
      before.submit wire rt o r = .ok w ∧ after.session = some w ∧
      Capability.receipt r = some cap ∧ cap ∈ cfg.policy.grants

/-- Invariant at a transport boundary. Authorization of a pending slot
continues even when the wire needs several steps to finish its transfer. -/
def ActiveProfile (cfg : Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (s : X11.Multi.State σ μ ε ρ lim) : Prop :=
  Configured s cfg p mode ∧ Authority.Slot cfg s

/-- Both sides of a transport iteration, including the ordered accumulator. -/
def BatchProfile (cfg : Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (b : Batch σ μ ε ρ lim) : Prop :=
  ActiveProfile cfg p mode b.1 ∧ ∀ out ∈ b.2.2.1, ReportAllowed cfg out

/-- Every step has at least one exact witness, and safety applies to all
witnesses. The final accumulator alone could miss a submitted request. -/
def StepAllowed (cfg : Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (s : X11.Multi.State σ μ ε ρ lim) (i : X11.Multi.Input μ ρ)
    (t : X11.Multi.State σ μ ε ρ lim) (out : X11.Multi.Output μ ε) : Prop :=
  ActiveProfile cfg p mode t ∧ (∀ a ∈ out.outputs, ReportAllowed cfg a) ∧
    (∃ xs, Trace s i xs t out) ∧
    ∀ xs, Trace s i xs t out → ∀ e ∈ xs,
      BatchProfile cfg p mode e.1 ∧ BatchProfile cfg p mode e.2.value ∧ SubmissionAllowed cfg e

/-- PRIMARY SPEC
C-0. A restricted X11 step preserves the installed program, mode, policy
and slot authority. Every intermediate and returned application report
is permitted. Every selection submission in the step has a grant. -/
def x11_profile_step_allowed : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (s t : X11.Multi.State σ μ ε ρ lim) (i : X11.Multi.Input μ ρ)
    (out : X11.Multi.Output μ ε), ActiveProfile cfg p mode s →
    X11.Multi.step s i = .ok (t,out) → StepAllowed cfg p mode s i t out

/-- SECONDARY SPEC
C-0. Every admitted prefix, including one followed by failure, preserves
the profile, slot authority and earlier decisions. Any next successful
iteration also preserves them and its submissions require a grant. -/
def x11_profile_prefix_allowed : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (s : X11.Multi.State σ μ ε ρ lim) (i : X11.Multi.Input μ ρ)
    (b : Batch σ μ ε ρ lim), ActiveProfile cfg p mode s → Before s i b →
      BatchProfile cfg p mode b ∧
      ∀ r, iteration b = .ok r → BatchProfile cfg p mode r.value ∧ SubmissionAllowed cfg (b,r)

/-- The restricted host iterates the records directly to launch jobs and
uses the separate cancellation array. Include the public task projection
as well. This claim concerns the inputs to the host, independent of IO. -/
def AuthorizedReport (cfg : Profile) (out : Windows.Output μ ε) : Prop :=
  ReportAllowed cfg out ∧
    (Capability.task ∉ cfg.policy.grants →
      (∀ x ∈ out.records, ∀ id job, x.2.request ≠ .task id job) ∧
        out.tasks = [] ∧ out.cancelTasks = #[])

/-- Include every intermediate application batch, even during a turn
that will fail. An unsuccessful iteration returns no new accumulator. -/
def AuthorizedBatch (cfg : Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (b : Batch σ μ ε ρ lim) : Prop :=
  ActiveProfile cfg p mode b.1 ∧ ∀ a ∈ b.2.2.1, AuthorizedReport cfg a

/-- Every possible next input, without assuming that it succeeds. A
rejected step has no returned handoff trace. The prefix clause still
covers all earlier iterations, including a submission followed by failure. -/
def ProfileAttempt (cfg : Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (s : X11.Multi.State σ μ ε ρ lim) (i : X11.Multi.Input μ ρ) : Prop :=
  (∀ b, Before s i b → AuthorizedBatch cfg p mode b ∧
    ∀ r, iteration b = .ok r → AuthorizedBatch cfg p mode r.value ∧ SubmissionAllowed cfg (b,r)) ∧
  match X11.Multi.step s i with
  | .error _ => ∀ xs t out, ¬ Trace s i xs t out
  | .ok (t,out) => StepAllowed cfg p mode s i t out ∧
      ∀ a ∈ out.outputs, AuthorizedReport cfg a

/-- Direct pure startup or the host switches installed by
`XHost.connectRestricted` before the first turn. -/
def ProfileInitial (s initial : X11.Multi.State σ μ ε ρ lim) : Prop :=
  initial = s ∨ ∃ paced latched, initial = ((s.share false).pace paced).latch latched

/-- PRIMARY SPEC
C-0. Start the restricted X11 application, optionally install the host's
pacing and sampling switches, then run any finite number of turns. Every
reported decision and automatic output channel is permitted. Without a
task grant there is no job launch or cancellation for the host to perform.
At every reachable boundary the original profile and slot authority hold.
For every next input, including errors, all admitted prefixes and each
selection submission preserve authorization. -/
def profile_handoff_allowed : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Profile) (p : Program σ μ ε ρ)
    (config : X11.Backend.Config μ lim) (name data : ByteArray) (mode : Runtime.Mode μ) (now : Instant)
    (s : X11.Multi.State σ μ ε ρ lim) (out : X11.Multi.Output μ ε),
    startRestricted cfg p config name data mode now = .ok (s,out) →
      out.outputs = #[] ∧
      ∀ initial reports final, ProfileInitial s initial → Turns initial reports final →
        ActiveProfile cfg p mode final ∧ final.profile? = some cfg ∧
        (∀ a ∈ reports, AuthorizedReport cfg a) ∧
        ∀ i, ProfileAttempt cfg p mode final i

/-- SECONDARY SPEC
C-0. For any supplied fonts the restricted greeting produces the ordinary
12-byte X11 setup prefix with empty authorization and runs a first pump
under the host's pacing and sampling settings, before the server replies.
This witness does not assume a successful result from startup. -/
def hello_startup_witness : Prop :=
  ∀ (fonts : LayoutFonts .default) (paced latched : Bool),
    let cfg : X11.Backend.Config (Update Bool) .default :=
      {startup := {title := "",size := ⟨320,240⟩,xsettings := true,xkb := true},fonts}
    ∃ s out t next,
      startRestricted Hello.profile Hello.program cfg {} {} .ordinary 0 = .ok (s,out) ∧
      out.display.size = 12 ∧ out.outputs = #[] ∧
      X11.Multi.step (((s.share false).pace paced).latch latched) .pump = .ok (t,next) ∧
      t.profile? = some Hello.profile ∧ t.runtime = none ∧ next.readLimit > 0

/-- Exclude each clipboard request by constructor. Even supplying a fresh
activation ledger cannot turn one of these decisions into a transfer. -/
def NoClipboardDecision (r : Commands.Receipt μ ε) : Prop :=
  (∀ reply, r.request ≠ .clipboardRead reply) ∧
  (∀ ticket, r.request ≠ .fieldPaste ticket) ∧
  (∀ token text, r.request ≠ .privileged token (.clipboardWrite text)) ∧
  Clipboard.accepted r.request = false ∧
  ∀ limits ledger, Clipboard.request limits ledger r.request = .ok none

/-- Check the separate serialized slot as well as the backend's submission
guard. The latter refuses even a caller supplying an arbitrary receipt. -/
def NoClipboardState (s : X11.Multi.State σ μ ε ρ lim) : Prop :=
  (∀ rt, s.runtime = some rt → ∀ x ∈ rt.clipboard, NoClipboardDecision x.2) ∧
  ∀ wire rt o r w, s.submit wire rt o r ≠ .ok w

/-- Every accumulated report, including automatic decisions. -/
def NoClipboardBatch (b : Batch σ μ ε ρ lim) : Prop :=
  NoClipboardState b.1 ∧ ∀ a ∈ b.2.2.1, ∀ x ∈ a.records, NoClipboardDecision x.2

/-- Neither a successful submission nor a claim or read accepted for the
current slot. The latter includes a read that completes locally. -/
def NoClipboardEdge (e : Edge σ μ ε ρ lim) : Prop :=
  let s := e.1.1
  ¬ Submission e ∧
  (∀ wire rt o r w, ¬ SelectionCall s wire rt o r w) ∧
  ∀ wire rt o r w, s.session = some wire → s.runtime = some rt → rt.clipboard = some (o,r) →
    ¬ SelectionAccepted wire rt o r s.selectionTag (s.now-s.epoch) w

/-- PRIMARY SPEC
C-0, C-5. In every finite restricted run of Hello, no application report
or serialized slot requests a clipboard read, field paste or write. No
transport iteration submits a selection read or claim for the greeting,
including before a later failure in the same turn. Incoming selection
events and protocol replies can still occur on the display connection. -/
def hello_no_clipboard : Prop :=
  ∀ (lim : Limits) (config : X11.Backend.Config (Update Bool) lim) (name data : ByteArray)
    (mode : Runtime.Mode (Update Bool)) (now : Instant)
    (s : X11.Multi.State Bool (Update Bool) Empty Unit lim) (out : X11.Multi.Output (Update Bool) Empty),
    startRestricted Hello.profile Hello.program config name data mode now = .ok (s,out) →
      out.outputs = #[] ∧
      ∀ initial reports final, ProfileInitial s initial → Turns initial reports final →
        NoClipboardState final ∧
        (∀ a ∈ reports, ∀ x ∈ a.records, NoClipboardDecision x.2) ∧
        ∀ i,
          (∀ b, Before final i b → NoClipboardBatch b ∧
            ∀ r, iteration b = .ok r → NoClipboardBatch r.value ∧ NoClipboardEdge (b,r)) ∧
          ∀ xs t next, Trace final i xs t next →
            NoClipboardState t ∧
            (∀ a ∈ next.outputs, ∀ x ∈ a.records, NoClipboardDecision x.2) ∧
            ∀ e ∈ xs, NoClipboardEdge e

/-! ## The same for every restricted launch

`startProfile` is what `App.runRestricted` runs. Its `access` says who decides about the clipboard:
each transfer has its own grant (the default), or the profile decides about a class. The statements
above are about the second launch, those below about both. -/

open Windows.Restricted.Scoped (Access)

/-- The callbacks that a restricted launch with this access installs. -/
def Installed (access : Access μ) (cfg : Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (s : X11.Multi.State σ μ ε ρ lim) : Prop :=
  match access with
  | .classOnly => Configured s cfg p mode
  | .scoped config => ScopedSlot.Bound ⟨cfg,p,config,mode⟩ s

/-- The callbacks are those of the launch, and the command in the slot is of a granted class. -/
def ActiveLaunch (access : Access μ) (cfg : Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (s : X11.Multi.State σ μ ε ρ lim) : Prop :=
  Installed access cfg p mode s ∧ Authority.Slot cfg s

/-- The same at a point within a turn, with all reports up to this point. -/
def LaunchBatch (access : Access μ) (cfg : Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (b : Batch σ μ ε ρ lim) : Prop :=
  ActiveLaunch access cfg p mode b.1 ∧ ∀ a ∈ b.2.2.1, AuthorizedReport cfg a

/-- A transfer that starts in this iteration is the command in the slot, handed to the wire by the
submission function, and its class is granted. This does not ask which branch of the scheduler ran.
A scoped launch first notes the grant in its machine, which keeps the slot. -/
def TransferAllowed (cfg : Profile) (e : Edge σ μ ε ρ lim) : Prop :=
  let before := e.1.1
  let after := e.2.value.1
  before.awaiting = false → after.awaiting = true →
    ∃ wire rt m o r w cap, before.session = some wire ∧ before.runtime = some rt ∧
      rt.clipboard = some (o,r) ∧ m.clipboard = rt.clipboard ∧ before.submit wire m o r = .ok w ∧
      after.session = some w ∧ after.runtime = some m ∧
      Capability.receipt r = some cap ∧ cap ∈ cfg.policy.grants

/-- Every possible next input, also one that fails. The first part covers every point that a turn
reaches, before a later failure too. The second is about a turn that returns. -/
def LaunchAttempt (access : Access μ) (cfg : Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (s : X11.Multi.State σ μ ε ρ lim) (i : X11.Multi.Input μ ρ) : Prop :=
  (∀ b, Before s i b → LaunchBatch access cfg p mode b ∧
    ∀ r, iteration b = .ok r → LaunchBatch access cfg p mode r.value ∧ TransferAllowed cfg (b,r)) ∧
  match X11.Multi.step s i with
  | .error _ => ∀ xs t out, ¬ Trace s i xs t out
  | .ok (t,out) => ActiveLaunch access cfg p mode t ∧ (∀ a ∈ out.outputs, AuthorizedReport cfg a) ∧
      (∃ xs, Trace s i xs t out) ∧
      ∀ xs, Trace s i xs t out → ∀ e ∈ xs, LaunchBatch access cfg p mode e.1 ∧
        LaunchBatch access cfg p mode e.2.value ∧ TransferAllowed cfg e

/-- PRIMARY SPEC
C-0. `profile_handoff_allowed` for every restricted launch, with a grant for each transfer or with
the decision of the profile alone. The launch reports nothing. The host may set its switches, and
then any finite number of turns run.

* Every reported decision and every automatic output channel is permitted by the profile. Without a
  task grant the host gets no job and no cancellation.
* The program, the profile and the access never change, and the command in the slot is of a granted
  class.
* This holds at every point of every next turn, also in a turn that fails later. A transfer that
  starts there is the command in the slot, and its class is granted. -/
def launch_handoff_allowed : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Profile) (access : Access μ) (p : Program σ μ ε ρ)
    (config : X11.Backend.Config μ lim) (name data : ByteArray) (mode : Runtime.Mode μ) (now : Instant)
    (s : X11.Multi.State σ μ ε ρ lim) (out : X11.Multi.Output μ ε),
    startProfile cfg access p config name data mode now = .ok (s,out) →
      out.outputs = #[] ∧
      ∀ initial reports final, ProfileInitial s initial → Turns initial reports final →
        ActiveLaunch access cfg p mode final ∧ final.profile? = some cfg ∧
        (∀ a ∈ reports, AuthorizedReport cfg a) ∧
        ∀ i, LaunchAttempt access cfg p mode final i

/-- SECONDARY SPEC
C-0. The restricted greeting starts with every access: it sends the 12-byte setup of an anonymous
connection, and its first turn succeeds under every pacing setting of the host. So the statements
about its runs are not empty. -/
def hello_launch_witness : Prop :=
  ∀ (access : Access (Update Bool)) (fonts : LayoutFonts .default) (paced latched : Bool),
    let cfg : X11.Backend.Config (Update Bool) .default :=
      {startup := {title := "",size := ⟨320,240⟩,xsettings := true,xkb := true},fonts}
    ∃ s out t next,
      startProfile Hello.profile access Hello.program cfg {} {} .ordinary 0 = .ok (s,out) ∧
      out.display.size = 12 ∧ out.outputs = #[] ∧
      X11.Multi.step (((s.share false).pace paced).latch latched) .pump = .ok (t,next) ∧
      t.profile? = some Hello.profile ∧ t.runtime = none ∧ next.readLimit > 0

/-- PRIMARY SPEC
C-0, C-5. `hello_no_clipboard` for every restricted launch of Hello, so also for the default one, and
with one result more. In every finite run:

* no report and no slot has a request to read or write the clipboard or to paste into a field;
* the backend refuses to submit any command, and no iteration submits a read or a claim;
* no transfer is in progress at any point.

This holds at every point of every turn, also before a later failure. The display can still send
selection events, and the connection answers its protocol. -/
def hello_launch_no_clipboard : Prop :=
  ∀ (lim : Limits) (access : Access (Update Bool)) (config : X11.Backend.Config (Update Bool) lim)
    (name data : ByteArray) (mode : Runtime.Mode (Update Bool)) (now : Instant)
    (s : X11.Multi.State Bool (Update Bool) Empty Unit lim) (out : X11.Multi.Output (Update Bool) Empty),
    startProfile Hello.profile access Hello.program config name data mode now = .ok (s,out) →
      out.outputs = #[] ∧
      ∀ initial reports final, ProfileInitial s initial → Turns initial reports final →
        NoClipboardState final ∧ final.awaiting = false ∧
        (∀ a ∈ reports, ∀ x ∈ a.records, NoClipboardDecision x.2) ∧
        ∀ i,
          (∀ b, Before final i b → NoClipboardBatch b ∧ b.1.awaiting = false ∧
            ∀ r, iteration b = .ok r →
              NoClipboardBatch r.value ∧ r.value.1.awaiting = false ∧ NoClipboardEdge (b,r)) ∧
          ∀ xs t next, Trace final i xs t next →
            NoClipboardState t ∧ t.awaiting = false ∧
            (∀ a ∈ next.outputs, ∀ x ∈ a.records, NoClipboardDecision x.2) ∧
            ∀ e ∈ xs, NoClipboardEdge e

end LeanGtk.Spec
