import LeanGtk.App.Commands
import LeanGtk.Backend.Portal.OpenUri
import LeanGtk.Backend.Portal.Notify
import LeanGtk.Backend.Portal.FileChooser

/-! # Activation-checked portal requests (Plan.md §4.9, §4.10, §4.11 C-1)

The host supplies the current ledger of the originating window and the
resolved desktop peer. The receipt may have waited in a queue. Check its
original command again, including the exact token and payload. A prepared
request is data, never a replacement for checking activation at dispatch.
A file dialog goes through the same check; only the call that shows it is a
prepared request, not the question for the version that may come before it.
-/

namespace LeanGtk.Portal.Commands

variable {μ ε : Type}

/-- Host-controlled connection details. OpenURI and file dialogs also need the
authenticated caller name, a fresh unpredictable handle token and an optional
parent XID. `version` is what the portal said about its file chooser, or 0. -/
structure Peer where
  owner : String
  caller : String := ""
  handleToken : String := ""
  parent : String := ""
  version : UInt32 := 0

/-- Retain the response match and predicted handle for OpenURI and dialogs. Notification
changes only require the method call and its eventual acknowledgement. -/
inductive Payload where
  | uri (request : OpenUri.Request)
  | notification (call : DBus.Client.Call)
  | dialog (request : FileChooser.Request)

/-- Preserve the authority and exact operation for a later dispatch check.
Only a successful preparation can construct this record. -/
structure Prepared where
  private mk ::
  token : UserActivation
  operation : Privileged
  payload : Payload

/-- Classify portal decisions without treating unrelated privileged
operations or the accessibility announcement command as desktop calls. -/
def handles : LeanGtk.Commands.Request μ ε → Bool
  | .privileged _ (.openURI _)
  | .privileged _ (.notify _)
  | .privileged _ (.removeNotification _)
  | .privileged _ (.openDialog _) => true
  | _ => false

/-- Translate every application urgency level explicitly. -/
def priority : NotificationPriority → Notify.Priority
  | .low => .low
  | .normal => .normal
  | .high => .high
  | .urgent => .urgent

private def build (lim : Limits) (peer : Peer) : Privileged → Result Payload
  | .openURI uri =>
    Payload.uri <$> OpenUri.prepare lim peer.owner peer.caller peer.handleToken uri peer.parent
  | .notify n =>
    Payload.notification <$> Notify.add lim peer.owner n.id n.title n.body (priority n.priority)
  | .removeNotification id => Payload.notification <$> Notify.remove lim peer.owner id
  | .openDialog d => Payload.dialog <$>
      FileChooser.prepare lim peer.owner peer.caller peer.handleToken d peer.parent peer.version
  | _ => .error (.unsupported "not a portal command")

/-- Check the runtime decision and re-execute the original command with
the current ledger before constructing any D-Bus call. Reject unrelated
commands and inconsistent receipts, even if both tokens are still live. -/
def prepare (lim : Limits) (ledger : Activation.State) (peer : Peer)
    (receipt : LeanGtk.Commands.Receipt μ ε) : Result Prepared :=
  match receipt.request with
  | .privileged token operation =>
    match receipt.command.execute lim ledger with
    | .ok (.privileged t op) =>
      if t = token ∧ op = operation then
        match build lim peer operation with
        | .ok payload => .ok ⟨token,operation,payload⟩
        | .error err => .error err
      else .error Cmd.denied
    | _ => .error Cmd.denied
  | _ => .error Cmd.denied

/-- Exact correspondence to a validated web link, addition, withdrawal or file dialog
for the host-selected portal peer. All other operations are excluded. -/
def Prepared.Matches (lim : Limits) (peer : Peer) (r : Prepared) : Prop :=
  match r.operation,r.payload with
  | .openURI uri,.uri req =>
    OpenUri.prepare lim peer.owner peer.caller peer.handleToken uri peer.parent = .ok req
  | .notify n,.notification call =>
    Notify.add lim peer.owner n.id n.title n.body (priority n.priority) = .ok call
  | .removeNotification id,.notification call => Notify.remove lim peer.owner id = .ok call
  | .openDialog d,.dialog req =>
    FileChooser.prepare lim peer.owner peer.caller peer.handleToken d peer.parent peer.version = .ok req
  | _,_ => False

/-- Successful preparation agrees with both halves of the receipt and
preserves the payload of the verified portal constructor. -/
theorem prepare_ok (lim : Limits) (ledger : Activation.State) (peer : Peer)
    (receipt : LeanGtk.Commands.Receipt μ ε) (r : Prepared)
    (ok : prepare lim ledger peer receipt = .ok r) :
    receipt.request = .privileged r.token r.operation ∧
    receipt.command.execute lim ledger = .ok (.privileged r.token r.operation) ∧
    r.Matches lim peer := by
  unfold prepare at ok
  split at ok <;> try contradiction
  rename_i token operation hr
  split at ok <;> try contradiction
  rename_i t op hc
  split at ok <;> try contradiction
  rename_i same
  obtain ⟨rfl,rfl⟩ := same
  split at ok <;> try contradiction
  rename_i payload hb
  cases ok
  refine ⟨hr,hc,?_⟩
  cases op <;> simp only [build,Functor.map,Except.map] at hb <;> try contradiction
  all_goals
    split at hb <;> try contradiction
    cases hb
    assumption

end LeanGtk.Portal.Commands
