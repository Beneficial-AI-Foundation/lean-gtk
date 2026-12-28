import LeanGtk.App.Windows

/-! # Application request classes (Plan.md §4.11 C-0, C-2, C-5, review/PLAN.md §1a)

Classify before dispatch. A class grant never replaces a token, owner, transfer
or platform check. The output inventories distinguish requests from other
channels present in a batch. They neither count native operations nor decide
whether a driver performed one. Incoming data and platform setup need separate
checks, including data offered by a drag source on the display connection.
-/

namespace LeanGtk

/-- Classes an application profile may request from the runtime or host. -/
inductive Capability where
  | appEffect
  | task
  | scheduling
  | display
  | clipboardRead
  | clipboardWrite
  | fieldPaste
  | openURI
  | notification
  | dialog
  | dragDrop
  | announcement
  | shutdown
  deriving DecidableEq, Repr

namespace Capability

variable {μ ε : Type}

/-- Authority required at the producer, including commands delayed by backpressure. -/
def command : Cmd μ ε → Capability
  | .app _ => .appEffect
  | .task _ => .task
  | .after _ _ => .scheduling
  | .clipboardRead _ => .clipboardRead
  | .clipboardWrite _ _ => .clipboardWrite
  | .openURI _ _ => .openURI
  | .notify _ _ | .removeNotification _ _ => .notification
  | .openDialog _ _ => .dialog
  | .startDrag _ _ => .dragDrop
  | .focus _ | .scrollTo _ _ _ => .display
  | .announce _ => .announcement
  | .closeWindow | .quit => .shutdown

/-- The operation covered by a token still needs its own policy grant. -/
def privileged : Privileged → Capability
  | .clipboardWrite _ => .clipboardWrite
  | .openURI _ => .openURI
  | .notify _ | .removeNotification _ => .notification
  | .openDialog _ => .dialog
  | .startDrag _ => .dragDrop

/-- Authority required by the recorded decision. A denial has no operation
to submit. Its diagnostic can still be observable. -/
def request : Commands.Request μ ε → Option Capability
  | .app _ _ => some .appEffect
  | .task _ _ => some .task
  | .scheduled _ => some .scheduling
  | .privileged _ op => some (privileged op)
  | .clipboardRead _ => some .clipboardRead
  | .fieldPaste _ => some .fieldPaste
  | .focus _ | .scrollTo _ => some .display
  | .announce _ => some .announcement
  | .closeWindow | .quit => some .shutdown
  | .denied _ => none

/-- Classify the actual decision even when the receipt's command is a
placeholder, as in `Commands.Receipt.paste`. -/
def receipt : Commands.Receipt μ ε → Option Capability
  | ⟨_, op⟩ => request op

/-- The host's fixed list of permitted classes. Omission denies access. -/
structure Policy where
  grants : List Capability := []

/-- A refusal carries only the class, never a request payload or callback. -/
def Policy.check (policy : Policy) (c : Capability) : Except Capability Unit :=
  if c ∈ policy.grants then .ok () else .error c

/-- Classify the separate window clipboard slot. Preserve both the generation
and a denied decision if supplied, without inferring submission from occupancy. -/
def slot (pending : Option (WindowRoster.Owner × Commands.Receipt μ ε)) :
    Option (WindowRoster.Owner × Option Capability) :=
  pending.map fun (owner, r) => (owner, receipt r)

/-- One decision per receipt, in order, and separate retry and batch channels.
The latter describe presence only. In particular the task and effect arrays
can carry the same work as a receipt. Messages, input events and diagnostics
are observations rather than instructions to perform a new operation. -/
structure Inventory (owner : Type) where
  decisions : List (owner × Option Capability)
  deferred : List Capability
  channels : List Capability

private def channel (present : Bool) (c : Capability) : List Capability :=
  if present then [c] else []

/-- Classify single-window output including the task and effect arrays even
when their contents differ from the receipts. Pattern arity tracks all fields. -/
def host : HostOutput μ ε → Inventory Unit
  | ⟨bytes, ops, effects, tasks, cancel, records, retryCommands, retry, _events,
      _processed, _errors, blocked, published, frame, wake, exit, _refused, pointer⟩ =>
    { decisions := records.map fun r => ((), receipt r)
      deferred := retryCommands.map command
      channels :=
        channel (!bytes.isEmpty || !ops.isEmpty || published || pointer.isSome) .display ++
        channel (!effects.isEmpty) .appEffect ++
        channel (!tasks.isEmpty || !cancel.isEmpty) .task ++
        channel (!retry.isEmpty || !blocked.isEmpty || frame || wake.isSome) .scheduling ++
        channel exit.isSome .shutdown }

/-- Classify the shared-model output. Task and effect requests are projections
of the ordered receipts. Waiting commands and the serialized clipboard slot
live on the machine, outside this output. -/
def windows : Windows.Output μ ε → Inventory WindowRoster.Owner
  | ⟨_processed, _events, records, cancel, removed, added, frames, _errors,
      ⟨frame, wake⟩, exit, _refused, pointers⟩ =>
    { decisions := records.toList.map fun (owner, r) => (owner, receipt r)
      deferred := []
      channels :=
        channel (!frames.isEmpty || !added.isEmpty || !removed.isEmpty || !pointers.isEmpty) .display ++
        channel (!cancel.isEmpty) .task ++
        channel (frame || wake.isSome) .scheduling ++
        channel exit.isSome .shutdown }

end Capability
end LeanGtk
