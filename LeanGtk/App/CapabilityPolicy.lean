import LeanGtk.App.Cmd

/-! # Command capability policy (Plan.md §4.11 C-0, C-2, C-5, review/PLAN.md §1a–b)

The command classifier sits below the window runtime so it is available before
the first possible issue of a command. Decision and output inventories live in
`App/Capabilities`.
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

/-- The host's fixed list of permitted classes. Omission denies access. -/
structure Policy where
  grants : List Capability := []

/-- A refusal carries only the class, never a request payload or callback. -/
def Policy.check (policy : Policy) (c : Capability) : Except Capability Unit :=
  if c ∈ policy.grants then .ok () else .error c

end Capability
end LeanGtk
