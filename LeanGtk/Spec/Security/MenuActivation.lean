import LeanGtk.App.Cmd
import LeanGtk.Backend.Mac.Service

/-! # User activation from the system menu (Plan.md §4.11 C-1, docs/requests-plan.md §5.8)

AppKit follows an open menu itself, so the runtime sees a record of the choice and no input event.
These statements say when such a record counts as an action of the user. They begin at the bytes from
the shim: that the shim names the true cause is outside them, and so is the driver's loop. -/

namespace LeanGtk.Spec
open Activation

/-- PRIMARY SPEC
C-1. A choice in the system menu that a mouse or key event caused changes the ledger exactly as any
genuine input event at that moment does, with the same token. The token has the next serial number, is
recorded with the runtime's own time, and is accepted. So the deadline is that of a key. A choice with
another cause leaves the ledger unchanged and gives no token. -/
def menu_activation_mint : Prop :=
  ∀ (s : State) (lim : Limits) (cause : Cause),
    (cause = .mouse ∨ cause = .key →
      (∀ e, genuine e = true → s.choose cause = s.observe e) ∧
      (s.choose cause).1.issued = s.issued + 1 ∧
      ∃ token, (s.choose cause).2 = some token ∧ token.serial = s.issued ∧
        (s.choose cause).1.Recorded token s.now ∧ (s.choose cause).1.accepts lim token = true) ∧
    (cause ≠ .mouse → cause ≠ .key → s.choose cause = (s,none))

/-- PRIMARY SPEC
C-1, H-7. What a menu choice does with the installed menu. If the revision is not the installed one, or
`lookup` finds no row to choose for the tag, there is no message and no token. If the command has no `activated`, or
neither the mouse nor a key caused the choice, its ordinary message is sent and the ledger stays as it
is. Only in the remaining case is a token issued, and `activated` gets this token. -/
def menu_choice : Prop :=
  ∀ (μ : Type) (lim : Limits) (s : Mac.Menu.Snapshot μ lim) (ledger : State) (revision : UInt64)
    (tag : UInt32) (cause : Cause),
    let out := s.choose ledger revision tag cause
    (revision ≠ s.revision → s.lookup revision tag = none) ∧
    (s.lookup revision tag = none → out = none) ∧
    ∀ message activated, s.target revision tag = some (message,activated) →
      s.lookup revision tag = some message ∧
      (activated = none ∨ cause = .other → out = some (ledger,message)) ∧
      ∀ f, activated = some f → cause ≠ .other →
        ∃ token, (ledger.choose cause).2 = some token ∧
          out = some ((ledger.choose cause).1,f token)

/-- PRIMARY SPEC
C-1, B-6. A record from the shim is read as a menu choice only if it is, byte for byte, the record for
that revision, tag and cause. A cause that is not 0, 1 or 2 is therefore refused, and so is a record
with anything in a field that is not used. -/
def menu_record : Prop :=
  ∀ (lim : Limits) (b : ByteArray) (revision : UInt64) (tag : UInt32) (cause : Cause),
    Mac.Service.decode lim b = .ok (.menu revision tag (cause := cause)) →
    b = Mac.Service.menuRecord revision tag cause ∧ revision ≠ 0 ∧ tag ≠ 0

/-- PRIMARY SPEC
C-1 over histories with a system menu. After any clock readings, input events and menu choices, a
guarded command is carried out only if an earlier genuine input event, or an earlier menu choice that
the mouse or a key caused, issued its token within the activation window. Every earlier clock reading
is at most the time of execution. -/
def menu_activation_trace : Prop :=
  ∀ (μ ε : Type) (lim : Limits) (all : List Happening) (cmd : Cmd μ ε) token op,
    cmd.execute lim (State.history lim all) = .ok (.privileged token op) →
    cmd = Cmd.guarded token op ∧
    (∀ t, Happening.clock t ∈ all → t ≤ (State.history lim all).now) ∧
    ∃ before action later, all = before ++ action :: later ∧
      ((∃ e, action = .input e ∧ genuine e = true ∧
          ((State.history lim before).observe e).2 = some token) ∨
       (∃ cause, action = .choice cause ∧ (cause = .mouse ∨ cause = .key) ∧
          ((State.history lim before).choose cause).2 = some token)) ∧
      (State.history lim before).now ≤ (State.history lim all).now ∧
      (State.history lim all).now ≤ (State.history lim before).now + lim.activationWindow

end LeanGtk.Spec
