import LeanGtk.App.Authentication
import LeanGtk.Backend.DBus.Wire.Signature

/-! # Why a request was unavailable, for the host (Plan.md §4.11 C-1, C-5; docs/authentication.md)

The program gets `Outcome.unavailable` and no more, so it cannot learn from it how the machine is set up. The host may
want to say in a log or a dialog of its own what is missing. A `Reason` is for it. `Door.reply`, the way to the
program, takes no `Reason`.

The only text of another process in it is an `ErrorName`: at most 255 bytes, of the form of a D-Bus error name. The message
beside it, which can say anything, is dropped. -/

namespace LeanGtk.Authentication

/-- Why there is no service to ask. The first cause stays until it is repaired. -/
inductive Trouble where
  /-- Not known yet: the window has just opened, or a new connection is being made. -/
  | starting
  /-- The session bus could not be asked who the compositor is, or did not answer in time. -/
  | session
  /-- The session bus answered, and the compositor of the window is not GNOME Shell, or nothing shows that it is. -/
  | compositor
  /-- The system bus could not be opened, or did not accept us. -/
  | bus
  /-- The connection to the system bus has ended. It is not made again. -/
  | lost
  /-- Nobody has the name of polkit on the system bus. -/
  | noPolkit
  deriving DecidableEq, Repr

/-- The name of an error on the bus, as another process gave it. -/
structure ErrorName where
  text : String
  formed : DBus.Wire.validErrorName text = true
  short : text.utf8ByteSize ≤ 255
  deriving Repr

/-- Check a name. -/
def ErrorName.of? (text : String) : Option ErrorName :=
  if formed : DBus.Wire.validErrorName text = true then
    if short : text.utf8ByteSize ≤ 255 then some ⟨text,formed,short⟩ else none
  else none

instance : DecidableEq ErrorName := fun a b =>
  if h : a.text = b.text then .isTrue (by cases a; cases b; cases h; rfl)
  else .isFalse fun e => h (by rw [e])

/-- Why a request got `unavailable`. For the host only. -/
inductive Reason where
  /-- Nothing was asked, because no service is there. -/
  | service (why : Trouble)
  /-- Nothing was asked, because the protocol does not permit this request. Never `noService`. -/
  | request (why : Refusal)
  /-- polkit said yes without asking anybody: a rule, a `_keep` action, or user 0. -/
  | alreadyAuthorized
  /-- The user could be asked, but there is no agent that does it. -/
  | noAgent
  /-- polkit answered with an error. For `org.freedesktop.PolicyKit1.Error.Failed` the action is probably not
  installed. `none` if the name is not a proper one. -/
  | error (name : Option ErrorName)
  /-- The bus did not deliver the question or the answer. -/
  | undelivered (name : Option ErrorName)
  /-- The answer has another form, or contradicts itself. -/
  | malformed
  /-- polkit ended, or another process took its name, while the request was open. -/
  | interrupted
  /-- The connection to the system bus ended while the request was open. -/
  | disconnected
  deriving DecidableEq, Repr

/-- A short word for a log. -/
def Reason.word : Reason → String
  | .service .starting => "service: starting"
  | .service .session => "service: no session bus"
  | .service .compositor => "service: other compositor"
  | .service .bus => "service: no system bus"
  | .service .lost => "service: system bus lost"
  | .service .noPolkit => "service: no polkit"
  | .request .ownerGone => "request: window closed"
  | .request .busy => "request: another one is open"
  | .request .purpose => "request: purpose not listed"
  | .request .noService => "request: no service"
  | .request .noPress => "request: no press"
  | .request .pressSpent => "request: press used"
  | .request .tooLarge => "request: too large"
  | .alreadyAuthorized => "already authorized"
  | .noAgent => "no agent"
  | .error name => "error " ++ (name.map (·.text)).getD "without a name"
  | .undelivered name => "undelivered " ++ (name.map (·.text)).getD "without a name"
  | .malformed => "malformed"
  | .interrupted => "interrupted"
  | .disconnected => "disconnected"

/-- An outcome, and for the host why it is `unavailable`. -/
structure Report where
  notice : Notice
  why : Option Reason
  deriving DecidableEq, Repr

end LeanGtk.Authentication
