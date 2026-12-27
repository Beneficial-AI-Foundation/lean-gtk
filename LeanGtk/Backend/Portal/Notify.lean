import LeanGtk.Backend.DBus.Session

/-! # Notification portal payloads (Plan.md §4.9, §4.10)

[Notification](https://flatpak.github.io/xdg-desktop-portal/docs/doc-org.freedesktop.portal.Notification.html).
A plain-text subset, with no markup, actions, attachments, file descriptors
or activation. The host supplies the resolved owner of the desktop portal,
checks execution policy and retains the serial until the session responds.
-/

namespace LeanGtk.Portal.Notify
open DBus DBus.Wire

/-- Standard priorities, defaulting to normal when constructing a call. -/
inductive Priority where
  | low | normal | high | urgent
  deriving DecidableEq, Repr

private def priorityName : Priority → String
  | .low => "low"
  | .normal => "normal"
  | .high => "high"
  | .urgent => "urgent"

private def text (key s : String) : Atom × Value :=
  (.string key,.variant "s" (.atom (.string s)))

private def clean (s : String) (multiline := false) : Bool :=
  s.toList.all fun c => (c.toNat ≥ 32 && (c.toNat < 127 || c.toNat ≥ 160)) ||
    (multiline && (c == '\n' || c == '\t'))

private def base (lim : Limits) (owner id : String) : Result Client.Call := do
  lim.check .displayReply id.utf8ByteSize
  if !validUniqueName owner || id.isEmpty || id.utf8ByteSize > 255 || !clean id then
    throw (.invalidArgument "invalid notification peer or identifier")
  return {destination := owner,path := "/org/freedesktop/portal/desktop",
          interface := some "org.freedesktop.portal.Notification",
          member := "RemoveNotification",signature := "s",body := [.atom (.string id)]}

/-- Add or replace a notification. Require a title of 1–1024 bytes.
Allow up to 16 KiB of body text including line feeds and tabs. -/
def add (lim : Limits) (owner id title : String) (body := "") (priority := Priority.normal) :
    Result Client.Call := do
  let call ← base lim owner id
  let size := title.utf8ByteSize + body.utf8ByteSize
  lim.check .paragraphBytes size
  lim.check .displayReply (size + id.utf8ByteSize)
  if title.isEmpty || title.utf8ByteSize > 1024 || body.utf8ByteSize > 16384 ||
      !clean title || !clean body true then throw (.invalidArgument "invalid notification text")
  let fields := [text "title" title,text "body" body,text "priority" (priorityName priority)]
  return {call with member := "AddNotification",signature := "sa{sv}",
                    body := call.body ++ [.dict fields]}

/-- Withdraw by the same nonempty, at most 255-byte application identifier. -/
def remove (lim : Limits) (owner id : String) : Result Client.Call := base lim owner id

private theorem base_interface {lim : Limits} {owner id : String} {c : Client.Call}
    (ok : base lim owner id = .ok c) : c.interface = some "org.freedesktop.portal.Notification" := by
  simp only [base,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | (cases ok; done) | (cases Except.ok.inj ok; rfl)

/-- A notification is never a call to another interface of the portal. -/
theorem add_interface {lim : Limits} {owner id title body : String} {priority : Priority} {c : Client.Call}
    (ok : add lim owner id title body priority = .ok c) :
    c.interface = some "org.freedesktop.portal.Notification" := by
  simp only [add,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | (cases ok; done) | (cases Except.ok.inj ok; have := base_interface ‹base lim owner id = _›; exact this)

/-- Nor is the withdrawal of one. -/
theorem remove_interface {lim : Limits} {owner id : String} {c : Client.Call}
    (ok : remove lim owner id = .ok c) :
    c.interface = some "org.freedesktop.portal.Notification" := base_interface ok

private def invalid : Error := .protocol "Notification" "unmatched or malformed method return"

/-- Both methods return an empty body. An acknowledgement does not imply
that the user saw the message or activated anything. -/
def acknowledge (owner : String) (serial : UInt32) (event : Session.Event) : Result Unit := do
  let .returned id m := event | throw invalid
  let some (.atom (.uint32 reply)) := Message.lookup m.fields 5 | throw invalid
  if !validUniqueName owner || serial == 0 || serial != id || serial != reply || m.kind != 2 ||
      Export.text m 7 != some owner || (Export.text m 8).getD "" != "" || !m.body.isEmpty then
    throw invalid

end LeanGtk.Portal.Notify
