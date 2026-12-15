import LeanGtk.Backend.X11.Loop
import LeanGtk.Backend.Portal.Dispatch

/-! # Explicit portal service for the shared X11 loop (Plan.md §4.9–11, C-1)

The pump owns the only connection. No other callbacks can append calls to
a protected write. Capture only corresponding portal records and retain the
original command for the independent checks at preparation and first byte.
-/
namespace LeanGtk.Driver.Loop
open DBus Portal.Dispatch
variable {σ μ ε : Type}

private def capture (r : Commands.Receipt μ ε) : Option Nat := do
  let .privileged t op := r.request | none
  match r.command,op with
  | .openURI a x,.openURI y =>
    guard (a == t && x == y)
    return x.utf8ByteSize
  | .notify a x,.notify y =>
    guard (a == t && x == y)
    return x.id.utf8ByteSize + x.title.utf8ByteSize + x.body.utf8ByteSize
  | .removeNotification a x,.removeNotification y =>
    guard (a == t && x == y)
    return x.utf8ByteSize
  | _,_ => none

private def notice (complete : Completion → Option μ) (c : Completion) : Option (Notice μ) :=
  let owner := match c with | .denied o | .notified o | .opened o _ => o
  (complete c).map (.message owner)

private def route (complete : Completion → Option μ) (d : Decision μ ε .default) :
    Pump.Decision (Portal.Dispatch.State μ ε .default) (Notice μ) :=
  {d with messages := d.messages.filterMap (notice complete)}

private def request (u : Update σ μ ε) : Result (Input σ μ ε .default) := do
  let some source := u.source | return .check u.windows u.now
  if source.2.request matches .privileged _ (.openURI _) then
    if u.entropy.size != 16 then throw (.protocol "OpenURI" "missing handle entropy")
    let token := u.entropy.data.foldl (fun s b => s ++ "_" ++ toString b.toNat) "lgtk"
    return .submit u.windows u.now source token
  return .submit u.windows u.now source

/-- Dedicated grant for OpenURI and notification commands. A completion
handler chooses the message, never the recipient window generation. -/
def portals (σ μ ε : Type) (address : Address) (complete : Completion → Option μ) :
    Grant σ μ ε :=
  let cfg := config σ μ ε .default address
  { Model := Portal.Dispatch.State μ ε .default
    config := {
      address,initial := cfg.initial,issued := cfg.issued
      startup := fun s caller => route complete <$> cfg.startup s caller
      receive := fun s e => route complete <$> cfg.receive s e
      application := fun s u => do route complete <$> cfg.application s (← request u)
      disconnected := fun s => (cfg.disconnected s).filterMap (notice complete) }
    hooks := {
      capture
      needsToken := fun r => r.request matches .privileged _ (.openURI _)
      canStart := (·.canStart)
      needsCheck := (·.needsCheck)
      protectedWrite := (·.callPending)
      permit := fun s w t => s.firstByte w t
      rejected := fun o => notice complete (.denied o) } }

end LeanGtk.Driver.Loop
