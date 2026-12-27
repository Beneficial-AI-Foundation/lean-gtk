import LeanGtk.Backend.X11.Loop
import LeanGtk.Backend.Portal.Dispatch

/-! # Explicit portal service for the shared X11 loop (Plan.md §4.9–11, C-1)

The pump owns the only connection. No other callbacks can append calls to
a protected write. Capture only corresponding portal records and retain the
original command for the independent checks at preparation and first byte.

A file dialog is taken here too. Its answer is always a `Completion.dialog`, also if the connection is
lost before or after the command: the program must learn that no dialog comes. A dialog that fails is
counted in `Stats.refused`, unless the connection was lost, which `Stats.busError` tells; a request that
comes after that is counted again. The parent of a dialog is the X11 window that asked for it.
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
  | .openDialog a x,.openDialog y =>
    guard (a == t && x == y)
    return x.types.foldl (fun n t => n + t.utf8ByteSize) x.title.utf8ByteSize
  | _,_ => none

private def handled (r : Commands.Receipt μ ε) : Bool :=
  r.request matches .privileged _ (.openURI _) | .privileged _ (.openDialog _)

private def notice (complete : Completion → Option μ) (c : Completion) : Option (Notice μ) :=
  (complete c).map (.message c.owner)

private def unserved (complete : Completion → Option μ) (item : WindowRoster.Owner × Commands.Receipt μ ε) :
    Option (Notice μ) := do
  guard !(asked item.1 item.2).isEmpty
  notice complete (ended item.1 item.2 (some (.protocol "D-Bus" "no connection to the portal")))

private def route (complete : Completion → Option μ) (d : Decision μ ε .default) :
    Pump.Decision (Portal.Dispatch.State μ ε .default) (Notice μ) :=
  {d with messages := d.messages.filterMap (notice complete)}

private def request (u : Update σ μ ε) : Result (Input σ μ ε .default) := do
  let some source := u.source | return .check u.windows u.now
  if handled source.2 then
    if u.entropy.size != 16 then throw (.protocol "OpenURI" "missing handle entropy")
    let token := u.entropy.data.foldl (fun s b => s ++ "_" ++ toString b.toNat) "lgtk"
    let parent := if (asked source.1 source.2).isEmpty then "" else Portal.FileChooser.parentWindow u.window
    return .submit u.windows u.now source token parent
  return .submit u.windows u.now source

/-- Dedicated grant for OpenURI, notification and file dialog commands. A completion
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
      disconnected := fun s => (cfg.disconnected s).filterMap (notice complete)
      farewell := cfg.farewell }
    hooks := {
      capture
      needsToken := handled
      canStart := (·.canStart)
      needsCheck := (·.needsCheck)
      protectedWrite := (·.callPending)
      permit := fun s w t => s.firstByte w t
      rejected := fun o => notice complete (.denied o)
      unserved := unserved complete
      refused := fun s => (s.refused,s.refusal) } }

/-- A dialog that the service never got fails, for proofs outside this file. -/
theorem portals_unserved (address : Address) (complete : Completion → Option μ)
    (item : WindowRoster.Owner × Commands.Receipt μ ε) (owner : WindowRoster.Owner) (d : DialogRequest)
    (h : (owner,d) ∈ asked item.1 item.2) :
    ∃ reason, (portals σ μ ε address complete).hooks.unserved item =
      (complete (.dialog owner (.failed d reason))).map (.message owner) := by
  refine ⟨.protocol "D-Bus" "no connection to the portal",?_⟩
  obtain ⟨o,command,request⟩ := item
  unfold asked at h
  split at h
  · rename_i request
    simp only [List.mem_singleton,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    simp only at request
    subst request
    rfl
  · simp at h

/-- What the model says on a lost connection reaches the queue of notices. -/
theorem portals_disconnected (address : Address) (complete : Completion → Option μ)
    (s : Portal.Dispatch.State μ ε .default) :
    (portals σ μ ε address complete).config.disconnected s =
      s.disconnected.filterMap fun c => (complete c).map (.message c.owner) := rfl

/-- The service takes every accepted dialog. -/
theorem portals_capture (address : Address) (complete : Completion → Option μ) (token : UserActivation)
    (d : DialogRequest) :
    ((portals σ μ ε address complete).hooks.capture
      ⟨.openDialog token d,.privileged token (.openDialog d)⟩).isSome = true := by
  simp [portals,capture,guard]

end LeanGtk.Driver.Loop
