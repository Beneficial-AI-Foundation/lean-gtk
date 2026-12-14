import LeanGtk.App.Windows
import LeanGtk.Backend.X11.Xdnd

/-!
# Routing XDND transfers into the shared model (Plan.md §4.10, §4.11 C-4)

Keep one receiver per live X11 window. Supply the current slot address, a
monotone nanosecond sample and a correlated input on every transition.
Use repair on presentation and at the conversion deadline. Commit the
receiver and machine together before sending the reply. Drain a busy
machine with Windows.resume before feeding the next input. Retire the
receiver, wire queries and requestors when its window goes away.

The history witness is erased. The receiver retains no payload or callback.
Only a completed selection can enqueue a message. No input event is forged.
-/

namespace LeanGtk.X11.XdndRoute
open Xdnd

variable {σ μ ε ρ : Type} {lim : Limits}

/-- An address-bound receiver reachable from the empty protocol state. -/
structure Receiver (μ : Type) (lim : Limits) where
  private mk ::
  address : Address
  state : Xdnd.State
  now : Nat
  private reachable : ∃ past, Trace μ lim past state

/-- Start once per newly mapped lifetime. Keep the returned receiver across resets. -/
def start (address : Address) : Receiver μ lim :=
  ⟨address,{},0,[],.empty⟩

/-- A pending conversion has a single absolute wakeup. -/
def Receiver.deadline (r : Receiver μ lim) : Option Nat :=
  match r.state.phase with
  | .waiting request => some request.expires
  | _ => none

/-- Fetch the current presentation. An old receiver cannot follow a reused XID
or a reopened top-level with the same application key. -/
def Receiver.context (r : Receiver μ lim) (m : Windows.Machine σ μ ε ρ lim)
    (current : Address) (now : Nat) : Option (Context μ lim) := do
  guard (current == r.address)
  let targets ← m.fileTargets current.owner
  return ⟨current,targets.tree,targets.accepts,max r.now now,lim.activationWindow⟩

/-- Every delivery of this receiver consumes a validated conversion and
has an explicit earlier release over the same accepting node and point. -/
theorem Receiver.completed (r : Receiver μ lim) (c : Context μ lim) (e : Xdnd.Input)
    (d : FileDrop.Drop lim) (h : (Xdnd.step c r.state e).delivery = some d) :
    ∃ past ticket prior before event, Trace μ lim past r.state ∧
      Delivered c r.state e d ticket ∧ (prior,before,event) ∈ past ∧
      Started prior before event ticket ∧
      (Xdnd.step prior before event).reply = .convert ticket := by
  obtain ⟨past,trace⟩ := r.reachable
  obtain ⟨ticket,done⟩ := Xdnd.completed c r.state e d h
  obtain ⟨prior,before,event,mem,start,reply⟩ := trace.pending ticket done.1
  exact ⟨past,ticket,prior,before,event,trace,done,mem,start,reply⟩

/-- Atomically advance negotiation and schedule at most one file callback.
A busy machine must drain before retry. Discard stale addresses at the wire
boundary. Neither case consumes the input here. -/
def Receiver.step (r : Receiver μ lim) (m : Windows.Machine σ μ ε ρ lim)
    (current : Address) (now : Nat) (e : Xdnd.Input) :
    Result (Receiver μ lim × Windows.Machine σ μ ε ρ lim × Reply) := do
  if m.busy then throw (.invalidArgument "resume the pending window input first")
  let some c := r.context m current now | throw (.notFound "file drop presentation")
  let out := Xdnd.step c r.state e
  let next : Receiver μ lim := ⟨r.address,out.state,c.now,by
    obtain ⟨_,trace⟩ := r.reachable
    exact ⟨_,.step c e trace⟩⟩
  let some d := out.delivery | return (next,m,out.reply)
  let some queued := m.fileDrop current.owner d | throw (.notFound "file drop handler")
  return (next,queued,out.reply)

end LeanGtk.X11.XdndRoute
