import LeanGtk.Backend.Interface

/-! # Closed host footprint (Plan.md §3.3–§3.4, §4.11 C-0)

The type-level boundary is separate from the capability guard on executable
code. Native steps return pixels, never wire bytes. Only a display backend
can fill the outer wire channel. Retry suffixes are inert input for a later
step, distinct from requests accepted in this step.
-/

namespace LeanGtk.Spec

open LeanGtk.Runtime

/-- The effective output can be reconstructed completely from pixels,
accepted receipts, cancellations, continuations, diagnostics and scheduling.
The refused commands are named by diagnostics that are in the error list too. The shape of the mouse
pointer is one of thirteen names that the system draws.
The load of the new commands is two numbers for the host itself. Whether the view was withdrawn is one bit.
Use the constructor explicitly so adding a channel requires review. -/
def NativeFootprint {μ ε : Type} (o : HostOutput μ ε) : Prop :=
  o = HostOutput.mk .empty o.present
    (o.records.filterMap fun r => Commands.effect? r.request).toArray
    (o.records.filterMap fun r => Commands.task? r.request).toArray
    o.cancelTasks o.records o.retryCommands o.retry o.events o.processed o.errors
    o.blockedSlots o.published o.withdrawn o.frame o.wakeAt o.exit o.refused o.pointer o.added ∧
  o.refused.Sublist o.errors

/-- PRIMARY SPEC
C-0. Startup and every native runtime step, ordinary or local, have only the
enumerated output channels. There are no wire bytes. Task and application
effect arrays are exactly the ordered projections of the receipt stream. -/
def host_footprint : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Mode μ) (p : Program σ μ ε ρ),
    (∀ cfg : Config μ lim, NativeFootprint (startWith mode p cfg).2) ∧
    ∀ (s : State σ μ lim) input commands,
      NativeFootprint (stepWith mode p s input commands).2

/-- PRIMARY SPEC
C-0, C-1. Every receipt comes from execution of its recorded command, or it is the open paste of a text
field (`openPaste`), which asks for the text of the clipboard and carries nothing but its ticket.
Every privileged output corresponds to the original guarded command
and a token accepted by this input's actual activation ledger. -/
def host_authority : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Mode μ) (p : Program σ μ ε ρ)
    (s : State σ μ lim) input commands,
    let h := (Host.drain (receiveInput p s input).state).state
    let o := (stepWith mode p s input commands).2
    ∀ r ∈ o.records,
      ((∃ u v : Commands.State μ lim,
        Commands.issue h.route.activation h.route.session none u r.command = some (v,r.request)) ∨
        ∃ ticket, openPaste s (receiveInput p s input) = some ticket ∧ r = .paste ticket) ∧
      ∀ token op, r.request = .privileged token op →
        r.command = Cmd.guarded token op ∧ h.route.activation.accepts lim token

/-- PRIMARY SPEC
C-0. The wire interface adds only display bytes, upload accounting, a batch
of host outputs and polling control. When the application's effect type is
empty, no batch can request an application effect by either delivery path. -/
def display_footprint : Prop :=
  ∀ (μ : Type) (batch : Backend.Output μ Empty),
    batch = Backend.Output.mk batch.display batch.uploaded batch.outputs batch.more
      batch.wakeAt batch.readLimit batch.exit ∧
    ∀ o ∈ batch.outputs, o.effects = #[] ∧
      ∀ r ∈ o.records, Commands.effect? r.request = none

end LeanGtk.Spec
