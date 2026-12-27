import LeanGtk.App.Embed

/-! # Embedded native host footprint (Plan.md §3.3, §4.11 C-0, R-PDF-10) -/

namespace LeanGtk.Spec

/-- All externally delivered channels are explicit. The remaining state is
the native result with exactly the continuations needed by the next budget. The diagnostics are those of
the runtime and one for each paste into a text field, which the adapter refuses. -/
def EmbeddedFootprint {σ μ ε ρ : Type} {lim : Limits}
    (p : Program σ μ ε ρ) (native : Runtime.State σ μ lim × HostOutput μ ε)
    (embedded : Embed.Session σ μ ε ρ lim × Embed.Batch μ ε) : Prop :=
  let o := native.2
  let s := embedded.1
  o.display = ByteArray.empty ∧ s.program = p ∧ s.state = native.1 ∧
  s.deferred = o.retryCommands ∧ s.pending = Runtime.continuation native.1 o ∧
  embedded.2 = Embed.Batch.mk o.present
    (o.records.filterMap fun r => Embed.operation r.request)
    o.cancelTasks (o.errors ++ o.records.filterMap fun r => Embed.declined r.request) o.blockedSlots o.published o.frame o.wakeAt o.exit

/-- PRIMARY SPEC
C-0, R-PDF-10. Starting from a fresh model and every accepted embedded
step expose only native presentation, ordered host operations, cancellations,
diagnostics and scheduling. An out-of-order call yields only an error. -/
def embedded_footprint : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits),
    (∀ (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) model commands,
      EmbeddedFootprint p (Runtime.startOwned p cfg model commands)
        (Embed.start p cfg model commands)) ∧
    ∀ (s : Embed.Session σ μ ε ρ lim) input,
      match s.select input with
      | .error e => s.step input = .error e
      | .ok next => ∃ turn, s.step input = .ok turn ∧
          EmbeddedFootprint s.program (Runtime.step s.program s.state next s.deferred) turn

/-- PRIMARY SPEC
C-0, R-PDF-10. Embedding preserves every accepted application effect and
its identifier in order, with no additions or repeated delivery channels.
The comparison uses only the execution decisions, excluding deferred work. -/
def embedded_effects : Prop :=
  ∀ (μ ε : Type) (o : HostOutput μ ε),
    ((Embed.batch o).ops.filterMap fun
      | .app id e => some (id,e)
      | _ => none) = o.records.filterMap (fun r => Commands.effect? r.request)

end LeanGtk.Spec
