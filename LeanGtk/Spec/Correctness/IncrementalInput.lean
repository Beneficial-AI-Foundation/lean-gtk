import LeanGtk.App.Fast.Input

/-! # Live motion and accessible publication (Plan.md §4.6 H-3, H-8, H-9, §4.9 X-1, §8.4) -/

namespace LeanGtk.Spec
open LeanGtk.Runtime

/-- PRIMARY SPEC
The host transcript preserves ordered non-motion input, all boundary
positions and the final tracked position. The route retains the validator
exit state. After reduction it reports that final pointer and no prior
dwell survives (H-3, H-8, H-9). -/
def incremental_input : Prop :=
  ∀ {σ μ ε ρ : Type} {lim} delivery mode (p : Program σ μ ε ρ) (s : State σ μ lim) raw cs,
    let b := Validator.run lim s.host.route.stream raw
    let out := Input.dispatch delivery s raw
    let es := (Input.step delivery mode p s raw cs).2.events
    Validator.Valid lim s.host.route.stream es b.state ∧
      out.state.route.stream = b.state ∧
      es.filter Coalesce.barrier = b.events.filter Coalesce.barrier ∧
      (∀ point, Coalesce.checkpoints point es = Coalesce.checkpoints point b.events ∧
        es.foldl Coalesce.track point = b.events.foldl Coalesce.track point) ∧
      (out = Input.reference s raw ∨
        (out.state.route.pointer = b.events.foldl Coalesce.track s.host.route.pointer ∧
         out.state.route.gate.dwell = none))

/-- PRIMARY SPEC
Every-sample mode and any presentation containing a protected or
path-sensitive target receive the complete ordinary host result (H-8, H-9). -/
def incremental_guard : Prop :=
  ∀ {σ μ : Type} {lim} (s : State σ μ lim) raw,
    Input.dispatch .everySample s raw = Input.reference s raw ∧
    ∀ mode root, s.host.route.root = some root →
      ∀ t ∈ HitTarget.frontToBack root, Input.sensitive s t →
        Input.dispatch mode s raw = Input.reference s raw

/-- PRIMARY SPEC
Maintaining the bridge preserves the complete runtime result. Both its
new table and the patch applied to its old table agree exactly with the
accessible state of the resulting window (X-1, P-1, P-3). -/
def incremental_accessibility : Prop :=
  ∀ {σ μ ε ρ : Type} {lim} delivery mode (p : Program σ μ ε ρ) (s : State σ μ lim) cache raw cs,
    let result := Input.stepAccessible delivery mode p s cache raw cs
    result.1 = Input.step delivery mode p s raw cs ∧
      result.2.cache.tree = result.1.1.accessibility ∧
      result.2.change.apply cache.tree = result.1.1.accessibility

end LeanGtk.Spec
