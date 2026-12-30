import LeanGtk.Spec.Correctness.RestrictedRuntime

/-! # Proofs: the runtime of a restricted application (Plan.md §4.7 V-5, V-10, §4.11 C-1) -/

namespace LeanGtk.Proofs
open Windows.Restricted

/-- By induction over the run: each budget answers what waited and what is new, in order (V-10, V-5, C-1). -/
theorem restricted_runtime_run : Spec.restricted_runtime_run :=
  ⟨fun _ _ _ _ _ _ _ run => ⟨(spoken run).model,(spoken run).answered⟩,
    fun _ _ _ _ _ _ _ run => ⟨run.spoken.model,run.spoken.answered⟩⟩

/-- The same induction (V-5). -/
theorem restricted_runtime_source : Spec.restricted_runtime_source :=
  ⟨fun _ _ _ _ _ _ _ run => (spoken run).declared,fun _ _ _ _ _ _ _ run => run.spoken.declared⟩

end LeanGtk.Proofs
