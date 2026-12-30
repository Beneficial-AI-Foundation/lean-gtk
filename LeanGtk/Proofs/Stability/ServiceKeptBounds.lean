import LeanGtk.Spec.Stability.ServiceKeptBounds

/-! # Proofs of `Spec/Stability/ServiceKeptBounds` (Plan.md §4.1 S-6, S-7, review/PLAN.md §7b) -/

namespace LeanGtk.Proofs
open DBus

/-- Each operation of a session checks what it adds, and each step of the pump checks what it reads and writes. -/
theorem bus_connection_bounded : Spec.bus_connection_bounded := by
  intro σ α μ lim cfg uid s run
  obtain ⟨session,storage⟩ := run.small.bounds
  refine ⟨fun wire same => ?_,storage⟩
  obtain ⟨input,controls,rules,paths,methods⟩ := (session wire same).bounds
  exact ⟨input,wire.outstanding_le,controls,rules,paths,methods⟩

/-- The walk over the windows counts each announced node before it comes. -/
theorem accessibility_table_bounded : Spec.accessibility_table_bounded := by
  intro σ μ cfg uid s run
  exact run.model_induction (AtSpi.Bridge.State.Small .default) (fun _ none_ => nomatch none_)
    (fun _ _ _ _ ok => AtSpi.Bridge.start_small ok) (fun _ h _ _ => AtSpi.Bridge.State.issued_small h)
    (fun _ _ _ _ ok => AtSpi.Bridge.State.publish_small ok)
    (fun _ h _ _ ok => AtSpi.Bridge.State.receive_small h ok)

/-- Every change is counted before it is added. -/
theorem portal_settings_bounded : Spec.portal_settings_bounded := by
  intro lim address xsettings defaults uid s run
  exact (Portal.Appearance.reachable_small run).bounds

end LeanGtk.Proofs
