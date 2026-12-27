import LeanGtk.Spec.Correctness.MacFullScreen

/-! # Full screen of the AppKit window (Plan.md §3.4, §4.10 B-9; docs/requests-plan.md §5.10)

What concerns the private state of the scheduler is proved next to it, in `Backend/Mac/Loop.lean`.
-/

namespace LeanGtk.Proofs
open Mac Mac.Loop

/-- What is due was wished for and is neither asked for nor there. -/
theorem mac_full_screen_asked : Spec.mac_full_screen_asked := by
  intro σ μ ε ρ τ lim s t on resume h
  obtain ⟨due,stays,owed,unset,bounded,rfl⟩ := s.plan_asks t on resume h
  obtain ⟨wish,has,fresh,free⟩ := (Screen.due_some _ _).1 due
  exact ⟨wish,has,fresh,free,stays,owed,unset,bounded,fun _ => ⟨_,rfl,rfl,rfl,rfl⟩,_,rfl,rfl,rfl⟩

/-- Every branch of the plan, beside one lemma about `Screen.view`. -/
theorem mac_full_screen_wish : Spec.mac_full_screen_wish :=
  ⟨fun _ _ _ _ _ _ s t act h => (s.plan_heeds t act h).imp fun _ k n e => ⟨(k n e).1,(k n e).2.1⟩,
    fun s told wish h => (s.view_fresh told wish h).imp id fun k => ⟨k.1,k.2.1⟩⟩

/-- The report is noted when it is read, before anything else. -/
theorem mac_full_screen_followed : Spec.mac_full_screen_followed := by
  intro σ μ ε ρ τ lim s t
  refine ⟨fun ms resume on sample n h opened ok => ?_,fun ms resume h opened => ?_,
    fun stats h => (s.plan_waits t _ h).2 stats rfl⟩
  · refine (s.plan_report n t sample ms resume on h opened ok).imp id fun ⟨_,wish,e⟩ => ?_
    have has : n.screen.has = on := by rw [e]; unfold Screen.view; split <;> rfl
    refine ⟨has,fun same => ?_⟩
    have asks : wish = (s.screen.report on).wish := by
      by_cases k : wish = (s.screen.report on).wish
      · exact k
      · rw [e] at same
        unfold Screen.view at same
        rw [ite_eq_right k] at same
        exact same
    rw [e,asks,Screen.view_same,Screen.report_due]
  · have w := (s.plan_waits t _ h).1 ms resume rfl opened
    exact ⟨w.2.2.1,w.2.2.2⟩

/-- The record itself waits as the next input of the backend. -/
theorem mac_full_screen_told : Spec.mac_full_screen_told := by
  intro σ μ ε ρ τ lim s t
  refine ⟨fun ms resume on sample n h opened ok =>
    (s.plan_report n t sample ms resume on h opened ok).imp id (·.1),fun act on h untold room opened => ?_⟩
  have w := s.plan_waits t act h
  refine ⟨fun ms resume e => ?_,w.2,(s.plan_heeds t act h).imp fun _ k n e =>
    ((k n e).2.2 on untold).imp id (·.imp id fun ⟨b,out,is,tell,after⟩ => ⟨b,out,is,tell room,after⟩)⟩
  have none := (w.1 ms resume e opened).1
  rw [untold] at none
  contradiction

/-- `State.bounds` decides it when the settings are handed over. -/
theorem mac_full_screen_size : Spec.mac_full_screen_size := by
  intro σ μ ε ρ τ lim s t
  refine ⟨fun m _ _ ops settings next now h => perform_configure ops s t settings next now h,
    fun _ => ⟨rfl,rfl⟩,fun ms resume h opened => ?_⟩
  have k := ((s.plan_waits t _ h).1 ms resume rfl opened).2.1
  simp only [State.unbounded,Bool.and_eq_false_iff,Bool.or_eq_false_iff,bne_eq_false_iff_eq] at k
  exact k

/-- The reader compares the whole record. -/
theorem mac_full_screen_record : Spec.mac_full_screen_record :=
  fun lim on => ⟨fun _ => Service.decode_fullScreen,Service.decode_fullScreenRecord lim on⟩

end LeanGtk.Proofs
