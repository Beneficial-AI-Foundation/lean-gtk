import LeanGtk.Spec.Privacy.LoginStep

/-! # Proofs for `Spec.Privacy.LoginStep` (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.step) -/

namespace LeanGtk.Proofs

open Windows

theorem login_step_changes : Spec.login_step_changes := by
  intro lim m n same host c d change
  have both := Login.changes_alike same change
  refine ⟨fun m' done => ?_,fun e refused => ?_⟩
  · have done := (Login.changes_iff m m' c).mp done
    rw [done] at both
    cases x : Login.changes n d with
    | error => rw [x] at both; cases both
    | ok n' =>
      rw [x] at both
      cases both with
      | ok after =>
        refine ⟨n',(Login.changes_iff n n' d).mpr x,after,after.look (fun o v now => ?_) _ _⟩
        obtain ⟨u,before,cfg⟩ := Login.changes_config done o v now
        exact cfg ▸ host o u before
  · refine ⟨?_,same.look host _ _⟩
    rw [refused] at both
    cases x : Login.changes n d with
    | error => rw [x] at both; cases both; rfl
    | ok => rw [x] at both; cases both

theorem login_changes_exact : Spec.login_changes_exact := fun m n c => Login.changes_iff m n c

end LeanGtk.Proofs
