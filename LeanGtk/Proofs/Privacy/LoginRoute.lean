import LeanGtk.Spec.Privacy.LoginRoute
import LeanGtk.Text.Unicode.TableFacts

/-! # Proofs for `Spec.Privacy.LoginRoute` (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.route) -/

namespace LeanGtk.Proofs

open Route

theorem login_route_paste : Spec.login_route_paste := by
  have := Unicode.lineEndsAlone
  intro lim α cfg s t k o ticket x y blind same left right paste
  exact pasted_alike .same blind same (left.mono fun _ h => h.speaks) (right.mono fun _ h => h.speaks) paste

theorem login_route_text : Spec.login_route_text := by
  have := Unicode.lineEndsAlone
  intro lim α cfg s t k o now x y blind same left right seated texts
  exact nativeText_alike .same blind same (left.mono fun _ h => h.speaks) (right.mono fun _ h => h.speaks) seated now texts

theorem login_route_settings : Spec.login_route_settings := fun _ quiet subs => quiet.blind subs

end LeanGtk.Proofs
