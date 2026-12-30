import LeanGtk.Spec.Privacy.LoginOrigin
import LeanGtk.Text.Unicode.TableFacts

/-! # What a machine of the sign-in program keeps (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.inv) -/

namespace LeanGtk.Proofs

theorem login_origin : Spec.login_origin := fun _ _ _ _ _ _ _ host run brings =>
  have := Unicode.lineEndsAlone
  Login.keeps host run brings

theorem login_origin_needed : Spec.login_origin_needed := fun subs _ _ =>
  ⟨fun same => same.plant subs,fun _ _ there ⟨_,mem,loud⟩ => Login.plant_unreachable mem loud there⟩

theorem login_origin_settings : Spec.login_origin_settings := fun _ => .default

end LeanGtk.Proofs
