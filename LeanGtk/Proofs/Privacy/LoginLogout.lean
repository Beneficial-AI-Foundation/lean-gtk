import LeanGtk.Spec.Privacy.LoginLogout
import LeanGtk.Text.Unicode.TableFacts

/-! # After a logout the machine of the sign-in program has no password: proofs (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4c) -/

namespace LeanGtk.Proofs

open Windows

theorem login_logout_forgets : Spec.login_logout_forgets := by
  intro lim account check profile cfg serialize m s pre rest e quiet run brings only source idle on later shown
  have := Unicode.lineEndsAlone
  exact Login.run_forgets quiet run brings only source idle on later shown

theorem login_signOut_forgets : Spec.login_signOut_forgets := by
  intro lim account check profile cfg serialize m pre rest e before quiet run brings only call last idle on
  have := Unicode.lineEndsAlone
  exact Login.run_signedOut quiet run brings only call last idle on

end LeanGtk.Proofs
