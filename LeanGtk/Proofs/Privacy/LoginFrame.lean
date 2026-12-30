import LeanGtk.Spec.Privacy.LoginFrame

/-! # Proofs for `Spec.Privacy.LoginFrame` (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.frame) -/

namespace LeanGtk.Proofs

open Windows

theorem login_frame_now : Spec.login_frame_now := by
  intro lim m n same host
  refine ⟨fun o v w left right => ?_,fun _ _ => same.trees host,?_⟩
  · have h := same.windows o
    rw [left,right] at h
    cases h with | some h => exact h.shown (host o v left)
  · obtain ⟨long,each⟩ := same.declared
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map,List.getElem?_map]
    cases x : m.state.declared.windows[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff,long,← List.getElem?_eq_none_iff] at x
      rw [x]
    | some a =>
      cases y : n.state.declared.windows[i]? with
      | none =>
        rw [List.getElem?_eq_none_iff,← long,← List.getElem?_eq_none_iff,x] at y
        cases y
      | some b => exact congrArg some (congrArg (fun w => (w.key,w.title,w.options)) (each i a b x y).rest)

theorem login_frame_next : Spec.login_frame_next := fun _ _ same _ _ views subs subs' => same.publish views subs subs'

theorem login_frame_views : Spec.login_frame_views := fun _ account c d _ _ shown secret =>
  Login.scene_alike account c d shown secret

theorem login_frame_settings : Spec.login_frame_settings := fun _ => .default

end LeanGtk.Proofs
