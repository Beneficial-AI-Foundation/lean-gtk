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

theorem login_route_keys : Spec.login_route_keys := by
  have := Unicode.lineEndsAlone
  intro lim α cfg s t n o now k l blind deaf same left right seated fielded keys
  exact nativeKey_alike .same blind deaf same (left.mono fun _ h => h.speaks) (right.mono fun _ h => h.speaks) seated
    fielded now keys

theorem login_route_run : Spec.login_route_run := fun _ _ _ _ _ _ _ host run brings o w here =>
  have := Unicode.lineEndsAlone
  ⟨((Login.keeps host run brings).windows o w here).1.1.1.mono fun _ h => h,run.seated here,Login.fielded run here,
    Login.plain run here⟩

theorem login_route_refused_cut : Spec.login_route_refused_cut := fun cfg _ _ now k same =>
  ⟨cutTarget_alike same k,fun _ _ hit hit' => refusedCut_alike .same cfg same now k hit hit'⟩

theorem login_route_request_focus : Spec.login_route_request_focus := fun cfg _ _ id same => requestFocus_alike cfg same id

theorem login_route_rescale : Spec.login_route_rescale := fun _ _ _ ratio blind unread same =>
  rescale_alike .same unread blind.tells same ratio

theorem login_route_close : Spec.login_route_close := fun _ _ _ blind unread same =>
  close_alike .same unread blind.tells same

theorem login_route_settings : Spec.login_route_settings := fun _ quiet =>
  ⟨fun subs => ⟨quiet.blind subs,quiet.unread subs,quiet.focusBlind subs⟩,quiet.deaf⟩

theorem login_route_time : Spec.login_route_time := fun _ _ _ same =>
  ⟨deadline_alike same,fun blind unread =>
    ⟨expired_alike .same unread blind.tells same,clock_alike .same unread blind.tells same⟩⟩

theorem login_route_present : Spec.login_route_present := fun _ _ _ now _ _ fresh blind unread focus same trees keeps =>
  present_alike .same blind unread focus same now trees fresh keeps

theorem login_route_pointer : Spec.login_route_pointer := fun _ _ _ now blind unread same =>
  ⟨fun _ kind => nativeSpatial_alike .same blind unread same now kind,cancelPointer_alike .same blind unread same now⟩

theorem login_route : Spec.login_route := by
  have := Unicode.lineEndsAlone
  intro lim cfg s t k o a b quiet same left right calls
  have out := call_alike .same (quiet.blind []) (quiet.unread []) (quiet.focusBlind []) quiet.deaf same
    ⟨left.every.mono fun _ h => h.speaks,left.seated,left.plain⟩ (right.every.mono fun _ h => h.speaks) calls
  exact ⟨out,deadline_alike out.state,call_ready left a,call_ready right b⟩

end LeanGtk.Proofs
