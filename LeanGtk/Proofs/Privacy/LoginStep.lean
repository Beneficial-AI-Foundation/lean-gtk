import LeanGtk.App.LoginDrawable
import LeanGtk.App.LoginTurn.Published
import LeanGtk.Spec.Privacy.LoginStep
import LeanGtk.Text.Unicode.TableFacts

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

theorem login_step_window : Spec.login_step_window := by
  have := Unicode.lineEndsAlone
  intro lim account c d profile m n o v w k i j drive same left right quiet deaf ready ready' inputs
  have windows := same.single left right
  have ready : (m.single v).host.route.Ready (Login.Held k o) := ⟨ready.every,ready.seated,ready.plain⟩
  have ready' : (n.single w).host.route.Ready (Login.Held k o) := ⟨ready'.every,ready'.seated,ready'.plain⟩
  have inputs := inputs.reserve m.state.serial n.state.serial
  refine ⟨(Login.intake_alike profile windows quiet deaf ready ready' inputs).1,fun answer => ?_⟩
  obtain ⟨work,shown,secret⟩ := Login.taken_alike profile windows same.shown same.secret quiet deaf ready ready' inputs drive answer
  exact ⟨work,Login.windowAlike work.state,shown,secret⟩

theorem login_step_level : Spec.login_step_level := by
  have := Unicode.lineEndsAlone
  intro lim account c d profile m n o v w i j later later' drive same left right quiet deaf ready ready' vowed vowed' tell tell' inputs kept
    rest plain timely free current current' before
  exact Login.turned_level (o := o) profile (same.single left right) same.shown quiet deaf
    ⟨ready.every,ready.seated,ready.plain⟩ ⟨ready'.every,ready'.seated,ready'.plain⟩ vowed vowed' tell tell'
    (inputs.reserve m.state.serial n.state.serial)
    (kept.imp_right fun h => ⟨h.1,⟨h.2.1.idle,h.2.1.told⟩,⟨h.2.2.idle,h.2.2.told⟩⟩) rest plain free timely current current' before drive

theorem login_step_telling : Spec.login_step_telling := fun _ _ _ _ _ _ _ run _ _ here _ root => Login.telling_run run here root

theorem login_step_end : Spec.login_step_end := by
  have := Unicode.lineEndsAlone
  intro lim s t k o same
  refine ⟨fun quiet ready ready' => ?_,Runtime.keepView_alike .same same,fun _ _ rest => Runtime.schedule_alike same rest⟩
  exact Runtime.shutdown_alike .same same ⟨quiet.blind [],quiet.unread [],quiet.focusBlind [],quiet.deaf⟩
    ⟨ready.every.mono fun _ h => h.speaks,ready.seated,ready.plain⟩ (ready'.every.mono fun _ h => h.speaks)

theorem login_step_run : Spec.login_step_run := by
  have := Unicode.lineEndsAlone
  intro lim account check profile cfg serialize m quiet reached
  have bare := reached.bare quiet
  refine ⟨⟨bare.waiting,bare.global⟩,fun o w here => ?_⟩
  have routed := reached.routed quiet o w here
  exact ⟨bare.windows o w here,routed.1,routed.2,reached.vowed quiet here,fun i waits =>
    ⟨reached.arrives quiet here waits,reached.timely quiet here waits,reached.current quiet here waits⟩⟩

theorem login_step_publish : Spec.login_step_publish := by
  have := Unicode.lineEndsAlone
  intro lim account a b o v w x y failed changed native same views quiet deaf nobody idle left right before
  have all := Login.painted_related same quiet deaf idle views (failed := failed) left right nobody before
  refine ⟨all.1,?_,all.2⟩
  have alike := all.1.state
  exact ⟨Login.hostAlike_iff.mpr alike.host,alike.tree,
    congrArg (fun u : WindowState Login.Msg lim => {u with host := {},tree := none}) alike.rest⟩

theorem login_step_drawable : Spec.login_step_drawable := by
  have := Unicode.lineEndsAlone
  intro lim account check profile cfg serialize m quiet reached p next rest
  have all := reached.drawable (profile := profile) quiet rest
  exact ⟨all.1,fun x mem => ⟨(all.2 x mem).1,(all.2 x mem).2.quiet,(all.2 x mem).2.deaf,(all.2 x mem).2.idle⟩⟩

theorem login_step_accept : Spec.login_step_accept := by
  have := Unicode.lineEndsAlone
  intro lim account check profile cfg serialize m n quiet discreet reached idle same i j inputs
  obtain ⟨own,windows⟩ := reached.settings
  obtain ⟨_,_,held⟩ := reached.held quiet
  exact Login.accept_related same idle (fun o v here => by rw [windows o v here]; exact discreet) (by rw [own]; exact quiet)
    (reached.bare quiet) held inputs

theorem login_step_declare : Spec.login_step_declare := by
  intro lim account c d m n same
  have all := same.selection account c d
  exact ⟨all.declared,⟨all.roster,all.added,all.removed⟩,all.slots,all.failed⟩

theorem login_step_close : Spec.login_step_close :=
  ⟨fun _ _ same host profile waits _ _ out => same.closing host profile waits out,History.afterStage_closing⟩

theorem login_step_commands : Spec.login_step_commands := by
  have := Unicode.lineEndsAlone
  intro lim account check profile cfg serialize m quiet reached
  have bare := reached.bare quiet
  have next := bare.staged (profile := profile) (account := account) (check := check) (reached.routed quiet)
  exact ⟨⟨bare.waiting,next.waiting⟩,next.flush profile⟩

theorem login_step_shown : Spec.login_step_shown := by
  have := Unicode.lineEndsAlone
  intro lim account check profile cfg serialize m quiet reached o w here i waits
  exact reached.shown quiet here waits

theorem login_public_step : Spec.login_public_step := by
  have := Unicode.lineEndsAlone
  intro lim account c d profile cfg serialize m n quiet same
  refine ⟨fun es fs left right brings brings' i j inputs new => ?_,fun left right => ?_⟩
  · intro x y answer
    have new' : j.Gives fun _ => Login.Msg.Plain := by
      cases inputs with
      | native | pasted => trivial
      | same => exact new
    refine ⟨Login.advance_related quiet same left brings right brings' inputs new new' (fun busy t u e f first second => ?_) answer,
      fun e _ => same.look (fun o v here => ?_) _ _⟩
    · exact Login.publishes quiet (.accepted left brings busy first new) (.accepted right brings' (same.machine.busy ▸ busy) second new')
    · rw [(Login.Reached.run left brings).settings.2 o v here]; exact quiet.toDiscreet
  · exact fun answer => Login.proceed_related quiet same left right (Login.publishes quiet left right) answer

end LeanGtk.Proofs
