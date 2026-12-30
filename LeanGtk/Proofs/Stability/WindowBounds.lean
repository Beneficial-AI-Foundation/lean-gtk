import LeanGtk.Spec.Stability.WindowBounds

/-! # X11 input initialization, admission and runs (Plan.md §4.1 S-7, review/PLAN.md §7a) -/

namespace LeanGtk.Proofs
open X11.Multi

/-- The three configuration switches leave the initially empty queue alone. -/
theorem multi_input_initial : Spec.multi_input_initial := by
  intro σ μ ε ρ lim p cfg name data mode now s out ok
  have empty : s.waiting = [] := by
    rcases ok with h | ⟨address, uid, timeout, h⟩
    · exact start_empty h
    · exact start_ime_empty h
  refine ⟨empty, ?_⟩
  intro shared paced latched
  change s.waiting = [] ∧ s.waiting.length ≤ lim.eventQueue
  rw [empty]
  exact ⟨rfl, Nat.zero_le _⟩

/-- Use the cost equality at the production check, before appending. -/
theorem multi_input_admission : Spec.multi_input_admission := by
  intro σ μ ε ρ lim s xs
  exact ⟨admission_exact s xs, fun _ bound ok => enqueue_bounded bound ok⟩

/-- Initialize from the connection actually selected by the host. Every step
preserves the bound regardless of the reports it emits. -/
theorem multi_pending_input_bounded : Spec.multi_pending_input_bounded := by
  intro σ μ ε ρ lim p cfg name data mode now s out started initial reports final setup turns
  induction turns with
  | refl =>
    have init := multi_input_initial σ μ ε ρ lim p cfg name data mode now s out started
    rcases setup with rfl | ⟨shared, paced, latched, rfl⟩
    · rw [init.1]
      exact Nat.zero_le _
    · exact (init.2 shared paced latched).2
  | step _ ok ih => exact step_input_bounded ok ih

/-- Both directions at the production check. -/
theorem turn_admission : Spec.turn_admission :=
  fun _ _ _ _ _ m out => ⟨m.allow_iff out,fun _ failed => m.allow_error failed⟩

/-- Every turn establishes the bound anew, and no other step adds a command. -/
theorem window_backlog_bounded : Spec.window_backlog_bounded := by
  intro σ μ ε ρ lim s t reports opened run live m runtime
  have fits := (Kept.run_within opened run).fits live runtime
  exact ⟨fits.count,fits.bytes⟩

theorem activation_ledger_bounded : Spec.activation_ledger_bounded := by
  intro σ μ ε ρ lim s t reports opened run live m runtime o w found
  have fits := (Kept.run_within opened run).fits live runtime
  obtain ⟨records,size,all⟩ := w.host.route.activation.size_exact
  exact ⟨records,size ▸ fits.activations o w found,all⟩

theorem window_backlog_progress : Spec.window_backlog_progress :=
  fun _ _ _ _ _ profile m out => Windows.History.flush_progress profile m out

theorem service_queue_bounded : Spec.service_queue_bounded := by
  intro β σ μ ε ρ stop initial current empty path
  have start : initial.loop.Charged := by
    intro b link _
    obtain ⟨queue,_,cost⟩ := empty b link
    rw [queue,cost]
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  exact ⟨fun host b held link => ⟨held.charged path start b link,
      fun e x out ready time over => Driver.Loop.State.excess_retired link over⟩,
    fun n time sent old write link => Driver.XHost.Source.sent_grows path start write link⟩

section LateAnswers
open Backend

variable {ρ : Type} {lim : Limits}

private structure Exact (q : LateQueue ρ lim) : Prop where
  running : q.phase = .running
  size : q.size = q.contents.length
  bound : q.contents.length ≤ lim.eventQueue

private theorem put_exact {q : LateQueue ρ lim} (h : Exact q) (id : EffectId) (reply : Option ρ) :
    if q.contents.length < lim.eventQueue
      then ∃ next, q.put id reply = .ok next ∧ next.contents = q.contents ++ [(id,reply)] ∧ Exact next
      else q.put id reply = .error (.limitExceeded .eventQueue (q.contents.length + 1) lim.eventQueue) := by
  simp only [LateQueue.put,h.running,bne_self_eq_false,Bool.false_eq_true,ite_false,h.size]
  split
  · rename_i room
    rw [(Limits.check_eq_ok_iff ..).mpr (show q.contents.length + 1 ≤ lim.eventQueue by omega)]
    have eq : (⟨.running,q.front,(id,reply) :: q.back,q.contents.length + 1⟩ :
        LateQueue ρ lim).contents = q.contents ++ [(id,reply)] := by simp [LateQueue.contents]
    exact ⟨_,rfl,eq,rfl,by rw [eq]; simp,by rw [eq]; simp; omega⟩
  · rename_i full
    have over : ¬ q.contents.length + 1 ≤ lim.eventQueue := by omega
    simp [Limits.check,Limits.get,over,bind,Except.bind]

private theorem take_exact {q : LateQueue ρ lim} (h : Exact q) :
    q.take.1 = q.contents.head? ∧ q.take.2.contents = q.contents.tail ∧ Exact q.take.2 := by
  have size := h.size
  have bound := h.bound
  unfold LateQueue.take
  cases front : q.front with
  | cons x rest =>
    simp only [LateQueue.contents,front,List.cons_append,List.length_cons] at size bound
    refine ⟨by simp [LateQueue.contents,front],by simp [LateQueue.contents,front],h.running,?_,?_⟩ <;>
      simp only [LateQueue.contents] <;> omega
  | nil =>
    cases back : q.back.reverse with
    | nil => exact ⟨by simp [LateQueue.contents,front,back],by simp [LateQueue.contents,front,back],h⟩
    | cons x rest =>
      simp only [LateQueue.contents,front,back,List.nil_append,List.length_cons] at size bound
      refine ⟨by simp [LateQueue.contents,front,back],by simp [LateQueue.contents,front,back],
        h.running,?_,?_⟩ <;>
        simp only [LateQueue.contents,List.reverse_nil,List.append_nil] <;> omega

theorem late_queue_bounded : Spec.late_queue_bounded := by
  intro ρ lim steps step q
  have go : ∀ (q : LateQueue ρ lim), Exact q → Exact (steps.foldl step q) := by
    induction steps with
    | nil => exact fun _ h => h
    | cons x xs ih =>
      refine fun r h => ih _ ?_
      rcases x with _ | ⟨id,reply⟩
      · exact (take_exact h).2.2
      · have put := put_exact h id reply
        show Exact ((r.put id reply).toOption.getD r)
        split at put
        · obtain ⟨next,eq,_,exact_⟩ := put
          rw [eq]; exact exact_
        · rw [put]; exact h
  have h : Exact q := go _ ⟨rfl,rfl,Nat.zero_le _⟩
  refine ⟨h.size,h.bound,fun id reply => ?_,(take_exact h).1,(take_exact h).2.1⟩
  have put := put_exact h id reply
  split at put
  · rename_i room
    rw [ite_eq_left room]
    obtain ⟨next,eq,all,_⟩ := put
    exact ⟨next,eq,all⟩
  · rename_i full
    rw [ite_eq_right full]
    exact put

end LateAnswers

/-! ## The loops of one window -/

/-- Both directions at the production check. -/
theorem native_turn_admission : Spec.native_turn_admission :=
  fun _ _ _ _ s out w => ⟨w.property,Runtime.allow_iff s out w,fun _ failed => Runtime.allow_error failed⟩

theorem native_turn_checked : Spec.native_turn_checked :=
  fun _ _ _ _ _ rt out => ⟨fun s r => Wayland.Backend.turn_checked s rt out r,
    fun s r => Win.Backend.History.turn_checked s rt out r,fun s r => Mac.Backend.turn_checked s rt out r⟩

/-- Every state of a loop belongs to an execution of its backend, and there each turn establishes the limits. -/
theorem native_fits {σ μ ε ρ : Type} {lim : Limits} {p : Program σ μ ε ρ} {rt : Runtime.State σ μ lim}
    {waiting : List (Cmd μ ε)} {left : List (Host.Pending μ)} {live : Bool}
    (h : Spec.NativeWindow p live rt waiting left) (use : live = true) : Runtime.Fits rt waiting left := by
  cases h with
  | wayland run started =>
    obtain ⟨_,follow⟩ := Wayland.Loop.History.follow run
    exact Wayland.Backend.History.Execution.sound follow.sound.2.1 use _ started
  | win run opened =>
    obtain ⟨_,current⟩ := run.current
    obtain ⟨_,_,rfl,recorded,_⟩ := current.installed opened
    exact recorded.execution.fits use
  | mac run opened =>
    rcases run.attached with ⟨absent,_⟩ | ⟨_,_,_,_,_,queue⟩
    · simp [Mac.Loop.State.program,Mac.Loop.State.session?] at opened absent
      split at opened <;> simp_all
    · have same := (Mac.Loop.Dispatch.session_program queue.installed).symm.trans opened
      cases same
      exact queue.path.fits use

theorem native_backlog_bounded : Spec.native_backlog_bounded := by
  intro σ μ ε ρ lim p rt waiting left h
  have fits := native_fits h rfl
  exact ⟨fits.count,fits.bytes⟩

theorem native_activation_ledger_bounded : Spec.native_activation_ledger_bounded := by
  intro σ μ ε ρ lim p rt waiting left h
  obtain ⟨records,size,all⟩ := rt.host.route.activation.size_exact
  exact ⟨records,size ▸ (native_fits h rfl).activations,all⟩

theorem native_backlog_progress : Spec.native_backlog_progress := by
  intro σ μ ε ρ lim p mode
  refine ⟨fun _ _ _ _ _ _ _ run started ok => run.moves started ok,fun _ _ _ _ _ _ _ run ok => run.moves ok,?_⟩
  intro _ _ _ _ _ _ _ run ok
  obtain ⟨_,path,_⟩ := run.path
  exact path.moves ok

/-- The bound is an invariant of the turn, whatever the host answers. -/
theorem win_messages_bounded : Spec.win_messages_bounded := by
  intro σ μ ε ρ τ ω lim p cfg mode driver initial past s w run
  show s.load ≤ lim.eventQueue
  induction run with
  | start ok => rw [Win.Loop.Messages.start ok]; exact Nat.zero_le _
  | @more _ s _ next v tag _ observed ih =>
    obtain ⟨actual,_⟩ := Win.Loop.Transfer.observation (tag := tag) (result := .ok (.ok (.inr next)) v) observed
    obtain ⟨t,act,after,plan,leads,same⟩ := Win.Loop.perform_turn _ _ _ _ _ actual
    exact Win.Loop.Messages.turn ⟨t,after,plan,leads,same.imp_right fun h => ⟨_,h⟩⟩ ih

theorem field_pastes_bounded : Spec.field_pastes_bounded := by
  intro σ μ ε ρ lim profile p mode m entries run
  have all : ∃ cfg serialize, Windows.History.Run profile p cfg mode serialize m entries := by
    rcases run with run | ⟨_,recorded⟩
    · exact run
    · cases recorded with
      | running run => exact ⟨_,_,run⟩
  obtain ⟨_,_,run⟩ := all
  exact run.pastes

private theorem permitted_iff {σ μ ε : Type} {lim : Limits} (s : Runtime.State σ μ lim)
    (out : HostOutput μ ε) : Runtime.permit s out = .ok () ↔ Spec.Permitted s out := by
  rw [Runtime.permit_iff,Runtime.allow_iff]
  rfl

private theorem refusal {σ μ ε : Type} {lim : Limits} {s : Runtime.State σ μ lim}
    {out : HostOutput μ ε} {e : Error} (failed : Runtime.permit s out = .error e) :
    Spec.LimitRefusal lim e := Runtime.allow_error (Runtime.permit_error failed).2

theorem x11_turn_checked : Spec.x11_turn_checked :=
  fun _ _ _ _ _ s rt out result => X11.Multi.Kept.turn_checked s rt out result

theorem last_output_final : Spec.last_output_final := fun _ _ _ _ _ =>
  ⟨fun _ _ _ _ ended ok => X11.Multi.Kept.step_ended ended ok,fun _ _ ended => Wayland.Backend.step_ended ended,
    fun _ _ ended => Win.Backend.step_ended ended,fun _ _ ended => Mac.Backend.step_ended ended⟩

theorem embed_step_admission : Spec.embed_step_admission := by
  intro σ μ ε ρ lim
  constructor
  · intro s input next selected
    refine ⟨(Embed.step_selected selected).trans (permitted_iff ..),fun e failed => ?_⟩
    rcases Embed.step_error.mp failed with wrong | ⟨n,same,refused⟩
    · rw [selected] at wrong; contradiction
    · exact refusal refused
  · intro p cfg model commands
    dsimp only
    rw [← permitted_iff,Embed.startChecked_eq]
    cases h : Runtime.permit (Runtime.startOwned p cfg model commands).1
        (Runtime.startOwned p cfg model commands).2 with
    | error e =>
      refine ⟨by simp [Except.bind],?_⟩
      rintro r rfl
      exact refusal h
    | ok => exact ⟨by simp [Except.bind],by rintro r rfl; rfl⟩

private theorem ledger {σ μ : Type} {lim : Limits} {s : Runtime.State σ μ lim}
    (h : s.host.route.activation.size ≤ lim.activations) :
    ∃ records : List (UserActivation × Instant), records.length ≤ lim.activations ∧
      ∀ token time, s.host.route.activation.Recorded token time ↔ (token,time) ∈ records :=
  let ⟨records,size,all⟩ := s.host.route.activation.size_exact
  ⟨records,size ▸ h,all⟩

theorem embed_backlog_bounded : Spec.embed_backlog_bounded := by
  intro σ μ ε ρ lim p cfg model commands s log calls live began
  have fits := calls.fits began live
  exact ⟨fits.count,fits.bytes,ledger fits.activations⟩

theorem embed_backlog_progress : Spec.embed_backlog_progress := by
  intro σ μ ε ρ lim s input next selected
  constructor
  · intro after batch ok
    obtain ⟨j,same,_,_,deferred,_⟩ := Embed.step_packed ok
    rw [selected] at same
    cases same
    rw [deferred]
    exact Runtime.Native.Feed.run_progress .ordinary s.program s.state s.deferred (.input next)
  · intro count bytes activations messages subscriptions
    have ok := Runtime.Native.Feed.run_room .ordinary s.program s.state s.deferred (.input next)
      count bytes activations messages subscriptions
    exact Prod.exists.mp ((Embed.step_selected selected).mpr ((Runtime.permit_iff ..).mpr fun _ => ok))

theorem headless_admission : Spec.headless_admission := by
  intro σ μ ε ρ lim p mode e
  constructor
  · intro m input failed
    rw [Headless.send_eq] at failed
    obtain ⟨tail,final,path,⟨why,count,busy⟩ | ⟨size,refused⟩⟩ := Headless.exhausted_history failed
    · exact ⟨tail,final,path,Nat.le_of_eq count,.inl ⟨why,count,busy⟩⟩
    · exact ⟨tail,final,path,size,.inr ⟨refused,Runtime.allow_error refused⟩⟩
  · intro r input failed
    rw [Headless.Multi.send_eq] at failed
    cases first : Windows.step p r.machine input mode with
    | error err => rw [first] at failed; cases failed; exact .inl rfl
    | ok pair =>
      rw [first] at failed
      obtain ⟨tail,final,path,⟨why,count,busy⟩ | ⟨size,refused⟩⟩ :=
        Headless.Multi.exhausted_history (a := pair.1) (out := pair.2) failed
      · exact .inr ⟨_,_,tail,final,rfl,path,Nat.le_of_eq count,.inl ⟨why,count,busy⟩⟩
      · exact .inr ⟨_,_,tail,final,rfl,path,size,.inr ⟨refused,Windows.Machine.allow_error refused⟩⟩

theorem headless_backlog_bounded : Spec.headless_backlog_bounded := by
  intro σ μ ε ρ lim p
  constructor
  · intro cfg mode m calls live
    have fits := calls.fits m rfl live
    exact ⟨fits.count,fits.bytes,ledger fits.activations⟩
  · intro r calls live
    have fits := calls.fits r rfl live
    exact ⟨fits.count,fits.bytes,fun o w stored => ledger (fits.activations o w stored)⟩

end LeanGtk.Proofs
