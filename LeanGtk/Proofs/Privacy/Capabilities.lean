import LeanGtk.Proofs.Stability.X11Setup
import LeanGtk.Proofs.Privacy.SelectionObservation
import LeanGtk.Backend.X11.Scoped
import LeanGtk.Spec.Privacy.Capabilities

/-! # Restricted startup proofs (Plan.md §4.11 C-0, C-2, C-5, review/PLAN.md §1b) -/

namespace LeanGtk.Proofs
open Windows Windows.Restricted

variable {σ μ ε ρ : Type} {lim : Limits} {cfg : Profile}

/-- Check field authority before either restricted input adapter can enqueue a reply. -/
theorem profile_paste_input : Spec.profile_paste_input := by
  intro σ μ ε ρ lim cfg p mode o ticket text input
  constructor
  · intro denied
    constructor <;> intro m <;>
      simp [stepMachine,Restricted.step,input,pasteDenied,denied,bind,Except.bind,
        throw,throwThe,MonadExceptOf.throw]
  · intro grant m
    simp only [stepMachine,Restricted.step,input,pasteDenied,grant,↓reduceIte,Bool.false_eq_true,
      bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
    cases busy : m.busy <;> simp only [Bool.false_eq_true,↓reduceIte]
    · cases Windows.accept m (.pasted o ticket text) <;> rfl

private theorem clipboardCancel {m next : Machine σ μ ε ρ lim} {o : WindowRoster.Owner}
    (done : m.completeClipboard o none = .ok next) :
    next = {m with clipboard := none} ∧ next.todo = [] := by
  have idle : m.todo = [] := by simpa [Machine.busy] using (completeClipboard_ok done).1
  simp only [Machine.completeClipboard,bind,Except.bind,pure,Except.pure] at done
  split at done <;> try contradiction
  cases done
  exact ⟨rfl,idle⟩

private theorem pasteCancel {m next : Machine σ μ ε ρ lim} {o : WindowRoster.Owner}
    (done : m.completePaste o none = .ok next) :
    next = {m with clipboard := none} ∧ next.todo = [] := by
  simp only [Machine.completePaste,bind,Except.bind,pure,Except.pure] at done
  split at done <;> try contradiction
  split at done <;> try contradiction
  cases done
  exact clipboardCancel (by assumption)

/-- Denied text follows the existing checked cancellation path. -/
theorem profile_paste_completion : Spec.profile_paste_completion := by
  intro σ μ ε ρ lim cfg s o text result
  have same : result.map Session.machine = s.machine.completePaste o
      (if Capability.fieldPaste ∈ cfg.policy.grants then text else none) := by
    simp only [result,Session.completePaste,bind,Except.bind,pure,Except.pure]
    cases s.machine.completePaste o (if Capability.fieldPaste ∈ cfg.policy.grants then text else none) <;> rfl
  refine ⟨same,fun denied next ok => ?_⟩
  rw [ok,ite_eq_right denied] at same
  exact pasteCancel same.symm

/-- Ordinary callbacks require a read decision as well as the read grant. -/
theorem profile_clipboard_callback : Spec.profile_clipboard_callback := by
  intro σ μ ε ρ lim cfg s o msg result permitted
  let answer := match s.machine.clipboard with
    | some (_,{request := .clipboardRead _,..}) =>
      if Capability.clipboardRead ∈ cfg.policy.grants then msg else none
    | _ => none
  have same : result.map Session.machine = s.machine.completeClipboard o answer := by
    simp only [result,Session.completeClipboard,bind,Except.bind,pure,Except.pure]
    cases h : s.machine.completeClipboard o answer <;> rfl
  constructor
  · rintro ⟨grant,owner,⟨cmd,request⟩,reply,slot,eq⟩
    change request = _ at eq
    subst request
    rw [same]
    simp [answer,slot,grant]
  · intro denied
    have empty : answer = none := by
      unfold answer
      split
      · rename_i owner cmd reply slot
        split
        · rename_i grant
          exact absurd ⟨grant,owner,_,reply,slot,rfl⟩ denied
        · rfl
      · rfl
    rw [empty] at same
    refine ⟨same,fun next ok => ?_⟩
    rw [ok] at same
    exact clipboardCancel same.symm

-- Window dispatch uses the window itself as owner, without a scoped job key.
private theorem issue_class (a : Activation.State) (session : Lifecycle.Session μ)
    (u v : Commands.State μ lim) (cmd : Cmd μ ε) (r : Commands.Request μ ε)
    (h : Commands.issue a session none u cmd = some (v,r)) :
    Capability.request r = none ∨ Capability.request r = some (Capability.command cmd) := by
  cases cmd with
  | task job =>
    change (if h : u.jobs.length < lim.eventQueue then
      some ({u with
        nextTask := u.nextTask + 1,jobs := ⟨u.nextTask,none⟩ :: u.jobs,
        jobsBound := Nat.succ_le_of_lt h},Commands.Request.task u.nextTask job) else none) =
      some (v,r) at h
    split at h <;> cases h
    exact .inr rfl
  | after d msg =>
    change (match u.timers.after a.now d msg with
      | (timers,none) => some ({u with timers},Commands.Request.scheduled (a.now+d))
      | (_,some _) => none) = some (v,r) at h
    split at h <;> cases h
    exact .inr rfl
  | openDialog token request =>
    cases allowed : a.accepts lim token <;> cases valid : request.validTypes <;>
      simp only [Commands.issue,Cmd.check,Cmd.execute,DialogRequest.checkTypes,valid,allowed,
        Bool.false_eq_true,↓reduceIte] at h <;>
      cases h <;> first | exact .inl rfl | exact .inr rfl
  | clipboardWrite token _ | openURI token _ | notify token _ | removeNotification token _
  | startDrag token _ =>
    cases allowed : a.accepts lim token <;>
      simp only [Commands.issue,Cmd.check,Cmd.execute,allowed,Bool.false_eq_true,↓reduceIte] at h <;>
      cases h <;> first | exact .inl rfl | exact .inr rfl
  | _ =>
    simp only [Commands.issue,Cmd.check,Cmd.execute] at h
    try split at h
    all_goals cases h <;> exact .inr rfl

private theorem allowed_rules (cfg : Profile) (lim : Limits) :
    Rules cfg lim (Spec.Allowed (μ := μ) (ε := ε) cfg) := by
  constructor
  · intro e c h
    contradiction
  · intro grant ticket c h
    cases h
    exact grant
  · intro judge x auth grant c h
    change Capability.request x.2.request = some c at h
    rcases auth with ⟨r,_,u,v,ok⟩ | ⟨id,e,cmd,op⟩ | ⟨cmd,op⟩ | ⟨e,op⟩
    · rcases issue_class _ _ _ _ _ _ ok with eq | eq
      · rw [eq] at h; contradiction
      · rw [eq] at h
        cases h
        exact grant
    · rw [cmd] at grant
      rw [op] at h
      cases h
      exact grant
    · rw [cmd] at grant
      rw [op] at h
      cases h
      exact grant
    · rw [op] at h
      contradiction

private theorem channels (cfg : Profile) (out : Windows.Output μ ε)
    (task : out.cancelTasks.isEmpty = false → Capability.task ∈ cfg.policy.grants) :
    ∀ c ∈ (Capability.windows out).channels, c ∈ cfg.policy.grants := by
  intro c hc
  change c ∈ (if (!out.frames.isEmpty || !out.added.isEmpty || !out.removed.isEmpty ||
      !out.pointers.isEmpty) then [Capability.display] else []) ++
    (if !out.cancelTasks.isEmpty then [Capability.task] else []) ++
    (if (out.plan.frame || out.plan.wakeAt.isSome) then [Capability.scheduling] else []) ++
    (if out.exit.isSome then [Capability.shutdown] else []) at hc
  simp only [List.mem_append] at hc
  rcases hc with ((h | h) | h) | h
  · split at h <;> simp at h
    exact h.symm ▸ cfg.display
  · split at h <;> simp at h
    rename_i present
    exact h.symm ▸ task (by simpa using present)
  · split at h <;> simp at h
    exact h.symm ▸ cfg.scheduling
  · split at h <;> simp at h
    exact h.symm ▸ cfg.shutdown

/-- Preservation for any restricted budget with an authorized incoming slot. -/
theorem resume_allowed (p : Program σ μ ε ρ) (s : Session cfg σ μ ε ρ lim) (mode : Runtime.Mode μ)
    (slot : ∀ x ∈ s.machine.clipboard, Spec.Allowed cfg x.2) :
    let b := Restricted.resume p s mode
    Spec.HandoffAllowed cfg b.1.machine b.2 := by
  obtain ⟨h,cancels⟩ := resume_carries (allowed_rules cfg lim) p s mode slot
  exact ⟨h,channels _ _ cancels,fun _ _ => cfg.display⟩

/-- Task cancellation has an independent grant check at release. -/
theorem profile_cancellations : Spec.profile_cancellations := by
  intro μ ε cfg out
  by_cases h : Capability.task ∈ cfg.policy.grants <;> simp [release,h]

/-- Backend continuation is the same restricted budget. -/
theorem profile_resume_allowed : Spec.profile_resume_allowed := by
  intro σ μ ε ρ lim cfg p m mode slot
  obtain ⟨s,same,eq⟩ := resumeMachine_session cfg p m mode
  rw [eq]
  exact resume_allowed p s mode (by rw [same]; exact slot)

/-- Initial commands, serialized clipboard slot and publication channels. -/
theorem profile_start_allowed : Spec.profile_start_allowed := by
  intro σ μ ε ρ lim cfg p settings mode serialize s out ok
  obtain ⟨initial,empty,eq⟩ := start_resume ok
  have h := resume_allowed p initial mode (by simp [empty])
  rw [← eq] at h
  exact h

/-- The binding installed before display discovery uses checked startup. -/
theorem x11_profile_start_allowed : Spec.x11_profile_start_allowed := by
  intro σ μ ε ρ lim cfg p config name data mode now s out ok
  obtain ⟨fixed,profile,rt,pending,empty⟩ := X11.Multi.startRestricted_profile ok
  refine ⟨fixed,profile,rt,pending,empty,?_⟩
  intro t settings m first same launch
  rw [same] at launch
  obtain ⟨session,start,rfl⟩ := fixed.launch launch
  exact profile_start_allowed _ _ _ _ _ _ _ _ _ _ _ _ start

open X11.Multi

-- Cancellation is the task channel of the actual inventory.
private theorem ready {m : Machine σ μ ε ρ lim} {out : Windows.Output μ ε}
    (h : Spec.HandoffAllowed cfg m out) : Authority.Ready cfg m out := by
  refine ⟨h.1.1,h.1.2,fun someTasks => h.2.1 .task ?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  change Capability.task ∈ (if !out.cancelTasks.isEmpty then [Capability.task] else [])
  simp [someTasks]

/-- Validate all three production closures, without a model of the driver.
In particular input admission leaves the slot alone and can only prepend
diagnostics after the restricted continuation. -/
theorem configured_entries {s : X11.Multi.State σ μ ε ρ lim} {p : Program σ μ ε ρ}
    {mode : Runtime.Mode μ} (fixed : Configured s cfg p mode) : Authority.Entries cfg s := by
  refine ⟨?_,?_,?_⟩
  · intro settings m out call
    obtain ⟨session,start,rfl⟩ := fixed.launch call
    exact ready (profile_start_allowed _ _ _ _ _ _ _ _ _ _ _ _ start)
  · intro m slot
    rw [fixed]
    exact ready (profile_resume_allowed _ _ _ _ _ cfg p m mode slot)
  · intro m input t out slot call
    rw [fixed] at call
    obtain ⟨u,errors,a,_,same,eq,rfl⟩ := stepMachine_resume call
    have h := profile_resume_allowed σ μ ε ρ lim cfg p u mode (by rw [same]; exact slot)
    rw [eq] at h
    exact ready h

private theorem batch_profile {s : X11.Multi.State σ μ ε ρ lim} {p : Program σ μ ε ρ}
    {mode : Runtime.Mode μ} {b : Batch σ μ ε ρ lim} (fixed : Configured s cfg p mode)
    (same : b.1.bindings = s.bindings) (ok : Authority.BatchAllowed cfg b) :
    Spec.BatchProfile cfg p mode b := by
  refine ⟨⟨same.trans fixed,ok.1⟩,fun out mem => ?_⟩
  have h := ok.2 out mem
  exact ⟨h.1,channels _ _ h.2⟩

private theorem configured_profile {s : X11.Multi.State σ μ ε ρ lim} {p : Program σ μ ε ρ}
    {mode : Runtime.Mode μ} (fixed : Configured s cfg p mode) : s.profile? = some cfg :=
  congrArg (fun b => b.2.1) fixed

/-- No final-batch shortcut. Check the actual iterations, even if there are
multiple selection handoffs and a launch within the same quantum. -/
theorem x11_profile_step_allowed : Spec.x11_profile_step_allowed := by
  intro σ μ ε ρ lim cfg p mode s t i out active ok
  obtain ⟨fixed,slot⟩ := active
  have entry := configured_entries fixed
  obtain ⟨next,outputs⟩ := Authority.step_allowed entry slot ok
  refine ⟨⟨(step_bindings ok).trans fixed,next⟩,?_,step_trace ok,?_⟩
  · intro a mem
    have h := outputs a mem
    exact ⟨h.1,channels _ _ h.2⟩
  · intro xs trace e mem
    obtain ⟨before,after,first,last⟩ := trace.allowed entry slot mem
    exact ⟨batch_profile fixed before first,batch_profile fixed after last,
      trace.submission (configured_profile fixed) mem⟩

/-- No premise on the result of the enclosing turn. -/
theorem x11_profile_prefix_allowed : Spec.x11_profile_prefix_allowed := by
  intro σ μ ε ρ lim cfg p mode s i b active pre
  obtain ⟨fixed,slot⟩ := active
  obtain ⟨same,old⟩ := pre.allowed (configured_entries fixed) slot
  have before := batch_profile fixed same old
  refine ⟨before,fun r ok => ?_⟩
  have after := Authority.iteration_allowed (configured_entries before.1.1) old ok
  refine ⟨batch_profile fixed ((iteration_bindings ok).trans same) after,?_⟩
  intro sent
  obtain ⟨_,call⟩ := iteration_slot sent.1 ok
  obtain ⟨wire,rt,o,receipt,w,session,runtime,pending,idle,sub,done⟩ := clipboard_submitted call sent.2
  obtain ⟨cap,kind,grant⟩ := (submit_checked (configured_profile before.1.1) sub).1
  exact ⟨wire,rt,o,receipt,w,cap,session,runtime,pending,idle,sub,done,kind,grant⟩

private theorem authorized_report {out : Windows.Output μ ε} (allowed : Spec.ReportAllowed cfg out) :
    Spec.AuthorizedReport cfg out := by
  refine ⟨allowed,fun missing => ?_⟩
  have none (x) (mem : x ∈ out.records) (id job) (task : x.2.request = .task id job) : False := by
    apply missing
    apply allowed.1 x (by simpa using mem)
    change Capability.request x.2.request = some .task
    rw [task]
    rfl
  refine ⟨none,?_,?_⟩
  · apply List.filterMap_eq_nil_iff.mpr
    intro x mem
    have no := none x (by simpa using mem)
    dsimp only
    cases op : x.2.request <;> first | rfl | exact False.elim (no _ _ op)
  · apply Classical.byContradiction
    intro nonempty
    have present : out.cancelTasks.isEmpty = false := by simpa using nonempty
    apply missing
    apply allowed.2 .task
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    change Capability.task ∈ (if !out.cancelTasks.isEmpty then [Capability.task] else [])
    simp [present]

private theorem authorized_batch {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
    {b : Batch σ μ ε ρ lim} (allowed : Spec.BatchProfile cfg p mode b) :
    Spec.AuthorizedBatch cfg p mode b :=
  ⟨allowed.1,fun a mem => authorized_report (allowed.2 a mem)⟩

/-- Preserve occurrence order through the actual accumulated reports.
No lookup by task identifier or by the final clipboard slot is needed. -/
theorem profile_turns {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
    {s t : X11.Multi.State σ μ ε ρ lim} {reports : List (Windows.Output μ ε)}
    (start : Spec.ActiveProfile cfg p mode s) (run : Turns s reports t) :
    Spec.ActiveProfile cfg p mode t ∧ ∀ a ∈ reports, Spec.AuthorizedReport cfg a := by
  induction run with
  | refl => exact ⟨start,by simp⟩
  | step _ ok ih =>
    have safe := x11_profile_step_allowed _ _ _ _ _ _ _ _ _ _ _ _ ih.1 ok
    refine ⟨safe.1,fun a mem => ?_⟩
    rcases List.mem_append.mp mem with earlier | latest
    · exact ih.2 a earlier
    · exact authorized_report (safe.2.1 a (by simpa using latest))

private theorem profile_attempt {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
    {s : X11.Multi.State σ μ ε ρ lim} (active : Spec.ActiveProfile cfg p mode s)
    (i : X11.Multi.Input μ ρ) : Spec.ProfileAttempt cfg p mode s i := by
  refine ⟨?_,?_⟩
  · intro b pre
    obtain ⟨old,next⟩ := x11_profile_prefix_allowed _ _ _ _ _ _ _ _ _ _ _ active pre
    refine ⟨authorized_batch old,fun r call => ?_⟩
    obtain ⟨after,submission⟩ := next r call
    exact ⟨authorized_batch after,submission⟩
  · cases ok : X11.Multi.step s i with
    | error e =>
      intro xs t out trace
      have success := trace.1
      rw [ok] at success
      contradiction
    | ok result =>
      obtain ⟨t,out⟩ := result
      have safe := x11_profile_step_allowed _ _ _ _ _ _ _ _ _ _ _ _ active ok
      exact ⟨safe,fun a mem => authorized_report (safe.2.1 a mem)⟩

/-- The initial machine has no pending slot. Neither pacing nor pointer
sampling touches the program bindings or installs a runtime. Since the
finite run is arbitrary, its endpoint can be any prefix of a longer run. -/
theorem profile_handoff_allowed : Spec.profile_handoff_allowed := by
  intro σ μ ε ρ lim cfg p config name data mode now s out start
  obtain ⟨fixed,_,absent,_,empty,_⟩ :=
    x11_profile_start_allowed σ μ ε ρ lim cfg p config name data mode now s out start
  have active : Spec.ActiveProfile cfg p mode s :=
    ⟨fixed,by intro m hm; rw [absent] at hm; contradiction⟩
  refine ⟨empty,?_⟩
  intro initial reports final switches run
  have first : Spec.ActiveProfile cfg p mode initial := by
    rcases switches with rfl | ⟨paced,latched,rfl⟩
    · exact active
    · exact ⟨active.1,active.2⟩
  obtain ⟨live,history⟩ := profile_turns first run
  exact ⟨live,configured_profile live.1,history,profile_attempt live⟩

/-- Empty authorization, default budgets and a real idle discovery step. -/
theorem hello_startup_witness : Spec.hello_startup_witness := by
  intro fonts paced latched cfg
  let init := (startRestricted Hello.profile Hello.program cfg {} {} .ordinary 0).toOption.get (by rfl)
  let s := ((init.1.share false).pace paced).latch latched
  let b : Batch Bool (Update Bool) Empty Unit .default := (s,ByteArray.empty,#[],#[],[],#[])
  have ok : X11.Multi.step s .pump = completeBatch b := by
    change (forIn [:64] b (fun _ => iteration) >>= completeBatch) = _
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    change (forIn (0 :: List.range' 1 63) b (fun _ => iteration) >>= completeBatch) = _
    rw [List.forIn_cons]
    rfl
  let turn := (completeBatch b).toOption.get (by rfl)
  refine ⟨init.1,init.2,turn.1,turn.2,rfl,?_,rfl,ok.trans rfl,?_,?_,?_⟩
  · exact (x11_setup_request .default {} {} init.2.display rfl).2.2.1
  · cases paced <;> rfl
  · cases paced <;> rfl
  · cases paced <;> change 0 < Limits.default.displayReply <;> decide

private theorem hello_decision {r : Commands.Receipt μ ε} (allowed : Spec.Allowed Hello.profile r) :
    Spec.NoClipboardDecision r := by
  have read (reply) (eq : r.request = .clipboardRead reply) : False := by
    apply (show Capability.clipboardRead ∉ Hello.profile.policy.grants by decide)
    apply allowed
    change Capability.request r.request = _
    rw [eq]; rfl
  have paste (ticket) (eq : r.request = .fieldPaste ticket) : False := by
    apply (show Capability.fieldPaste ∉ Hello.profile.policy.grants by decide)
    apply allowed
    change Capability.request r.request = _
    rw [eq]; rfl
  have write (token text) (eq : r.request = .privileged token (.clipboardWrite text)) : False := by
    apply (show Capability.clipboardWrite ∉ Hello.profile.policy.grants by decide)
    apply allowed
    change Capability.request r.request = _
    rw [eq]; rfl
  refine ⟨read,paste,write,?_⟩
  cases eq : r.request with
  | clipboardRead _ => exact (read _ eq).elim
  | fieldPaste _ => exact (paste _ eq).elim
  | privileged token op =>
    cases op <;> first | exact ⟨rfl,fun _ _ => rfl⟩ | exact (write _ _ eq).elim
  | _ => exact ⟨rfl,fun _ _ => rfl⟩

/-! ## The same for every restricted launch -/

section Launches

open Windows.Restricted.Scoped (Access)

variable {access : Access μ} {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
  {s t : X11.Multi.State σ μ ε ρ lim}

private theorem installed_congr (h : Spec.Installed access cfg p mode s)
    (same : t.bindings = s.bindings) : Spec.Installed access cfg p mode t := by
  cases access <;> exact same.trans h

private theorem installed_entries (h : Spec.Installed access cfg p mode s) :
    Authority.Entries cfg s := by
  cases access with
  | classOnly => exact configured_entries h
  | «scoped» config => exact ScopedSlot.Bound.entries h

/-- The profile of the backend is the one of the launch. -/
theorem installed_profile (h : Spec.Installed access cfg p mode s) : s.profile? = some cfg := by
  cases access <;> exact congrArg (fun b => b.2.1) h

/-- What a launch leaves before the display answers. -/
theorem launch_installed {config : X11.Backend.Config μ lim} {name data : ByteArray} {now : Instant}
    {out : X11.Multi.Output μ ε} (ok : startProfile cfg access p config name data mode now = .ok (s,out)) :
    Spec.Installed access cfg p mode s ∧ s.session = none ∧ s.runtime = none ∧ s.awaiting = false ∧
      out.outputs = #[] := by
  cases access with
  | classOnly =>
    obtain ⟨fixed,_,absent,idle,empty⟩ := startRestricted_profile ok
    exact ⟨fixed,(multi_callbacks_fixed (.restricted ok)).wire,absent,idle,empty⟩
  | «scoped» config =>
    obtain ⟨tied,_,wire,idle,absent⟩ :=
      ScopedSlot.started (k := ⟨cfg,p,config,mode⟩) ok false false false
    exact ⟨tied.bindings,wire,absent,idle,startScoped_reports ok⟩

private theorem launch_batch {b : Batch σ μ ε ρ lim} (h : Spec.Installed access cfg p mode s)
    (same : b.1.bindings = s.bindings) (ok : Authority.BatchAllowed cfg b) :
    Spec.LaunchBatch access cfg p mode b :=
  ⟨⟨installed_congr h same,ok.1⟩,fun a mem => authorized_report ⟨(ok.2 a mem).1,channels _ _ (ok.2 a mem).2⟩⟩

private theorem transfer_allowed {e : Edge σ μ ε ρ lim} (profile : e.1.1.profile? = some cfg)
    (ok : iteration e.1 = .ok e.2) : Spec.TransferAllowed cfg e := by
  intro idle began
  obtain ⟨wire,rt,m,o,r,w,session,runtime,slot,same,sub,after,now⟩ := SlotStart.iterated ok idle began
  obtain ⟨cap,kind,grant⟩ := (submit_checked profile sub).1
  exact ⟨wire,rt,m,o,r,w,cap,session,runtime,slot,same,sub,after,now,kind,grant⟩

private theorem launch_attempt (active : Spec.ActiveLaunch access cfg p mode s)
    (i : X11.Multi.Input μ ρ) : Spec.LaunchAttempt access cfg p mode s i := by
  obtain ⟨fixed,slot⟩ := active
  have entry := installed_entries fixed
  refine ⟨fun b pre => ?_,?_⟩
  · obtain ⟨same,old⟩ := pre.allowed entry slot
    have here := installed_congr fixed same
    exact ⟨launch_batch fixed same old,fun r ok =>
      ⟨launch_batch here (iteration_bindings ok) (Authority.iteration_allowed (installed_entries here) old ok),
        transfer_allowed (installed_profile here) ok⟩⟩
  · cases ok : X11.Multi.step s i with
    | error e =>
      intro xs t out trace
      have success := trace.1
      rw [ok] at success
      contradiction
    | ok result =>
      obtain ⟨t,out⟩ := result
      obtain ⟨next,outputs⟩ := Authority.step_allowed entry slot ok
      refine ⟨⟨installed_congr fixed (step_bindings ok),next⟩,fun a mem => authorized_report
        ⟨(outputs a mem).1,channels _ _ (outputs a mem).2⟩,step_trace ok,fun xs trace e mem => ?_⟩
      obtain ⟨before,after,first,last⟩ := trace.allowed entry slot mem
      obtain ⟨_,_,_,_,run,_⟩ := trace
      exact ⟨launch_batch fixed before first,launch_batch fixed after last,
        transfer_allowed (installed_profile (installed_congr fixed before)) (run.member mem).1⟩

private theorem launch_turns {reports : List (Windows.Output μ ε)}
    (start : Spec.ActiveLaunch access cfg p mode s) (run : Turns s reports t) :
    Spec.ActiveLaunch access cfg p mode t ∧ ∀ a ∈ reports, Spec.AuthorizedReport cfg a := by
  induction run with
  | refl => exact ⟨start,by simp⟩
  | step _ ok ih =>
    obtain ⟨⟨fixed,slot⟩,old⟩ := ih
    obtain ⟨next,outputs⟩ := Authority.step_allowed (installed_entries fixed) slot ok
    refine ⟨⟨installed_congr fixed (step_bindings ok),next⟩,fun a mem => ?_⟩
    rcases List.mem_append.mp mem with earlier | latest
    · exact old a earlier
    · have h := outputs a (by simpa using latest)
      exact authorized_report ⟨h.1,channels _ _ h.2⟩

/-- One proof for both ways to decide about the clipboard: only the callbacks differ, and both sets
keep to the profile. -/
theorem launch_handoff_allowed : Spec.launch_handoff_allowed := by
  intro σ μ ε ρ lim cfg access p config name data mode now s out start
  obtain ⟨fixed,_,absent,_,empty⟩ := launch_installed start
  refine ⟨empty,fun initial reports final switches run => ?_⟩
  have first : Spec.ActiveLaunch access cfg p mode initial := by
    have none : Authority.Slot cfg s := by intro m hm; rw [absent] at hm; contradiction
    rcases switches with rfl | ⟨paced,latched,rfl⟩
    · exact ⟨fixed,none⟩
    · exact ⟨installed_congr fixed rfl,none⟩
  obtain ⟨live,history⟩ := launch_turns first run
  exact ⟨live,installed_profile live.1,history,launch_attempt live⟩

/-- The launch and the first turn do not depend on the access. -/
theorem hello_launch_witness : Spec.hello_launch_witness := by
  intro access fonts paced latched
  cases access with
  | classOnly => exact hello_startup_witness fonts paced latched
  | «scoped» config =>
    intro cfg
    let init := (startScoped Hello.profile config Hello.program cfg {} {} .ordinary 0).toOption.get (by rfl)
    let s := ((init.1.share false).pace paced).latch latched
    let b : Batch Bool (Update Bool) Empty Unit .default := (s,ByteArray.empty,#[],#[],[],#[])
    have ok : X11.Multi.step s .pump = completeBatch b := by
      change (forIn [:64] b (fun _ => iteration) >>= completeBatch) = _
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      change (forIn (0 :: List.range' 1 63) b (fun _ => iteration) >>= completeBatch) = _
      rw [List.forIn_cons]
      rfl
    let turn := (completeBatch b).toOption.get (by rfl)
    refine ⟨init.1,init.2,turn.1,turn.2,rfl,?_,rfl,ok.trans rfl,?_,?_,?_⟩
    · exact (x11_setup_request .default {} {} init.2.display rfl).2.2.1
    · cases paced <;> rfl
    · cases paced <;> rfl
    · cases paced <;> change 0 < Limits.default.displayReply <;> decide

private theorem hello_state (active : Spec.ActiveLaunch access Hello.profile p mode s) :
    Spec.NoClipboardState s := by
  refine ⟨fun rt runtime x mem => hello_decision (active.2 rt runtime x mem),?_⟩
  intro wire rt o r w submitted
  obtain ⟨⟨cap,found,grant⟩,begun⟩ := submit_checked (installed_profile active.1) submitted
  have none := (hello_decision (r := r) (fun c eq => by
    cases Option.some.inj (found.symm.trans eq)
    exact grant)).2.2.2.2
  simp only [beginSelection,bind,Except.bind,none] at begun
  split at begun <;> contradiction

private theorem hello_records {a : Windows.Output μ ε} (h : Spec.AuthorizedReport Hello.profile a) :
    ∀ x ∈ a.records, Spec.NoClipboardDecision x.2 :=
  fun x mem => hello_decision (h.1.1 x (Array.mem_toList_iff.mpr mem))

private theorem hello_batch {b : Batch σ μ ε ρ lim}
    (h : Spec.LaunchBatch access Hello.profile p mode b) : Spec.NoClipboardBatch b :=
  ⟨hello_state h.1,fun a mem => hello_records (h.2 a mem)⟩

private theorem hello_edge {e : Edge σ μ ε ρ lim} (old : Spec.NoClipboardState e.1.1)
    (call : iteration e.1 = .ok e.2) : Spec.NoClipboardEdge e := by
  have noCall : ∀ wire rt o r w, ¬ Spec.SelectionCall e.1.1 wire rt o r w := by
    rintro wire rt o r w ⟨_,_,_,_,_,submitted⟩
    exact old.2 _ _ _ _ _ submitted
  refine ⟨?_,noCall,?_⟩
  · intro sent
    obtain ⟨_,_,_,_,_,ok⟩ := (selection_observation _ _ _ _ _ e call).1.mp sent
    exact noCall _ _ _ _ _ ok
  · rintro wire rt o r w _ runtime slot ⟨win,_,operation⟩
    have none := (old.1 rt runtime (o,r) (Option.mem_def.mpr slot)).2.2.2.2
    dsimp only at none operation
    simp only [none,Except.ok.injEq,reduceCtorEq,false_and,exists_false,false_or] at operation

private theorem hello_idle {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    (old : Spec.NoClipboardState b.1) (idle : b.1.awaiting = false) (call : iteration b = .ok r) :
    r.value.1.awaiting = false := by
  cases after : r.value.1.awaiting with
  | false => rfl
  | true =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,sub,_⟩ := SlotStart.iterated call idle after
    exact absurd sub (old.2 _ _ _ _ _)

private theorem hello_before (active : Spec.ActiveLaunch access Hello.profile p mode s)
    (idle : s.awaiting = false) {i : X11.Multi.Input μ ρ} {b : Batch σ μ ε ρ lim}
    (pre : Before s i b) : b.1.awaiting = false := by
  have safe := (launch_attempt active i).1
  induction pre with
  | start got =>
    exact Bool.eq_false_iff.mpr fun wait => by
      rw [SlotStart.admitted got wait] at idle; contradiction
  | more run call ih => exact hello_idle (hello_state (safe _ run).1.1) ih call

private theorem hello_last (active : Spec.ActiveLaunch access Hello.profile p mode s)
    (idle : s.awaiting = false) {i : X11.Multi.Input μ ρ} {n : Nat} {b last : Batch σ μ ε ρ lim}
    {xs : List (Edge σ μ ε ρ lim)} (run : Iterations n b xs last) (pre : Before s i b) :
    last.1.awaiting = false := by
  induction run with
  | empty => exact hello_before active idle pre
  | stop ok =>
    exact hello_idle (hello_state ((launch_attempt active i).1 _ pre).1.1)
      (hello_before active idle pre) ok
  | more ok _ ih => exact ih (pre.more ok)

private theorem hello_step (active : Spec.ActiveLaunch access Hello.profile p mode s)
    (idle : s.awaiting = false) {i : X11.Multi.Input μ ρ} {out : X11.Multi.Output μ ε}
    (ok : X11.Multi.step s i = .ok (t,out)) : t.awaiting = false := by
  obtain ⟨_,_,got,last,run,done⟩ := (step_trace ok).choose_spec
  exact (ClaimFrame.complete done).2.2.2.2.2.1.trans (hello_last active idle run (.start got))

private theorem hello_turns {reports : List (Windows.Output μ ε)}
    (active : Spec.ActiveLaunch access Hello.profile p mode s) (idle : s.awaiting = false)
    (run : Turns s reports t) : t.awaiting = false := by
  induction run with
  | refl => exact idle
  | step old ok ih => exact hello_step (launch_turns active old).1 ih ok

/-- Every reachable state comes from the installed profile. Inspect
intermediate accumulator states even on inputs that fail before return. -/
theorem hello_launch_no_clipboard : Spec.hello_launch_no_clipboard := by
  intro lim access config name data mode now s out start
  obtain ⟨empty,run⟩ := launch_handoff_allowed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ start
  refine ⟨empty,?_⟩
  intro initial reports final switches turns
  obtain ⟨active,_,history,attempt⟩ := run initial reports final switches turns
  have first := (run initial [] initial switches (.refl _)).1
  have fresh : initial.awaiting = false := by
    have idle := (launch_installed start).2.2.2.1
    rcases switches with rfl | ⟨paced,latched,rfl⟩ <;> exact idle
  have idle := hello_turns first fresh turns
  refine ⟨hello_state active,idle,fun a mem => hello_records (history a mem),?_⟩
  intro i
  have safe := attempt i
  constructor
  · intro b pre
    obtain ⟨old,more⟩ := safe.1 b pre
    have quiet := hello_before active idle pre
    exact ⟨hello_batch old,quiet,fun r call => ⟨hello_batch (more r call).1,
      hello_idle (hello_state old.1) quiet call,hello_edge (hello_state old.1) call⟩⟩
  · intro xs t next trace
    have done := safe.2
    rw [trace.1] at done
    refine ⟨hello_state done.1,hello_step active idle trace.1,
      fun a mem => hello_records (done.2.1 a mem),?_⟩
    intro e mem
    have before := (done.2.2.2 xs trace e mem).1.1
    obtain ⟨_,_,_,_,iterations,_⟩ := trace
    exact hello_edge (hello_state before) (iterations.member mem).1

/-- The class-only launch is one of the two. -/
theorem hello_no_clipboard : Spec.hello_no_clipboard := by
  intro lim config name data mode now s out start
  obtain ⟨empty,run⟩ :=
    hello_launch_no_clipboard lim .classOnly config name data mode now s out start
  refine ⟨empty,fun initial reports final switches turns => ?_⟩
  obtain ⟨state,_,history,attempt⟩ := run initial reports final switches turns
  refine ⟨state,history,fun i => ⟨fun b pre => ?_,fun xs t next trace => ?_⟩⟩
  · obtain ⟨old,_,more⟩ := (attempt i).1 b pre
    exact ⟨old,fun r call => ⟨(more r call).1,(more r call).2.2⟩⟩
  · obtain ⟨state,_,rest⟩ := (attempt i).2 xs t next trace
    exact ⟨state,rest⟩

end Launches

end LeanGtk.Proofs
