import LeanGtk.Spec.Security.ActivationHistory
import LeanGtk.Proofs.Security.WaylandClipboard
import LeanGtk.Proofs.Security.MenuActivation
import LeanGtk.Proofs.Correctness.MacMenuChoice
import LeanGtk.Proofs.Correctness.MacMenuDelivery
import LeanGtk.Proofs.Correctness.WindowRuntime
import LeanGtk.Proofs.Security.PortalDispatch

/-! # Projection and the host history gap (Plan.md §4.11 C-1, §4.7 V-10) -/

namespace LeanGtk.Proofs
open Windows WindowRoster

private theorem hostFields {σ μ ε ρ : Type} {lim : Limits}
    {m next : Machine σ μ ε ρ lim} {change : History.Change μ lim}
    (h : History.Between m change next) :
    next.state.model = m.state.model ∧ next.state.declared = m.state.declared ∧
    next.state.cfg.context.scale = m.state.cfg.context.scale ∧ next.waiting = m.waiting ∧
    (next.clipboard = m.clipboard ∨ next.clipboard = none) := by
  cases h with
  | clipboard ok =>
    obtain ⟨_,eq,wait,slot⟩ := completeClipboard_ok ok
    rw [eq]
    exact ⟨rfl,rfl,rfl,wait,.inr slot⟩
  | paste ok =>
    obtain ⟨_,eq,wait,_,slot,_⟩ := completePaste_ok ok
    rw [eq]
    exact ⟨rfl,rfl,rfl,wait,.inr slot⟩
  | drop ok =>
    obtain ⟨_,targets,msg,found,delivered,_⟩ := Machine.fileDrop_queued _ _ _ _ ok
    simp [Machine.fileDrop,found,delivered] at ok
    subst next
    exact ⟨rfl,rfl,rfl,rfl,.inl rfl⟩
  | drive | interrupt => exact ⟨rfl,rfl,rfl,rfl,.inl rfl⟩
  | discard => exact ⟨rfl,rfl,rfl,rfl,.inr rfl⟩

private theorem noSlot {α : Type} {a b : Option α} (h : b = a ∨ b = none) :
    (if a = none then b.toList else []) = [] := by
  rcases h with h | h <;> rw [h] <;> cases a <;> simp

/-- Ordinary histories preserve all three transcripts of the older run (V-10, C-1). -/
theorem window_history_projection : Spec.window_history_projection := by
  intro σ μ ε ρ lim p cfg mode serialize m entries run
  induction run with
  | start ok =>
    simp [History.Entry.report?,History.Entry.slots]
    exact .start (cfg := cfg) (serialize := serialize) ok
  | @step m entries i next out _ ok ih =>
    simp [History.Entry.report?,History.Entry.slots]
    simpa using Windows.Run.step (input := i) ih ok
  | @resume m entries next out _ ok ih =>
    have turn := Windows.Run.resume ih
    change Windows.resume p m mode = (next,out) at ok
    rw [ok] at turn
    simpa [History.Entry.report?,History.Entry.slots] using turn
  | host _ ok ih =>
    obtain ⟨model,declared,scale,wait,slot⟩ := hostFields ok
    simpa [History.Entry.report?,History.Entry.slots,List.filterMap_cons,noSlot slot] using
      Windows.Run.host ih model declared scale wait slot
  | @rejected m entries failure _ _ ih =>
    have slots := noSlot (a := m.clipboard) (b := m.clipboard) (.inl rfl)
    simpa [History.Entry.report?,History.Entry.slots,List.filterMap_cons,slots] using ih

/-- Host-only changes cannot mint, advance time or change a lifetime (C-1). -/
theorem window_host_ledgers : Spec.window_host_ledgers := by
  intro σ μ ε ρ lim profile p cfg mode serialize m entries run
  induction run with
  | start ok => simp
  | step _ _ ih | resume _ _ ih | rejected _ _ ih =>
    intro e mem
    rcases List.mem_append.mp mem with earlier | last
    · exact ih e earlier
    · obtain rfl := List.mem_singleton.mp last
      simp
  | host _ ok ih =>
    intro e mem
    rcases List.mem_append.mp mem with earlier | last
    · exact ih e earlier
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨fun _ _ => ⟨_,rfl,ok.keeps⟩,fun _ eq => nomatch eq⟩

/-- The old host rule permits a fresh accepted token without an input (C-1). -/
theorem window_host_counterexample : Spec.window_host_counterexample := by
  intro σ μ ε ρ lim p cfg mode serialize m entries run o w found chosen edited next
  have old := window_history_projection p cfg mode serialize m entries run
  obtain ⟨issued,tok,mint,_,_,accepted⟩ := w.host.route.activation.choose_minted lim .mouse rfl
  have stored : History.ledger? next o = some chosen.1 := by
    simp only [History.ledger?,next,Std.HashMap.getElem?_insert_self,Option.map_some]
    rfl
  have changed : History.ledger? next o ≠ History.ledger? m o := by
    rw [stored,History.ledger?,found,Option.map_some]
    intro eq
    have same := congrArg Activation.State.issued (Option.some.inj eq)
    change (w.host.route.activation.choose .mouse).1.issued = w.host.route.activation.issued at same
    rw [issued] at same
    exact Nat.succ_ne_self _ same
  exact ⟨⟨tok,mint,accepted⟩,stored,changed,.host old rfl rfl rfl rfl (.inl rfl),
    fun _ h => changed (h.keeps.2.2.2 o)⟩

/-- Cut the actual run at the last selected call, then apply freshness there. -/
theorem window_history_prefix : Spec.window_history_prefix := by
  intro σ μ ε ρ lim profile p cfg mode serialize m entries run pre last h
  suffices r : History.Run profile p cfg mode serialize last.result (pre ++ [last]) from
    ⟨r,r.fresh⟩
  induction run with
  | @start m out ok =>
    change pre ++ [last] <+: [] ++ [⟨none,.start out,m⟩] at h
    rw [List.prefix_concat_iff,List.append_singleton_inj] at h
    rcases h with ⟨rfl,rfl⟩ | short
    · exact .start ok
    · simp at short
  | step prior ok ih =>
    rw [List.prefix_concat_iff,List.append_singleton_inj] at h
    rcases h with ⟨rfl,rfl⟩ | short
    · exact .step prior ok
    · exact ih short
  | resume prior ok ih =>
    rw [List.prefix_concat_iff,List.append_singleton_inj] at h
    rcases h with ⟨rfl,rfl⟩ | short
    · exact .resume prior ok
    · exact ih short
  | host prior ok ih =>
    rw [List.prefix_concat_iff,List.append_singleton_inj] at h
    rcases h with ⟨rfl,rfl⟩ | short
    · exact .host prior ok
    · exact ih short
  | rejected prior ok ih =>
    rw [List.prefix_concat_iff,List.append_singleton_inj] at h
    rcases h with ⟨rfl,rfl⟩ | short
    · exact .rejected prior ok
    · exact ih short

/-- Locate each accepted mint in the concrete input and output of its call. -/
theorem live_ledger_replay : Spec.live_ledger_replay := by
  intro σ μ ε ρ lim profile p cfg mode serialize m entries run
  refine ⟨run.fresh.replayed,?_⟩
  intro o w stored
  have hit : History.ledger? m o = some w.host.route.activation := by
    rw [History.ledger?,stored]
    rfl
  refine ⟨run.ledger_eq hit,run.fresh.stored o _ hit,?_⟩
  intro token
  rw [run.accepts_iff_validated hit]
  constructor
  · rintro ⟨t,valid,lo,hi⟩
    obtain ⟨pos,issue⟩ := History.mint_position valid.mint
    exact ⟨t,valid,lo,hi,pos,issue,run.issued_event issue⟩
  · rintro ⟨t,valid,lo,hi,_⟩
    exact ⟨t,valid,lo,hi⟩

/-- Positions across prefixes may differ in their future calls only. -/
theorem serial_unique_across_windows : Spec.serial_unique_across_windows := by
  intro σ μ ε ρ lim profile p cfg mode serialize m entries run
  constructor
  · intro o token t hit
    exact ⟨run.minted_below hit,History.mint_position hit⟩
  intro left right lp rp o q a b t u pos other first second eq
  obtain ⟨addr,tok,time,before,call,l,e,r⟩ := run.unique_prefix lp rp first second eq
  exact ⟨addr,tok,time,before,call,l,e,r,by unfold History.Position.eventIndex; rw [l]⟩

/-- Extend the issuing prefix to compare against the current stored target. -/
theorem window_mint_scope : Spec.window_mint_scope := by
  intro σ μ ε ρ lim profile p cfg mode serialize m entries run earlier sub
  intro o token t pos issue target w stored
  obtain ⟨tail,rfl⟩ := sub
  rw [run.stored_activation stored]
  exact run.mint_scope (issue.append tail).mint target

open Driver.XHost.Source

-- Recover the ordinary authority check at the exact output selected
-- by the FIFO witness. A launch runs its first budget on the seed.
private theorem report_authority {σ μ ε ρ : Type} {lim : Limits} {p : Program σ μ ε ρ}
    {mode : Runtime.Mode μ} {cfg : Runtime.Config μ lim} {m : Machine σ μ ε ρ lim}
    {entries : List (History.Entry σ μ ε ρ lim)}
    (run : History.Run none p cfg mode true m entries) :
    ∀ entry ∈ entries, ∀ report, entry.report? = some report →
      ∃ input, entry.budget? p cfg true = some input ∧
        Spec.WindowAuthority p input report.records.toList := by
  induction run with
  | @start initial out launched =>
    intro entry mem report observed
    cases List.mem_singleton.mp mem
    cases Option.some.inj observed
    rw [History.launch_seed] at launched
    cases seed : History.seed p cfg true with
    | error e => rw [seed] at launched; contradiction
    | ok input =>
      rw [seed] at launched
      have turn : Windows.resume p input mode = (initial,out) := Except.ok.inj launched
      have checked := (window_runtime_authority σ μ ε ρ lim mode p input).1
      rw [turn] at checked
      exact ⟨input,by simp [History.Entry.budget?,seed,Except.toOption],checked⟩
  | @step old prior i next out _ stepped ih =>
    intro entry mem report observed
    rcases List.mem_append.mp mem with prev | last
    · exact ih _ prev _ observed
    cases List.mem_singleton.mp last
    cases Option.some.inj observed
    obtain ⟨input,_,accepted,_,checked,_⟩ :=
      (window_runtime_authority σ μ ε ρ lim mode p old).2.2 i next out stepped
    exact ⟨input,by simp [History.Entry.budget?,accepted,Except.toOption],checked⟩
  | @resume old prior next out _ resumed ih =>
    intro entry mem report observed
    rcases List.mem_append.mp mem with prev | last
    · exact ih _ prev _ observed
    cases List.mem_singleton.mp last
    cases Option.some.inj observed
    change Windows.resume p old mode = (next,out) at resumed
    have checked := (window_runtime_authority σ μ ε ρ lim mode p old).1
    rw [resumed] at checked
    exact ⟨old,rfl,checked⟩
  | host _ _ ih | rejected _ _ ih =>
    intro entry mem report observed
    rcases List.mem_append.mp mem with prev | last
    · exact ih _ prev _ observed
    cases List.mem_singleton.mp last
    cases observed

/-- Trace an observed portal start and a submitted clipboard claim to
the validated input in the same owner's installed history (C-0, C-1). -/
theorem handoff_has_mint : Spec.handoff_has_mint := by
  constructor
  · intro σ μ ε ρ p mode config name data now address complete uid requested available vsync
      latching first bus x out stop current host ready scheduled sample bytes msg initial
      openBus start path live observed time
    obtain ⟨settings,entries,past,earlier,suffix,prior,u,o,d,job,req,w,proof,h,headers,
      body,serial,m,cfg,window,issued,settled,rfl,run,check,found,prepared,cmd,request,matched,
      _,_,valid,_,_,_⟩ :=
      portal_handoff_has_mint requested available vsync latching openBus start path live observed
    obtain ⟨other,origin,r,_,before,alive,_,asked,_,_,_,_,firstByte,accepted⟩ :=
      portal_emit σ μ ε .default prior.model u.windows u.now d h.emitted
    cases Option.some.inj (h.batch.previous.symm.trans before)
    have token := (Commands.Request.privileged.inj (asked.symm.trans request)).1
    rw [token] at accepted
    obtain ⟨currentJob,win,currentReq,held,liveNow,preparedNow,_,mintAt⟩ :=
      portal_first_byte σ μ ε .default bus.pump.model m.state time check
    cases Option.some.inj (h.retained.symm.trans held)
    cases Option.some.inj (found.symm.trans liveNow)
    cases Portal.Dispatch.prepare_unique prepared preparedNow
    obtain ⟨stamp,mint,lo,hi,deadline⟩ :=
      mintAt _ (Portal.Dispatch.History.live_replay run found).1
    have same := valid.mint.same_time ((Portal.Dispatch.History.mint_iff ..).mp mint)
    cases same
    refine ⟨cfg,entries,past,earlier,suffix,prior,u,o,d,job,req,w,m,window,issued,
      proof,h,?_,cmd,request,h.emitted,firstByte,⟨origin,alive,accepted⟩,
      settled,run,h.retained,found,prepared,matched,h.pending,headers,body,h.batch.data,
      serial,by rw [serial]; exact h.tracked,check,valid,mint,lo,hi,deadline,?_⟩
    · obtain ⟨_,_,_,_,pre,entry,post,front,back,_,input,report,split,_,budget,reported,
        order,_⟩ := h.source
      have mem : entry ∈ entries := by rw [split]; simp
      have inside : (job.owner,job.receipt) ∈ report.records.toList := by rw [order]; simp
      obtain ⟨source,chosen,authority⟩ := report_authority run entry mem report reported
      obtain ⟨_,route,judge,approved⟩ :=
        (authority (job.owner,job.receipt) inside).2 req.token req.operation request
      exact ⟨entry,mem,source,report,route,chosen,reported,inside,judge,approved⟩
    · exact fun _ late => Driver.Loop.portals_expired observed.link proof.hooks h.call_pending
        proof.history h.retained request valid late
  · intro σ μ ε ρ lim p mode cfg name data now profile ime s out requested available paced
      latched seen edges final opened initial execution edge mem sent owner receipt token op
      observed ask state time
    obtain ⟨after,entries,path⟩ := X11.Multi.Iteration.multi_execution_history
      (opened.host requested available paced latched) execution
    obtain ⟨earlier,settings,wire,m,next,pre,run,hit,session,runtime,tag,text,activation,
      payload,issued,opEq,origin,alive,stored,accepted,valid,lo,hi,exactText,encoded,submit⟩ :=
      X11.Multi.SlotTransfer.path_privileged path mem sent observed ask
    exact ⟨after,entries,earlier,settings,wire,m,next,text,activation,payload,issued,path,
      pre,run,hit,session,runtime,tag,opEq,origin.2.1,origin,alive,stored,accepted,valid,
      lo,hi,exactText,encoded,submit⟩

/-- A protocol reply cannot stand in for an application emission, and
every such emission satisfies the observation (C-0, C-1). -/
theorem portal_handoff_coverage : Spec.portal_handoff_coverage := by
  intro σ μ ε ρ p mode config name data now address complete uid requested available vsync
    latching first bus x out stop current host ready scheduled bytes offset initial
    openBus start path live link work
  obtain ⟨_,settings,entries,past,proof,handoff,classify⟩ :=
    portal_attempt_history requested available vsync latching openBus start path live link work
  refine ⟨settings,entries,past,proof,handoff,?_,classify,fun err closed =>
    (write_refused (current := current) host scheduled bytes offset err closed).2.2.1⟩
  constructor
  · rintro ⟨msg,observed⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,h,_⟩ := classify msg observed
    exact ⟨_,_,_,_,_,_,_,_,_,h⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,h⟩
    obtain ⟨msg,seen,_⟩ := h.observed
    exact ⟨msg,seen⟩

/-- Read the exact machine at the end of the admitted prefix, before
considering the success or failure of the current wire call (C-0, C-1). -/
theorem clipboard_handoff_prefix : Spec.clipboard_handoff_prefix := by
  intro σ μ ε ρ lim p mode cfg name data now profile ime s out requested available paced
    latched seen edges final opened initial execution i b pre kind fresh owner receipt token op
    observed ask
  obtain ⟨before,entries,path⟩ := X11.Multi.Iteration.multi_execution_history
    (opened.host requested available paced latched) execution
  obtain ⟨a,xs,after,edits,_,acc,_⟩ := path.admitted pre
  obtain ⟨wire,m,o,r,selected⟩ := X11.Multi.SlotTransfer.selected kind
  rw [selected.runtime,Option.bind_some,selected.slot] at observed
  cases observed
  obtain ⟨settings,rfl,run⟩ := X11.Multi.RuntimeBudget.recorded_run acc.history selected.runtime
  obtain ⟨text,eq,origin⟩ := X11.Multi.SlotTransfer.write_origin run selected.slot ask
  refine ⟨before,entries,a,xs,edits,settings,wire,m,text,path,acc,run,selected,eq,origin,?_⟩
  cases call : b.1.submit wire m owner receipt with
  | error e => exact .inr ⟨e,rfl,X11.Multi.SlotTransfer.submit_failed call⟩
  | ok next =>
    obtain ⟨t,iteration,session,_,_,waiting⟩ := selected.install (b := b) fresh call
    have hit : X11.Multi.SlotTransfer.Handoff b.1 wire m owner receipt next :=
      ⟨selected,fresh,(X11.Multi.SlotTransfer.submit_iff.mp call).1,
        (X11.Multi.SlotTransfer.submit_iff.mp call).2⟩
    exact .inl ⟨next,_,rfl,iteration,⟨kind,waiting⟩,session,hit.privileged run ask⟩

/-- C-1. Take the actual next result and recover the validator batch before
applying the constructive issuance direction. -/
theorem single_token_history : Spec.single_token_history := by
  intro σ μ ε ρ lim p cfg mode model initial s out entries run
  refine ⟨run.accepts_iff_validated,?_⟩
  intro idle raw before after event position genuine
  have events := (Runtime.History.step_actions mode p s (.native raw) out.retryCommands).2.1
  exact run.native idle raw rfl (events.trans position) genuine

/-- C-0, C-1. Pair the live prefix witness with the command position in
the entire run, preserving even the unconsumed retry suffix. -/
theorem single_receipt_history : Spec.single_receipt_history := by
  intro σ μ ε ρ lim p cfg mode model initial s out entries run
  refine ⟨run.ordered,?_⟩
  intro pre post entry before after r token op place position request
  obtain ⟨command,checked,origin,live,mint⟩ :=
    run.receipt_history place (r := r) (by rw [position]; simp) request
  exact ⟨command,checked,origin,run.receipt_position place position request,live,mint⟩

open Runtime.History in
/-- C-0, C-1. Apply the exact suffix decision at the actual step. Lift
the original mint over the added batch, keeping its timestamp unchanged. -/
theorem single_retry_history : Spec.single_retry_history := by
  intro σ μ ε ρ lim p cfg mode model initial s last entries i before after token op run legal queued
  intro result history records cmd tail live
  have next : Run p cfg mode model initial result.1 result.2 history := run.step legal rfl
  have sync := (step_sync mode p s i last.retryCommands run.aligned.sync).2 token
  have now : result.1.host.clock.now = inputNow s i := (step_actions mode p s i last.retryCommands).1
  refine ⟨next,?_,?_,?_⟩
  · have iff := next.accepts_iff_validated token
    rw [now] at iff
    exact sync.symm.trans iff
  · intro t mint
    have extended : ValidatedMint p history token t := by
      apply next.mint_validated
      unfold history
      rw [List.flatMap_append]
      exact mint.mint.append _
    have iff := next.valid_until extended
    rw [now] at iff
    exact sync.symm.trans iff
  · rcases retry_guarded mode p s i last before after token op queued with
      waiting | ⟨l,r,h,pos,prior,command,rest,decision⟩
    · exact .inl waiting
    · refine .inr ⟨l,r,h,pos,prior,command,rest,?_,?_⟩
      · intro denied
        exact decision.trans (ite_eq_right denied)
      · intro accepted
        exact decision.trans (ite_eq_left accepted)

/-- C-0, C-1. Invert the full clipboard fold before recovering the
authorized command at its precise issuing budget. -/
theorem headless_write_history : Spec.headless_write_history := by
  intro σ μ ε ρ lim p cfg mode m text calls value
  obtain ⟨es,⟨last,_,_,run,idle,pending,_⟩,clip⟩ := calls.history
  obtain ⟨pre,e,post,l,r,h,t,pos,split,req,suffix,later⟩ :=
    Headless.last_write (clip.symm.trans value)
  exact ⟨es,last,pre,e,post,l,r,h,t,run,idle,pending,pos,split,req,suffix,later,
    run.receipt_history pos (r := r) (by rw [split]; simp) req⟩

/-- C-1. Exhaustion preserves the initialized prefix internally. -/
theorem headless_exhaustion_history : Spec.headless_exhaustion_history := by
  intro σ μ ε ρ lim p cfg mode err calls
  exact calls.history

open Runtime.History in
/-- C-0, C-1. Initialization uses the empty ledger and the pump admits no
native gestures. Decisions on malformed guarded payloads also fail closed. -/
theorem single_initial_history : Spec.single_initial_history := by
  intro σ μ ε ρ lim p cfg mode model initial result e
  refine ⟨.start rfl,?_⟩
  intro token op
  have empty : (issueLedger (seed cfg model) (.pump : HostInput μ ρ)).accepts lim token = false :=
    rfl
  refine ⟨?_,fun _ mem => start_unprivileged (mode := mode) (p := p) (cfg := cfg)
    (model := model) (initial := initial) rfl mem token op,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro accepted
    have hit := ((step_sync mode p (seed cfg model) .pump initial rfl).2 token).mp accepted
    exact Bool.false_ne_true (empty.symm.trans hit)
  · intro r mem cmd
    rw [guarded_decision mode p (seed cfg model) .pump initial token op r mem cmd,empty]
    rfl

/-- C-0, C-1. Recover the exact operation through the embedded projection
and retain the successful native extension of the call sequence. -/
theorem embedded_handoff_history : Spec.embedded_handoff_history := by
  intro σ μ ε ρ lim p cfg model initial s
  constructor
  · intro front rest input b left right token op calls position
    exact Embed.embed_handoff calls position
  · intro log raw before after event calls idle position genuine
    exact Embed.native_accepted calls idle position genuine

/-- C-0, C-1. Invert the single-window X11 report position for both the
privileged record and gesture cases, including internal budget steps. -/
theorem single_x11_handoff_history : Spec.single_x11_handoff_history := by
  intro σ μ ε ρ lim p cfg mode s front rest report calls
  constructor
  · intro before after r token op position request
    exact X11.Backend.single_x11_handoff calls position request
  · intro before after event position genuine
    exact X11.Backend.single_x11_native calls position genuine

/-- C-1. Both key samples pass the validator. The repeat contributes no
mint regardless of whether the step publishes a new frame. -/
theorem single_key_witness : Spec.single_key_witness := by
  intro σ μ ε ρ lim p cfg mode model initial s out entries run idle press held first again history
  obtain ⟨started,live⟩ := (single_token_history p cfg mode model initial s out entries run).2
    idle press [] [] ⟨press,false⟩ rfl rfl
  have key := Runtime.History.step_actions mode p s (.native press) out.retryCommands
  have repeatKey := Runtime.History.step_actions mode p s (.native held) out.retryCommands
  refine ⟨started,key.2.1,live,run.step (.inl idle) rfl,repeatKey.2.1,?_⟩
  have unchanged (published : Bool) :
      ((Runtime.History.stepActions s (.native held : HostInput μ ρ) published).foldl
        (Activation.Trace.advance lim) s.host.route.activation).issued =
          s.host.route.activation.issued := by cases published <;> rfl
  exact (congrArg Activation.State.issued repeatKey.2.2).trans (unchanged _)

/-- C-0, C-1. Both Windows bindings use the same replayed issuance time
and the same token for the command and the fresh worker check. -/
theorem win_transfer_history : Spec.win_transfer_history := by
  intro σ μ ε ρ τ ω lim p settings mode driver initial authorized log result run
  have validated : ∀ s t tail op deadline,
      Win.Loop.Transfer.Authorized p settings mode s t tail op deadline →
        authorized s t tail op deadline := by
    intro s t tail op deadline auth
    obtain ⟨snap,r,token,clock,time,before,after,installed,checked,cmd,ok,pos,left,right,
      order,gesture,timing⟩ := auth
    exact ⟨snap,r,token,clock,time,before,after,installed,checked,cmd,ok,pos,left,right,
      order,gesture,gesture.validated,timing⟩
  constructor
  · intro earlier later units deadline split
    obtain ⟨s,w,t,u,tail,value,prior,now,bytes,nul,auth,call⟩ := run.copy split
    exact ⟨s,w,t,u,tail,value,prior,now,bytes,nul,validated _ _ _ _ _ auth,call⟩
  · intro earlier later serial d deadline split
    obtain ⟨s,w,t,u,tail,n,prior,now,size,nul,types,tells,idle,id,pending,rest,answers,auth,call⟩ :=
      run.dialog split
    exact ⟨s,w,t,u,tail,n,prior,now,size,nul,types,tells,idle,id,pending,rest,answers,
      validated _ _ _ _ _ auth,call⟩

/-- C-0, C-1. Obtain authorization from the selected turn before using
the concrete binding equation to recover the native arguments. -/
theorem mac_transfer_history : Spec.mac_transfer_history := by
  intro σ μ ε ρ τ ω lim p settings mode services driver initial log result earlier later packet cap
    run split kind
  obtain ⟨s,w,t,u,send,k,steps,now,enabled,plan,checked,last,actual⟩ :=
    run.bound split (by intro serial bad; cases bad)
  obtain ⟨epoch,pre,item,visible,done,q,r,tail,clock,token,op,expires,before,after,time,
    turn,read,payload,deadline,authorized,order,front,rest,allowed,issued,low,high,expiry,resume⟩ :=
      Mac.Loop.Dispatch.mac_transfer_history steps.current plan kind
  refine ⟨s,w,t,u,send,k,epoch,pre,item,visible,done,r,tail,clock,token,op,expires,before,after,time,
    steps,now,enabled,plan,checked.1,q,turn,read,payload,deadline,authorized,order,front,rest,
    allowed,allowed.request,allowed.command,allowed.checked,allowed.order,issued,
    low,high,expiry,last,resume,actual,?_⟩
  intro native bound
  have eq := Option.some.inj (enabled.symm.trans bound)
  subst send
  have abi := Mac.Loop.Dispatch.Protected.abi native payload deadline cap
  cases op <;> cases payload <;> dsimp only at abi ⊢ <;> rw [abi] at actual <;> exact actual

/-- C-0, C-1. The Windows observation preserves errors as well as continuations. -/
theorem win_transfer_execution : Spec.win_transfer_execution := by
  intro σ μ ε ρ τ ω lim p settings mode driver initial
  refine ⟨fun _ _ => Win.Loop.Transfer.Executed.iff_trace,?_⟩
  intro earlier attempt err v run
  cases attempt <;> exact run.service_loss

/-- C-0, C-1. A macOS binding exception is observable in the last turn. -/
theorem mac_transfer_execution : Spec.mac_transfer_execution := by
  intro σ μ ε ρ τ ω lim p settings mode services driver initial
  exact ⟨fun _ _ => Mac.Loop.Dispatch.Executed.iff_trace,fun _ _ _ _ run => run.service_loss⟩

open Mac.Loop.Dispatch in
/-- C-0, C-1. Count attempts up to each opening and invert the pending
state for later polls, delayed results and cancellation. -/
theorem mac_panel_history : Spec.mac_panel_history := by
  intro σ μ ε ρ τ ω lim p settings mode services driver initial
  refine ⟨?_,?_,?_,?_⟩
  · intro log result earlier later packet cap dm run split kind
    exact ⟨Pending.index run split kind,
      fun _ _ _ _ _ split' kind' => Pending.unique run split kind split' kind'⟩
  · intro log result earlier later req cap run split control
    exact Pending.control_origin run split control
  · intro earlier id cap n v run
    exact Pending.delayed run
  · intro earlier request cap n v run
    exact Pending.cancelled run

/-- C-0, C-1. Separate the ABI arguments of reads and panel controls
from those of the two protected submissions. -/
theorem mac_transfer_controls : Spec.mac_transfer_controls := by
  intro σ μ ε ρ τ ω lim p settings mode services driver initial log result native run bound
  exact ⟨fun _ _ _ _ split => run.read_abi split bound,
    fun _ _ _ _ split => run.control_abi split bound⟩

section MacMenu
open Mac.Backend
open Activation (Happening)

private theorem inputSource {σ μ ε ρ : Type} {lim : Limits}
    (x : Record σ μ ε ρ lim) (event : Event) (mem : Happening.input event ∈ x.changes) :
    ∃ raw, x.entry.input = .native raw ∧
      event ∈ (Validator.run lim x.entry.prior.host.route.stream [raw]).events := by
  rcases List.mem_append.mp mem with earlier | step
  · simp only [Record.admission,beforeBudget,admissionActions,menuActions] at earlier
    repeat' split at earlier
    all_goals simp at earlier
  · cases kind : x.entry.input <;> cases pub : x.entry.output.published <;>
      simp [budgetActions,kind,pub] at step ⊢ <;> assumption

private theorem choiceSource {σ μ ε ρ : Type} {lim : Limits}
    (x : Record σ μ ε ρ lim) (why : Activation.Cause) (mem : Happening.choice why ∈ x.changes) :
    ∃ old input, x.source = some (old,Call.step input) ∧
      Happening.choice why ∈ admissionActions old input := by
  rcases List.mem_append.mp mem with earlier | step
  · cases origin : x.source with
    | none => simp [Record.admission,origin] at earlier
    | some pair =>
      obtain ⟨s,call⟩ := pair
      cases call <;> simp [Record.admission,origin,Call.origin,beforeBudget] at earlier
      exact ⟨_,_,rfl,earlier⟩
  · cases kind : x.entry.input <;> cases pub : x.entry.output.published <;>
      simp [budgetActions,kind,pub] at step

private theorem retainedGrant {lim : Limits} {token : UserActivation} {time : Instant}
    (later : List Happening) (s : Activation.State) (stored : s.Recorded token time)
    (now : s.now ≤ time + lim.activationWindow)
    (clocks : ∀ t, Happening.clock t ∈ later → t ≤ time + lim.activationWindow) :
    (later.foldl (Activation.State.after lim) s).Recorded token time := by
  induction later generalizing s with
  | nil => exact stored
  | cons action tail ih =>
    apply ih _ _ _ (fun t h => clocks t (List.mem_cons_of_mem _ h))
    · cases action with
      | clock t =>
        exact List.mem_filter.mpr ⟨stored,decide_eq_true (Nat.max_le.mpr
          ⟨now,clocks t List.mem_cons_self⟩)⟩
      | input event =>
        simp only [Activation.State.after,Activation.State.observe]
        split
        · exact List.mem_cons_of_mem _ stored
        · exact stored
      | choice why =>
        simp only [Activation.State.after,Activation.State.choose]
        split
        · exact List.mem_cons_of_mem _ stored
        · exact stored
    · cases action with
      | clock t => exact Nat.max_le.mpr ⟨now,clocks t List.mem_cons_self⟩
      | input event =>
        simp only [Activation.State.after,Activation.State.observe]
        split <;> exact now
      | choice why =>
        simp only [Activation.State.after,Activation.State.choose]
        split <;> exact now

/-- C-1. Replay the actual receipt prefix. The particular mint recovered
by the menu trace survives every intervening clock, so the backend source
has the very same token and timestamp. -/
theorem mac_menu_activation_history : Spec.mac_menu_activation_history := by
  intro σ μ ε ρ lim p cfg mode epoch services s front back call visible report before after r
    token op calls seen pos req
  obtain ⟨pre,item,post,path,left,atCall,right,cut,auth⟩ := mac_handoff calls seen pos req
  refine ⟨pre,item,post,path,left,atCall,right,cut,auth,auth.command,auth.checked,?_⟩
  intro records all ledger
  obtain ⟨_,boundary⟩ := cut.boundary
  have actual : item.result.1.runtime.host.route.activation = ledger := boundary.ledger
  have executed : r.command.execute lim ledger = .ok (.privileged token op) := by
    rw [auth.command,Cmd.execute_guarded,← actual,auth.live,ite_eq_left rfl]
  obtain ⟨_,samples,past,action,later,eq,why,lo,hi⟩ :=
    menu_activation_trace μ ε lim all r.command token op executed
  obtain ⟨earlier,source,rest,first,last,split,place,prev,suffix⟩ :=
    Activation.Trace.split_occurrence Record.changes records past later action eq
  have mem : action ∈ source.changes := by rw [place]; simp
  refine ⟨actual,executed,samples,past,action,later,eq,why,lo,hi,?_,
    earlier,source,rest,first,last,split,place,prev,suffix,?_,?_⟩
  case refine_2 =>
    rintro event rfl
    exact inputSource source event mem
  case refine_3 =>
    rintro cause rfl
    obtain ⟨old,input,src,mark⟩ := choiceSource source cause mem
    obtain ⟨b,rev,tag,current,msg,f,raw,_,_,read,resolve,target,_⟩ := choice_iff.mp mark
    exact ⟨old,input,src,mark,b,rev,tag,current,msg,f,raw,read,resolve,target⟩
  apply cut.recorded
  rw [actual]
  let prior := Activation.State.history lim past
  have hit : (prior.after lim action).Recorded token prior.now ∧
      (prior.after lim action).now = prior.now := by
    rcases why with ⟨event,rfl,genuine,mint⟩ | ⟨cause,rfl,user,mint⟩
    · have mouse := prior.choose_observe event .mouse genuine rfl
      obtain ⟨_,tok,issued,_,stored,_⟩ := prior.choose_minted lim .mouse rfl
      rw [mouse] at issued stored
      cases Option.some.inj (issued.symm.trans mint)
      exact ⟨stored,by simp only [Activation.State.after,Activation.State.observe,genuine,↓reduceIte]; rfl⟩
    · have user' : cause.byUser = true := by rcases user with rfl | rfl <;> rfl
      obtain ⟨_,tok,issued,_,stored,_⟩ := prior.choose_minted lim cause user'
      cases Option.some.inj (issued.symm.trans mint)
      exact ⟨stored,by simp only [Activation.State.after,Activation.State.choose,user',↓reduceIte]; rfl⟩
  change (Activation.State.history lim all).Recorded token prior.now
  rw [eq,Activation.State.history,List.foldl_append,List.foldl_cons]
  apply retainedGrant later _ hit.1 (by rw [hit.2]; exact Nat.le_add_right _ _)
  intro t mem
  exact Nat.le_trans (samples t (by rw [eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ mem))) hi

/-- C-1. Inspect the actual admission selected before the committed budget.
Every marked choice comes with the activated message and a live serial. -/
theorem mac_menu_admission : Spec.mac_menu_admission := by
  intro σ μ ε ρ lim p cfg mode epoch services s log input result calls ok
  obtain ⟨_,_,_,_,boundary,_⟩ := mac_history calls
  obtain ⟨t,e,next,report,admitted,actual,done⟩ := step_commit boundary.bound ok
  refine ⟨t,e,next,report,admitted,actual,done,
    fun h => h.elim admitted.refusal admitted.no_selection,?_,?_,
    fun _ => choice_iff,fun _ => admitted.choice⟩
  · intro rev tag why selected missing
    obtain ⟨b,rfl,action,on,read⟩ := selection_iff.mp selected
    exact admitted.missing action on read missing
  · intro rev tag selected
    rw [admitted.delta]
    simp only [admissionActions,selected,menuActions]
    repeat' split
    all_goals rfl

/-- C-1, S-7. Startup ensures positive capacity. The continuation
invariant gives an empty queue even after a driver adjustment. -/
theorem mac_menu_delivery_history : Spec.mac_menu_delivery_history := by
  intro σ μ ε ρ lim p cfg mode epoch services s log b rev tag why calls ready enabled decoded a found
  have capacity : 0 < lim.eventQueue := by
    clear ready enabled decoded a found
    induction calls with
    | start ok => exact ((mac_menu_delivered σ μ ε ρ lim).2.1 _ _ _ _ _ _ _ ok).1
    | turn _ _ ih | adjust _ _ ih | failed _ _ ih => exact ih
  obtain ⟨_,last,_,_,boundary,_⟩ := mac_history calls
  have idle : Runtime.continuation (ρ := ρ) s.runtime last = none := by
    rw [← boundary.pending]
    simp only [Mac.Backend.State.drained,Bool.and_eq_true,Option.isNone_iff_eq_none] at ready
    exact ready.1.2
  have empty := ((Runtime.History.continuation_idle s.runtime last).mp idle).2.1
  have room : s.runtime.host.queue.items.size < lim.eventQueue := by simpa [empty] using capacity
  have delivery := (mac_menu_delivered σ μ ε ρ lim).1 s b rev tag why decoded enabled ready room
  have current := (menu_choice_late μ lim s.installed a rev tag why).1
  refine ⟨current,?_,?_,?_,?_,delivery.2⟩
  · intro current msg handler resolved target
    have choose := (menu_choice μ lim s.installed a s.installed.revision current why).2.2
      msg handler target
    simpa only [found,Mac.Menu.Snapshot.late,resolved] using choose.2
  · intro ledger msg selected
    obtain ⟨retry,same,clean⟩ := delivery.1 ledger msg selected
    exact ⟨retry,same,clean,fun old => late_rows (s := s) old selected⟩
  · obtain ⟨older,bound,known⟩ := s.installed.shown_bounded
    refine ⟨older,bound,fun old gone => ?_⟩
    cases h : found with
    | none => rfl
    | some pair =>
      obtain ⟨ledger,msg⟩ := pair
      obtain ⟨groups,shown,_⟩ := late_rows (s := s) old h
      exact False.elim (gone (known rev groups old shown))
  · rintro (evicted | unresolved | ⟨current,resolved,missing⟩)
    · have old : rev ≠ s.installed.revision := by
        intro eq
        simp [Mac.Menu.Snapshot.shown,eq] at evicted
      cases h : found with
      | none => rfl
      | some pair =>
        obtain ⟨ledger,msg⟩ := pair
        obtain ⟨groups,shown,_⟩ := late_rows (s := s) old h
        rw [evicted] at shown
        contradiction
    · simp only [found,Mac.Menu.Snapshot.late,unresolved]
    · simp only [found,Mac.Menu.Snapshot.late,resolved,Mac.Menu.Snapshot.choose,missing]

end MacMenu

section WaylandHistory
open Wayland Wayland.Backend Wayland.Backend.History
open Wayland.Backend.History renaming Entry → WEntry
open Activation.Trace

/-- C-0, C-1. Recover the actual validator batch for the mint and preserve
the issue position independently of the later publication sample. -/
theorem wayland_privileged_history : Spec.wayland_privileged_history := by
  intro σ μ ε ρ lim p cfg mode startTime calls s out run report visible
  constructor
  · intro before after r token request pos req
    obtain ⟨cmd,checked,epoch,rt,last,entries,time,earlier,x,recorded,order,output,
      issue,live,gesture,lo,hi,position⟩ := run.privileged visible pos req
    obtain ⟨ops,pair,next,pre,batch,post,left,event,right,sub,split,atCall,shown,atEvent,
      genuine,minted⟩ := recorded.mint_report gesture
    obtain ⟨_,made⟩ := recorded.ready.actual batch (by rw [split]; simp)
    exact ⟨cmd,checked,_,_,_,_,_,_,_,recorded,order,output,issue,recorded.ready.aligned.ledger,
      live,gesture.mint,lo,hi,position,_,_,_,_,_,_,_,_,_,sub,atCall.execution,split,atCall,shown,
      (Budget.validated made).2.1,atEvent,genuine,minted⟩
  · intro front back event pos genuine
    exact run.genuine visible pos genuine

private theorem copy_position {α : Type} {pre post xs : List α} {x : α}
    (sub : (pre ++ x :: post).Sublist xs) :
    ∃ left right, xs = left ++ x :: right ∧ pre.Sublist left ∧ post.Sublist right := by
  obtain ⟨front,back,rfl,head,tail⟩ := List.append_sublist_iff.mp sub
  obtain ⟨mid,rest,rfl,mem,after⟩ := List.cons_sublist_iff.mp tail
  obtain ⟨skip,more,rfl⟩ := List.mem_iff_append.mp mem
  refine ⟨front ++ skip,more ++ rest,by simp,head.trans (List.sublist_append_left ..),?_⟩
  exact after.trans (List.sublist_append_right ..)

/-- C-0, C-1. Compose the session gate with ordered approval inversion.
Use the live fold separately to retain failures and source reuse. -/
theorem wayland_offer_history : Spec.wayland_offer_history := by
  intro σ μ ε ρ lim p cfg mode startTime calls s out run op t next ok history
  have extended : Execution p cfg mode startTime history (.ok (t,next)) := .next run ok
  refine ⟨extended,?_,?_,?_⟩
  · obtain ⟨⟨ys,course,honest,sub⟩,_⟩ := copied_gate (Call.copied ok)
    refine ⟨ys,course,sub,?_⟩
    intro pre y post device source serial split set
    obtain ⟨payload,cause⟩ := honest y (by rw [split]; simp) device source serial set
    rw [split,List.filterMap_append,List.filterMap_cons] at sub
    have copied : Session.copied y = some payload := by simp [Session.copied,cause]
    rw [copied] at sub
    obtain ⟨left,right,pos,before,after⟩ := copy_position sub
    obtain ⟨ledger,report,pre,r,post,found,visible,atReceipt,first,hit,last,auth⟩ :=
      extended.approval_position pos
    exact ⟨_,_,_,_,_,_,_,_,cause,pos,before,after,found,visible,atReceipt,first,hit,last,auth⟩
  · intro report visible before r after token text pos request
    exact extended.copy_decision visible pos request
  · rcases Call.path ok with ⟨quiet,same,_⟩ | ⟨stage,rt,host,u,input,served,same⟩
    · exact .inl ⟨quiet,same⟩
    refine .inr ⟨stage,rt,host,u,input,served,same,?_⟩
    rcases served.cases with ⟨live,_,xs,path,ordered⟩ | ⟨quiet,r,w,off⟩
    · refine .inr ⟨live,xs,path,ordered,?_⟩
      intro left payload right pos
      exact extended.applied_position served live pos
    · exact .inl ⟨quiet,r,w,off.imp And.left (fun h => h.2.1)⟩

private theorem sink_origin {σ μ ε ρ : Type} {lim : Limits} {p : Program σ μ ε ρ}
    {cfg : Wayland.Backend.Config μ lim} {mode : Runtime.Mode μ} {startTime : Instant}
    {calls : List (Call μ ρ)} {payload : Clipboard.Payload lim} {pair}
    (sink : Sink p cfg mode startTime payload calls pair) :
    ∃ prior later state report source, calls = prior ++ later ∧ later ≠ [] ∧
      Execution p cfg mode startTime prior (.ok (state,report)) ∧
      state.session.clipboard.source = some source ∧ source.payload = payload ∧
      LastCopy p cfg mode startTime prior state report source := by
  have find {ops source prev} (h : Offered p cfg mode startTime source ops prev) :
      ∃ prior rest state report, ops = prior ++ rest ∧
        Execution p cfg mode startTime prior (.ok (state,report)) ∧
        state.session.clipboard.source = some source ∧
        LastCopy p cfg mode startTime prior state report source := by
    induction h with
    | copied run last live => exact ⟨_,[],_,_,by simp,run,live,last⟩
    | @kept _ _ op _ _ _ _ _ ih =>
      obtain ⟨_,rest,_,_,eq,run,live,last⟩ := ih
      exact ⟨_,rest ++ [op],_,_,by rw [eq,List.append_assoc],run,live,last⟩
  induction sink with
  | @requested _ _ op _ _ offered data _ _ _ =>
    obtain ⟨_,rest,_,_,eq,run,live,last⟩ := find offered
    exact ⟨_,rest ++ [op],_,_,_,by rw [eq,List.append_assoc],by simp,run,live,data,last⟩
  | @pending _ _ op _ _ _ _ ih =>
    obtain ⟨_,rest,_,_,_,eq,_,run,live,data,last⟩ := ih
    exact ⟨_,rest ++ [op],_,_,_,by rw [eq,List.append_assoc],by simp,run,live,data,last⟩

/-- C-0, C-1. Follow the descriptor back through retained sources and
then invert the exact last copy, keeping its historical ledger sample. -/
theorem wayland_source_history : Spec.wayland_source_history := by
  intro σ μ ε ρ lim p cfg mode startTime calls s out run
  refine ⟨fun _ live => run.live_source live,?_⟩
  intro payload descriptor
  have sink := run.sink descriptor
  obtain ⟨_,_,_,_,_,split,more,prior,live,rfl,last⟩ := sink_origin sink
  refine ⟨sink,_,_,_,_,_,split,more,prior,live,rfl,last,?_⟩
  obtain ⟨_,_,host,_,_,_,_,_,_,served,_,pos,_,_,_,authorized,_⟩ := last
  obtain ⟨_,_,_,_,_,_,_,recorded,req,cmd,checked,found,write,bytes,accepted,g,lo,hi,deadline⟩ :=
    authorized
  exact ⟨passed host,_,_,_,_,_,_,_,_,_,_,served.result.1,pos,recorded,req,cmd,checked,found,write,
    bytes,accepted,g,g.mint,lo,hi,deadline⟩

/-- C-1. Resolve the previously tracked FIFO head before interpreting
the reply. Its receipt remains identifiable even when decoding fails. -/
theorem wayland_paste_history : Spec.wayland_paste_history := by
  intro σ μ ε ρ lim p cfg mode startTime calls s out run
  obtain ⟨records,closed,log⟩ := run.reader_log
  refine ⟨⟨_,_,log,log.order⟩,?_⟩
  intro result
  cases ok : Wayland.Backend.pasted s result with
  | error why => exact .next run ok
  | ok pair =>
    obtain ⟨t,next⟩ := pair
    obtain ⟨extended,answer⟩ := run.paste_handoff ok
    refine ⟨extended,?_⟩
    rcases answer with late | ⟨reader,rt,active,tracked,runtime,decision⟩
    · exact .inl late
    obtain ⟨_,_,_,_,_,_,_,_,_,split,earlier,visible,pos,kind⟩ := tracked.request
    refine .inr ⟨_,_,_,_,_,_,_,_,_,_,_,active,runtime,tracked,split,earlier,visible,pos,?_,?_⟩
    · rcases kind with ⟨ticket,req,rfl⟩ | ⟨k,req,rfl⟩
      · exact .inl ⟨ticket,req,rfl,fun _ => rfl⟩
      · exact .inr ⟨k,req,rfl,fun _ => rfl⟩
    · rcases decision with failed | ⟨_,_,_,received,decoded,size,valid,exactBytes,served⟩
      · exact .inl failed
      · exact .inr ⟨_,_,_,received,decoded,size,valid,exactBytes,served,served.result.1⟩

open Wayland.Loop

/-- C-1, B-7. Project each initialized prefix and its next response. -/
theorem wayland_loop_history : Spec.wayland_loop_history := by
  intro σ μ ε ρ τ δ lim p cfg mode s
  refine ⟨fun _ _ ok => loop_start_history ok,fun d run => ?_⟩
  obtain ⟨calls,prior⟩ := run.follow
  refine ⟨⟨calls,prior,prior.sound.2.2,prior.sound.2.1⟩,?_⟩
  intro sample a result desk ok answer
  cases result <;> exact run.read_step ok answer

/-- C-1, B-7. Invert the exact tracked head at the acquisition prefix,
then retain the current head and the actual driver call. -/
theorem wayland_loop_read : Spec.wayland_loop_read := by
  intro σ μ ε ρ τ δ lim p cfg mode s d run m monad ops
  obtain ⟨k,performEq,dispatch⟩ := run.perform_read ops
  refine ⟨k,performEq,?_⟩
  intro sample e key cap resume ok
  obtain ⟨action,pipe,positive,bounded,_⟩ := dispatch sample e key cap resume ok
  refine ⟨action,pipe,positive,bounded,?_,?_⟩
  · obtain ⟨calls,reader,data,prior,_,flow,active,path,sent,head⟩ := run.read_owner ok
    obtain ⟨earlier,op,later,u,v,desk,dest,time,a,offset,eq,clean,pre,plan,given,change,
      empty,one,mark,fresh,asked,live,origin⟩ := path.origin
    exact ⟨calls,reader,data,prior,flow,active,path,sent,head,earlier,op,later,u,v,desk,dest,
      time,a,offset,eq,clean,pre,plan,given,change,empty,one,mark,fresh,asked,live,origin,origin.request⟩
  · intro answer clock
    obtain ⟨_,data,t,_,_,flow,reply,next,batch,_,_,writes,result⟩ := run.read_response ok answer clock
    exact ⟨data,t,flow,reply,next.sound.1,batch,writes,result⟩

/-- C-1, B-7. A ready paste in an initialized loop has a receiver,
including the failure and suppressed delivery cases. -/
theorem wayland_loop_paste : Spec.wayland_loop_paste := by
  intro σ μ ε ρ τ δ lim p cfg mode s d run sample result ready
  exact run.paste_path ready

/-- C-0, C-1, B-7. Identify the original command and validated mint with
the token and payload of the live sink, including deferred writes. -/
theorem wayland_loop_write : Spec.wayland_loop_write := by
  intro σ μ ε ρ τ δ lim p cfg mode s d run m monad ops
  obtain ⟨k,performEq,dispatch⟩ := run.perform_write ops
  refine ⟨k,performEq,?_⟩
  intro sample e key data off len resume ok
  obtain ⟨action,_,_,_,_,_,_,present,_⟩ := dispatch sample e key data off len resume ok
  obtain ⟨calls,o,g,acc,issued,state,out,host,pre,r,post,epoch,rt,last,entries,ledger,time,
    prior,path,found,grant,bytes,encoded,offset,length,positive,bounded,prefixEq,size,chunk,
    before,earlier,exec,report,receipt,auth,request,record,gesture,rest⟩ := run.write_authorized ok
  have command : r.command = Cmd.guarded g.token (.clipboardWrite o.payload.text) ∧
      r.command.check = .ok () := by
    obtain ⟨_,_,_,_,_,_,_,_,req,cmd,check,_⟩ := auth
    rw [request] at req
    cases req
    exact ⟨cmd,check⟩
  exact ⟨action,present,calls,o,g,acc,issued,state,out,host,pre,r,post,epoch,rt,last,entries,
    ledger,time,prior,path,found,grant,bytes,encoded,offset,length,positive,bounded,prefixEq,size,
    chunk,before,earlier,exec,report,receipt,auth,request,command.1,command.2,record,gesture,
    gesture.mint,rest⟩

/-- C-1, B-7. Interpret the actual count at the post-call sample. -/
theorem wayland_loop_progress : Spec.wayland_loop_progress := by
  intro σ μ ε ρ τ δ lim p cfg mode s d run sample e key data off len resume ok answer clock
  obtain ⟨calls,o,g,acc,t,path,origin,bytes,offset,early,reply,next,result⟩ :=
    run.write_response ok answer clock
  obtain ⟨x,u,found,_,_,_,_,_,eq,_,pending,first,second,read,other,change⟩ :=
    plan_write ok answer clock
  cases Option.some.inj (found.symm.trans path.current.1)
  cases Except.ok.inj (eq.symm.trans reply)
  refine ⟨calls,_,g,acc,_,path,origin,bytes,offset,early,reply,next,path.current.1,path.current.2,
    first,second,pending,read,other,?_,result⟩
  intro late
  rcases change with ⟨_,_,_,_,_,live,_⟩ | ⟨gone,closing,terminal⟩
  · exact absurd live (Nat.not_lt_of_le late)
  refine ⟨gone,closing,?_⟩
  rcases terminal with ⟨_,_,live,_⟩ | ⟨why,counted,timeout⟩
  · exact absurd live (Nat.not_lt_of_le late)
  · rw [timeout late] at counted
    exact counted

/-- B-7, C-1. Pair logical ownership and disposal with the interpreter
equation and the cleanup action for the saved state. -/
theorem wayland_loop_cleanup : Spec.wayland_loop_cleanup := by
  intro σ μ ε ρ τ δ lim p cfg mode s d run
  obtain ⟨allowed,made,_,handed,owned,_,queue,_⟩ := run.sound
  obtain ⟨_,empty,all,once⟩ := run.cleanup_prefix
  refine ⟨allowed,queue,made,handed,owned,empty,all,once,?_,fun _ ready => run.expiration ready,
    fun _ _ _ connected head => run.disposal connected head⟩
  intro m monad final ops
  refine ⟨perform_dispatch ops s,cleanup_calm ops s,?_⟩
  intro used
  obtain ⟨endpoint,live,cleanupEq⟩ := run.cleanup_endpoint ops used
  exact ⟨endpoint,_,⟨live,rfl⟩,cleanupEq⟩

/-! ### The Wayland selection request at its first byte -/

/-- C-0, C-1, B-7. Read the check off the plan, and find the earlier start in the run. -/
theorem wayland_selection_write : Spec.wayland_selection_write := by
  intro σ μ ε ρ τ δ lim p cfg mode s d run
  obtain ⟨calls,prior⟩ := run.follow
  refine ⟨calls,prior,fun sample e seg resume ok => ⟨?_,?_,?_,?_⟩,fun c seen whole begun =>
    prior.request_started seen whole begun⟩
  · exact Batch.next_range prior.sound.2.2 (State.plan_send ok).1
  · intro m monad ops
    obtain ⟨k,eq,dispatch⟩ := perform_dispatch ops s
    have act := dispatch sample
    rw [ok] at act
    exact ⟨k,eq,act⟩
  · exact fun c opens => prior.request_approved ok opens
  · intro n clock t reply
    have sent := State.plan_resume ok reply prior.sound.2.2
    exact ⟨sent.1,sent.2,sent.2.blocked⟩

/-- C-1, B-7. Project the claims and the batch of the run. -/
theorem wayland_selection_bytes : Spec.wayland_selection_bytes := by
  refine ⟨?_,fun _ _ ok => ok.without⟩
  intro σ μ ε ρ τ δ lim p cfg mode s d run
  obtain ⟨calls,prior⟩ := run.follow
  obtain ⟨one,whole⟩ := Execution.claims_display (t := s.program) (out := s.current.2) prior.sound.2.1
  exact ⟨one,whole,prior.laid⟩

/-- C-0, C-1, B-7. The denial is one step of the run, and so is the end of the source. -/
theorem wayland_selection_denied : Spec.wayland_selection_denied := by
  refine ⟨?_,?_⟩
  · intro σ μ ε ρ τ δ lim p cfg mode s d run
    obtain ⟨calls,prior⟩ := run.follow
    refine ⟨fun sample seg c ready opens no => ?_,fun sample c ready => ⟨ready.plan.1,fun t ok => ?_⟩⟩
    · obtain ⟨next,plan,outcome⟩ := prior.request_denied ready opens no
      refine ⟨calls,next,prior,plan,outcome.imp ?_ id⟩
      rintro ⟨t,eq,denied,follow,gap,cursor,bytes⟩
      exact ⟨t,eq,denied,follow,follow.sound.2.2,gap,cursor,bytes,
        (Batch.cut_exact denied.batch).2.2.2.2.2.2.2.1⟩
    · have call := ready.plan.2
      rw [ok] at call
      exact call.success.1
  · intro lim s t title app x source live manager own ok
    obtain ⟨clip,retired,frame⟩ := Session.cancelled_ends source live manager own ok
    exact ⟨clip,retired,frame,fun serial => by rw [clip]; rfl⟩

/-- C-1, B-7. Follow the scheduler to the send. -/
theorem wayland_selection_permitted : Spec.wayland_selection_permitted := by
  intro σ μ ε ρ τ δ lim s sample seg ready
  have go (h) := ready.send h
  refine ⟨fun ok => ?_,fun none_ => ?_⟩
  · obtain ⟨e,_,plan⟩ := go ok
    exact ⟨e,_,plan⟩
  · obtain ⟨e,_,plan⟩ := go fun c opens => by have := opens.2.1; rw [none_] at this; cases this
    exact ⟨e,_,plan⟩

/-- C-0, B-7. Only a copy makes a selection request, and the service marks it from the packets of that
very copy. -/
theorem wayland_claims_marked : Spec.wayland_claims_marked := by
  intro σ μ ε ρ lim p cfg mode startTime calls s out run
  refine ⟨?_,fun op t next ok => Call.selections ok⟩
  intro none_
  cases run with
  | start ok =>
    obtain ⟨first,made,quiet⟩ := start_copied ok
    exact ⟨start_claims ok,first,made,Copied.unselected quiet⟩
  | next _ _ => simp at none_

end WaylandHistory

section X11ClaimHistory

open Driver Driver.XHost Driver.Posix

/-- C-0, C-1. Follow the marked frame through the returning turns and read the approval at the
display state of its first byte. -/
theorem x11_claim_write_history : Spec.x11_claim_write_history := by
  intro β σ μ ε ρ p mode cfg name data now profile ime s out requested available paced latched loop
    stop current opened initial path f mark
  have start := opened.host requested available paced latched
  have all := path.tracked start (opened.unclaimed _ paced latched)
  have claimed := all.claim f mark
  refine ⟨claimed.inside,claimed.request,fun outside _ _ _ _ => ?_,?_,?_,?_,claimed.permit_iff⟩
  · exact Batch.displayCall_before mark outside (Nat.lt_trans outside claimed.inside)
  · intro n inside wrote
    exact (wrote.guarded mark inside).imp_left And.symm
  · intro first r
    obtain ⟨t,seen,permitted⟩ := Batch.report_start first r
    exact ⟨t,seen,permitted,path.approved start permitted⟩
  · intro began
    obtain ⟨first,same,t,n,some,permitted,le⟩ := all.started f mark began
    exact ⟨first,same,t,n,some,le,permitted,same.reached.approved start permitted⟩

/-- C-0. The denied sample, the replaced bytes and the next input belong to the same transfer. -/
theorem x11_claim_refusal_history : Spec.x11_claim_refusal_history := by
  intro β σ μ ε ρ p mode cfg name data now profile ime s out requested available paced latched loop
    stop current opened initial path serial replaced
  have start := opened.host requested available paced latched
  obtain ⟨first,f,t,reached,mark,rfl,cursor,claimed,denied,display,sent⟩ :=
    (path.tracked start (opened.unclaimed _ paced latched)).withdrawn serial replaced
  obtain ⟨size,front,_,clear,_⟩ :=
    X11.Multi.ClaimSlot.withdrawn_batch first.out f (Nat.le_of_lt claimed.inside)
  obtain ⟨l,caps,original,blank,fits,length⟩ := claimed.in_step
  refine ⟨⟨first,f,t,reached,mark,rfl,cursor,denied,display,sent,?_,?_,?_,l,caps,original,?_,fits,
    length⟩,fun _ clock => Loop.State.next_withdrawn clock replaced,?_⟩
  · rw [sent]; exact clear
  · rw [sent]; exact size
  · rw [sent]; exact front
  · unfold Batch.packet
    rw [sent,size]
    exact blank
  · intro waiting a step
    rw [display] at waiting step ⊢
    exact claimed.denied waiting step

/-- C-0, C-1. The slot invariant names the command on the wire, and each completed edge empties
the slot before the next budget. -/
theorem x11_claim_slot_history : Spec.x11_claim_slot_history := by
  constructor
  · intro β σ μ ε ρ p mode cfg name data now profile ime s out requested available paced latched
      loop stop current opened initial path waiting wire x session occupied
    exact path.names (opened.host requested available paced latched)
      (opened.unclaimed _ paced latched) waiting session occupied
  · intro σ μ ε ρ lim p mode cfg name data now profile ime s out requested available paced latched
      seen edges final opened initial execution edge mem kind absent owner receipt token op observed
      ask
    obtain ⟨_,_,path⟩ := X11.Multi.Iteration.multi_execution_history
      (opened.host requested available paced latched) execution
    obtain ⟨_,_,wire,m,session,answer,failure,_,rt,raw,_,_,_,_,done,resume,commit,tag,idle,result⟩ :=
      X11.Multi.SlotTransfer.path_write_cleanup path mem kind absent observed ask
    refine ⟨m,session,answer,failure,rt,raw,done.slot.runtime,resume,commit,tag,idle,?_⟩
    rcases result with ⟨fresh,failed,e,eq,_⟩ | ⟨pending,c,_,found,address,same,_⟩
    · exact .inl ⟨fresh,failed,e,eq⟩
    · exact .inr ⟨pending,wire,c,done.slot.session,found,address,same⟩

end X11ClaimHistory

section ScopedHistory

open Driver Driver.XHost Driver.Posix

/-- C-0, C-1. The history of the scoped budgets follows the connection through the returning turns,
and the ledger of the window that asked leads back to the budget that issued the token. -/
theorem scoped_claim_write_history : Spec.scoped_claim_write_history := by
  intro β σ μ ε ρ k cfg name data now s out shared paced latched loop stop current ok initial path
  obtain ⟨start,quiet,wire,_,empty⟩ := X11.Multi.ScopedSlot.started ok shared paced latched
  have deaf := X11.Multi.ScopedSlot.started_deaf ok shared paced latched
  have reports := X11.Multi.startScoped_reports ok
  obtain ⟨log,tied,_⟩ := path.tied start
  have all := path.scoped_tracked start quiet wire
  refine ⟨log,tied,fun f mark => ?_⟩
  have claimed := all.claim f mark
  refine ⟨claimed.inside,claimed.request,fun outside _ _ _ _ => ?_,?_,?_,?_,claimed.permit_iff⟩
  · exact Batch.displayCall_before mark outside (Nat.lt_trans outside claimed.inside)
  · intro n inside wrote
    exact (wrote.guarded mark inside).imp_left And.symm
  · intro first r
    obtain ⟨t,seen,permitted⟩ := Batch.report_start first r
    exact ⟨t,seen,permitted,path.traced start empty deaf reports tied permitted⟩
  · intro began
    obtain ⟨first,same,t,n,some,permitted,le⟩ := all.started f mark began
    exact ⟨first,same,t,n,some,le,permitted,
      same.reached.traced start empty deaf reports (by rw [same.display]; exact tied) permitted⟩

/-- C-0. The invariant of the batches does not depend on the launch, so the argument is that of the other
launches. -/
theorem scoped_claim_refusal_history : Spec.scoped_claim_refusal_history := by
  intro β σ μ ε ρ k cfg name data now s out shared paced latched loop stop current ok initial path serial
    replaced
  obtain ⟨start,quiet,wire,_,_⟩ := X11.Multi.ScopedSlot.started ok shared paced latched
  obtain ⟨first,f,t,reached,mark,rfl,cursor,claimed,denied,display,sent⟩ :=
    (path.scoped_tracked start quiet wire).withdrawn serial replaced
  obtain ⟨size,front,_,clear,_⟩ :=
    X11.Multi.ClaimSlot.withdrawn_batch first.out f (Nat.le_of_lt claimed.inside)
  obtain ⟨l,caps,original,blank,fits,length⟩ := claimed.in_step
  refine ⟨⟨first,f,t,reached,mark,rfl,cursor,denied,display,sent,?_,?_,?_,l,caps,original,?_,fits,
    length⟩,fun _ clock => Loop.State.next_withdrawn clock replaced,?_⟩
  · rw [sent]; exact clear
  · rw [sent]; exact size
  · rw [sent]; exact front
  · unfold Batch.packet
    rw [sent,size]
    exact blank
  · intro waiting a step
    rw [display] at waiting step ⊢
    exact claimed.denied waiting step

/-- C-0, C-1. The slot invariant names the command on the wire, the history of the scoped budgets has its
origin, and each step for the slot is one of the transitions of the grant. -/
theorem scoped_claim_slot_history : Spec.scoped_claim_slot_history := by
  constructor
  · intro β σ μ ε ρ k cfg name data now s out shared paced latched loop stop current ok initial path waiting
      wire x session occupied
    exact path.scoped_names ok waiting session occupied
  · intro σ μ ε ρ lim k cfg name data now first out shared paced latched reports s i b r ok run at_ call kind
      rt owner receipt token op runtime slot ask
    obtain ⟨⟨_,tied⟩,_⟩ := X11.Multi.ScopedTrail.reached ok run at_
    exact X11.Multi.ScopedSlot.write_iteration tied kind call runtime slot ask

/-- C-0. Follow the batches through the returning turns: each producer of the backend issues typed
requests, and the only one that can take a selection ends the batch at its mark. -/
theorem x11_claims_marked : Spec.x11_claims_marked := by
  constructor
  · intro β σ μ ε ρ p mode cfg name data now profile ime s out requested available paced latched loop
      stop current opened initial path
    have start := opened.host requested available paced latched
    have quiet := opened.unclaimed (if profile.isSome then false else requested && available) paced latched
    exact ⟨quiet.claim,path.only_claim (Batch.Reached.tracked .start start quiet) quiet.claim⟩
  · intro β σ μ ε ρ k cfg name data now s out shared paced latched loop stop current ok initial path
    obtain ⟨start,quiet,wire,_,_⟩ := X11.Multi.ScopedSlot.started ok shared paced latched
    exact ⟨quiet.claim,path.only_claim (Batch.Reached.scoped_tracked .start start quiet wire) quiet.claim⟩

end ScopedHistory

/-- C-0, C-1. The history follows the connection to this point, and the step itself is the one that
checks the grant and calls the wire. -/
theorem scoped_handoff_has_mint : Spec.scoped_handoff_has_mint := by
  intro σ μ ε ρ lim k cfg name data now first out shared paced latched reports s i b r ok run at_ call
    fresh began owner receipt token op observed ask
  obtain ⟨⟨log,tied⟩,entries,kept,events⟩ := X11.Multi.ScopedTrail.reached ok run at_
  exact ⟨log,entries,tied,events,X11.Multi.ScopedTrail.sent tied kept call fresh began observed ask⟩

section PortalWriteHistory

open DBus Driver Driver.XHost Driver.XHost.Source Driver.Posix Portal.Dispatch

/-- C-0, C-1. The first positive count of the frame is found in the checked calls of this
connection, or it is the present report. -/
theorem portal_write_history : Spec.portal_write_history := by
  intro σ μ ε ρ p mode config name data now address complete uid stop first bus initial current run
    bytes offset msg cursor seen
  obtain ⟨openBus,⟨x,out,requested,available,vsync,latching,start,same⟩,path,live⟩ := run
  rw [same] at path
  obtain ⟨settings,entries,past,proof,trace⟩ :=
    service_checked_history requested available vsync latching openBus start path live
  obtain ⟨earlier,suffix,prior,u,o,d,job,req,w,h,headers,body,serial⟩ :=
    (proof.occupied_handoff cursor).observed proof.launch seen
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,request,cmd,_⟩ := h.source
  have began : 0 < offset → _ := fun positive => h.approved_prefix openBus start trace positive |>.approved
  rw [← h.frame.held.preserves.2.2.2.1,← serial] at began
  rw [← same] at proof path began
  have reported : ∀ (host : Loop.State (Model μ ε) σ μ ε ρ) ready time, host.service = some bus →
      host.work current.display current.out ready time = .ok (.write bytes offset) →
      ∀ report : WriteReport bytes offset (host.permit current.display current.out),
        0 < offset + report.count → ∃ batch old sample n, n ≤ offset + report.count ∧
          ApprovedStart address complete uid first bus p mode stop initial bytes msg.serial job req
            batch old sample n := by
    intro host ready time link work report positive
    by_cases zero : offset = 0
    · subst zero
      obtain ⟨sample,taken,_⟩ := report.first
      rw [serial]
      exact ⟨current,bus,sample,report.count,by omega,
        h.approved_now proof path live link work report taken (by omega)⟩
    · obtain ⟨batch,old,sample,n,le,begun⟩ := began (Nat.pos_of_ne_zero zero)
      exact ⟨batch,old,sample,n,by omega,begun⟩
  refine ⟨settings,entries,past,earlier,suffix,prior,u,o,d,job,req,w,proof,h,h.retained,cmd,request,
    headers,body,by rw [serial]; exact h.tracked,began,?_,?_,
    bus.pump.model.farewell_controls,?_⟩
  · intro host ready time link work
    refine ⟨fun _ _ => rfl,fun n called => ?_,fun report => ⟨report.fits,?_,?_⟩⟩
    · obtain ⟨_,_,selected,report,count⟩ := called.written
      rw [work] at selected
      cases selected
      exact ⟨report,count⟩
    · intro zero
      subst zero
      obtain ⟨sample,taken,permit⟩ := report.first
      exact ⟨sample,taken,permit,(h.permit_iff proof link sample).mp permit⟩
    · exact reported host ready time link work report
  · intro before after next link exchange alive moved
    by_cases zero : offset = 0
    · subst zero
      cases exchange with
      | stable same =>
        cases Option.some.inj (link.symm.trans (same.service.symm.trans alive))
        exact absurd cursor moved
      | call host ready _ same served kept =>
        have link := same.service.trans link
        obtain ⟨time,n,work,positive,called⟩ := served.moved link cursor (kept.service.symm.trans alive) moved
        obtain ⟨_,_,selected,report,rfl⟩ := called.written
        rw [work] at selected
        cases selected
        obtain ⟨batch,old,sample,n,le,begun⟩ := reported host ready time link work report (by omega)
        exact ⟨batch,old,sample,n,Nat.le_trans le report.fits,begun⟩
    · obtain ⟨batch,old,sample,n,le,begun⟩ := began (Nat.pos_of_ne_zero zero)
      exact ⟨batch,old,sample,n,Nat.le_trans le (Nat.le_of_lt (Pump.State.pending cursor).1),begun⟩
  · by_cases quiet : bus.pump.parting = .empty
    · exact .inl quiet
    refine .inr ?_
    by_cases zero : offset = 0
    · subst zero
      obtain ⟨_,_,_,storage⟩ := Pump.State.pending cursor
      obtain ⟨_,wire,frames,final,_,_,written,_,eq⟩ :=
        Pump.parting_zero proof.pump.configured storage quiet
      exact ⟨wire,frames,final,written,by rw [ite_eq_left rfl,ByteArray.empty_append]; exact eq⟩
    · obtain ⟨_,wire,frames,final,_,_,written,_,eq⟩ :=
        Pump.parting_partial proof.pump.configured cursor (Nat.pos_of_ne_zero zero) quiet
      exact ⟨wire,frames,final,written,by rw [ite_eq_right zero]; exact eq⟩

/-- C-0, C-1. Without a permitted sample no report exists. The error path retires the service, and
only a new start makes another. -/
theorem portal_write_refused : Spec.portal_write_refused := by
  refine ⟨?_,?_,?_⟩
  · intro σ μ ε ρ p mode config name data now address complete uid stop first bus initial current run
      bytes msg host ready time seen link work
    refine ⟨fun denied n => Witnessed.no_injection work denied n,fun err closed => ?_⟩
    have refused := write_refused (current := current) host time bytes 0 err closed
    refine ⟨refused.2.2.1,(peerClosed_service _ closed).2.1,?_⟩
    obtain ⟨openBus,⟨x,out,requested,available,vsync,latching,start,rfl⟩,path,live⟩ := id run
    obtain ⟨_,_,_,_,_,_,classify⟩ :=
      portal_attempt_history requested available vsync latching openBus start path live link work
    obtain ⟨_,_,_,_,_,_,job,_,_,h,_⟩ := classify msg seen
    exact ⟨job,h.retained,fun room told answer => run.told link h.retained room err answer⟩
  · intro β σ μ ε ρ stop lost later gone path
    have none := path.retired gone
    refine ⟨none,fun bus live => ?_⟩
    cases live with
    | pending link => rw [none] at link; contradiction
    | collected write link =>
      obtain ⟨_,previous⟩ := sent_prior write link
      rw [none] at previous
      contradiction
  · intro σ μ ε address complete uid now fresh openBus
    obtain ⟨queue,_,_,job,_,idle,_,wire,auth,session,storage⟩ := portal_restart openBus
    refine ⟨queue,job,fun _ _ seen => ?_,wire,auth,session,fun bytes offset pending => ?_⟩
    · have := seen.1
      rw [idle] at this
      contradiction
    · obtain ⟨_,_,_,other⟩ := Pump.State.pending pending
      exact ⟨other.1.symm.trans storage.1,other.2.1.symm.trans storage.2.1⟩

/-- C-1. Follow a timely sample through the scheduler, the writer and the pump. -/
theorem portal_write_permitted : Spec.portal_write_permitted := by
  intro σ μ ε ρ p mode config name data now address complete uid stop first bus initial current run
    bytes offset msg cursor seen
  obtain ⟨openBus,⟨x,out,requested,available,vsync,latching,start,rfl⟩,path,live⟩ := run
  obtain ⟨settings,entries,past,proof,trace⟩ :=
    service_checked_history requested available vsync latching openBus start path live
  obtain ⟨_,_,_,_,_,_,job,req,_,h,_⟩ := (proof.occupied_handoff cursor).observed proof.launch seen
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,request,_⟩ := h.source
  have roomy : ∀ host, Held stop current host → host.notices.length ≤ Limits.default.eventQueue :=
    fun _ held => held.room path (Nat.zero_le _)
  refine ⟨job,req,h.retained,request,live.held,roomy,fun host link => ⟨h.permit_live proof link,?_,?_,?_⟩⟩
  · intro ready time available writable up fine turn settled
    exact Loop.State.work_write_iff.mpr
      ⟨bus,link,available,cursor,fun zero _ => ⟨up,fine,settled zero⟩,writable,turn⟩
  · refine fun n fits => ⟨fun zero sample permit => ?_,fun positive => ?_⟩
    · exact ⟨⟨n,some sample,fits,zero,permit⟩,rfl,rfl⟩
    · exact ⟨⟨n,none,fits,positive⟩,rfl⟩
  · intro ready time work room report
    exact write_accepted (trace.calls.opened (Pump.start_ok proof.launch).2.2.1) link work (room.elim (roomy host) id) report.fits

end PortalWriteHistory

end LeanGtk.Proofs
