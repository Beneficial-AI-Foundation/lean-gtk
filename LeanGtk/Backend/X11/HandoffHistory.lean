import LeanGtk.Backend.X11.PortalHistory

/-! # X11 portal handoff provenance (review/PLAN.md §3c)

A selected protected write originates from two distinct application
updates. A FIFO submission installs the job and a later check produces
the wire message. Both updates belong to the same initialized service
trace. Scheduling alone does not establish an actual native write.
-/

namespace LeanGtk.Driver.XHost.Source

open DBus Portal.Dispatch Portal.Dispatch.History

variable {σ μ ε ρ : Type} {address : Address} {complete : Completion → Option μ}
  {uid : UInt32} {firstBus bus : Loop.Service (Model μ ε) σ μ ε}
  {profile : Option Windows.Restricted.Profile} {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
  {beginning current : Batch (Model μ ε) σ μ ε ρ}
  {settings : Option (Runtime.Config μ .default)}
  {entries : List (Windows.History.Entry σ μ ε ρ .default)}
  {past earlierCalls suffix : List (Call σ μ ε)} {bytes : ByteArray} {offset : Nat}
  {first prior created : Endpoint (Model μ ε) σ μ ε}
  {u : Loop.Update σ μ ε} {d : Decision μ ε .default}
  {job : Portal.Dispatch.Job μ ε} {req : Portal.Commands.Prepared}
  {tag : UInt32} {w : Session.Write .default}
  {o : Pump.Output (Model μ ε) (Loop.Update σ μ ε) (Notice μ) .default}

/-- Recover the release at the queue position consumed by the accepted
submission, including the unconsumed records after this position. -/
def QueueRelease (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (settings : Option (Runtime.Config μ .default))
    (entries : List (Windows.History.Entry σ μ ε ρ .default))
    (left right : List (Item μ ε)) (job : Portal.Dispatch.Job μ ε)
    (req : Portal.Commands.Prepared) : Prop :=
  let item := (job.owner,job.receipt)
  ∃ pre entry post front back config input report,
    entries = pre ++ entry :: post ∧ settings = some config ∧
    entry.budget? p config true = some input ∧ entry.report? = some report ∧
    report.records.toList = front ++ item :: back ∧
    left.Sublist (pre.flatMap Batch.records ++ front) ∧
    right.Sublist (back ++ post.flatMap Batch.records) ∧
    job.receipt.request = .privileged req.token req.operation ∧
    job.receipt.command = Cmd.guarded req.token req.operation ∧
    Windows.History.Released profile (Windows.History.staged profile mode p input).1
      entry.result report ∧ Windows.History.Checked profile (Windows.History.staged profile mode p input).1 item

theorem Evidence.release_at
    (proof : Evidence address complete uid firstBus bus profile p mode
      beginning current settings entries past)
    {left right : List (Call σ μ ε)}
    (split : past = left ++ .application u :: right) (source : u.source = some (job.owner,job.receipt))
    (request : job.receipt.request = .privileged req.token req.operation) :
    QueueRelease profile p mode settings entries (left.filterMap Loop.supplied)
      (right.filterMap Loop.supplied ++ bus.queue.toList) job req := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,fifo⟩ := proof.application split source
  obtain ⟨pre,entry,post,front,back,config,input,report,token,op,parts,cfg,ready,output,
    order,before,after,asked,cmd,release,checked⟩ := proof.origin _ _ _ fifo
  cases asked.symm.trans request
  exact ⟨pre,entry,post,front,back,config,input,report,parts,cfg,ready,output,order,before,
    after,asked,cmd,release,checked⟩

/-- The callback at the submission position is the one that accepts
this owner and receipt, before any subsequent check of this job.
The peer may acquire a bus owner and serial during processing. -/
def Submitted (ρ : Type) (address : Address) (complete : Completion → Option μ)
    (first prior : Endpoint (Model μ ε) σ μ ε) (earlierCalls : List (Call σ μ ε))
    (left : List (Call σ μ ε)) (v : Loop.Update σ μ ε) (between : List (Call σ μ ε))
    (job : Portal.Dispatch.Job μ ε) (req : Portal.Commands.Prepared) : Prop :=
  let input := Input.submit v.windows v.now (job.owner,job.receipt) job.peer.handleToken job.peer.parent
  let policy := (Loop.portals σ μ ε address complete).hooks
  earlierCalls = left ++ .application v :: between ∧ v.source = some (job.owner,job.receipt) ∧
  Loop.portalInput v = .ok input ∧
  ∃ host : Loop.State (Model μ ε) σ μ ε ρ, ∃ old next x out r t result decision window,
    Calls ρ policy first left old.pump ∧ host.service = some old ∧ old.hooks = policy ∧
    host.Scheduled x out r t (.application v) ∧
    (host.serviceStep (.application v) t).service = some next ∧
    old.queue.toList = (job.owner,job.receipt) :: next.queue.toList ∧
    Pump.step old.pump (.application v) = .ok result ∧ next.pump = result.state ∧
    old.pump.model.application input = .ok decision ∧ old.pump.model.job = none ∧
    decision.model.job = some ⟨job.owner,job.receipt,⟨"",job.peer.caller,
      job.peer.handleToken,job.peer.parent,0⟩⟩ ∧
    live v.windows job.owner = some window ∧
    (ledger v.windows v.now window).accepts .default req.token = true ∧
    Pump.Committed (Loop.portals σ μ ε address complete).config old.pump
      (Loop.portalRoute complete decision) .empty result ∧
    Calls ρ policy next.pump between prior

theorem Calls.submitted
    (trace : Calls ρ (Loop.portals σ μ ε address complete).hooks first earlierCalls prior)
    (launch : Pump.start .default (Loop.portals σ μ ε address complete).config uid = .ok first)
    {caller : String} (named : prior.uniqueName = some caller) (found : prior.model.job = some job)
    (request : job.receipt.request = .privileged req.token req.operation) :
    ∃ left v between, Submitted ρ address complete first prior earlierCalls left v between job req := by
  obtain ⟨calls,aligned,_,positions⟩ := trace.project launch
  unfold Aligned at aligned
  rw [named] at aligned
  obtain ⟨priorModel,windows,now,d,window,token,op,mem,ok,free,installed,live,asked,_,accepted⟩ :=
    aligned.origins.job job found
  cases asked.symm.trans request
  obtain ⟨before,after,split⟩ := List.mem_iff_append.mp mem
  obtain ⟨left,v,between,part,_,_,decode,_,host,old,next,x,out,r,t,result,earlier,link,hooks,
    work,keep,step,state,model,commit,later⟩ := positions _ _ _ split
  obtain ⟨source,rfl,rfl,_⟩ := Loop.portalInput_submit decode
  obtain ⟨fifo,_⟩ := Loop.State.serviceStep_queue work link keep
  change priorModel = old.pump.model at model
  subst priorModel
  exact ⟨left,v,between,part,source,decode,host,old,next,x,out,r,t,result,d,window,
    earlier,link,hooks,work,keep,by simpa [Loop.supplied,source] using fifo,step,state,
    ok,free,installed,live,accepted,commit,later⟩

/-- The original check, the session-assigned wire serial, the pending
reply and the retained buffer refer to one prepared request. -/
structure Emission (address : Address) (complete : Completion → Option μ) (uid : UInt32)
    (firstBus bus : Loop.Service (Model μ ε) σ μ ε)
    (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (settings : Option (Runtime.Config μ .default))
    (entries : List (Windows.History.Entry σ μ ε ρ .default)) (past : List (Call σ μ ε))
    (bytes : ByteArray) (offset : Nat) (earlierCalls suffix : List (Call σ μ ε))
    (prior : Endpoint (Model μ ε) σ μ ε) (u : Loop.Update σ μ ε)
    (o : Pump.Output (Model μ ε) (Loop.Update σ μ ε) (Notice μ) .default)
    (d : Decision μ ε .default) (job : Portal.Dispatch.Job μ ε)
    (req : Portal.Commands.Prepared) (w : Session.Write .default) : Prop where
  frame : FrameAt ρ firstBus.hooks (Loop.portals σ μ ε address complete).config uid firstBus.pump
    past bus.pump bytes offset (earlierCalls ++ [.application u]) suffix o.state
  before : Calls ρ firstBus.hooks firstBus.pump earlierCalls prior
  step : Pump.step prior (.application u) = .ok o
  free : prior.write? = none
  source : ∃ left v between,
    Submitted ρ address complete firstBus.pump prior earlierCalls left v between job req ∧
    QueueRelease profile p mode settings entries (left.filterMap Loop.supplied)
      ((between ++ .application u :: suffix).filterMap Loop.supplied ++ bus.queue.toList) job req
  emitted : prior.model.emit u.windows u.now = some d
  matchesPeer : req.Matches .default job.peer
  batch : MethodBatch prior u d job req 0x5052544c w o bytes
  wire : MethodWire prior d o (method req.payload)
  tracked : bus.pump.model.Tracks w.serial
  serial : w.serial ≠ 0
  pending : bus.pump.model.pending? = some req.payload
  retained : bus.pump.model.job = some job
  connection : ∃ caller calls, prior.uniqueName = some caller ∧ bus.pump.uniqueName = some caller ∧
    Connection address caller bus.pump.model calls ∧
    past.flatMap translated = calls.map (fun c => .ok c.input) ∧
    Positions address complete ρ firstBus.pump bus.pump past calls

theorem Evidence.emission
    (proof : Evidence address complete uid firstBus bus profile p mode
      beginning current settings entries past)
    (frame : FrameAt ρ firstBus.hooks (Loop.portals σ μ ε address complete).config uid firstBus.pump
      past bus.pump bytes offset (earlierCalls ++ [.application u]) suffix o.state)
    (before : Calls ρ firstBus.hooks firstBus.pump earlierCalls prior)
    (step : Pump.step prior (.application u) = .ok o)
    (batch : MethodBatch prior u d job req tag w o bytes) :
    Emission address complete uid firstBus bus profile p mode settings entries past bytes offset
      earlierCalls suffix prior u o d job req w := by
  obtain ⟨free,caller,_,windows,now,decision,j,_,prepared,named,_,decode,app,emit,
    found,_,preparedAt,_,_,_,wire,named',_⟩ :=
    (Loop.portals_adapter σ μ ε address complete).pending_step (before.reachable proof.launch)
      step batch.pending
  rw [Loop.portalInput_none _ batch.empty] at decode
  cases decode
  cases Except.ok.inj (batch.checked.symm.trans app)
  cases Option.some.inj (batch.previous.symm.trans found)
  obtain ⟨_,_,checked⟩ := batch.prepared
  cases prepare_unique checked preparedAt
  obtain ⟨request,_,matched⟩ := Portal.Commands.prepare_ok _ _ _ _ _ checked
  have before' := before
  rw [proof.initialHooks] at before'
  obtain ⟨left,v,between,submit⟩ := before'.submitted proof.launch named batch.previous request
  have split : past = left ++ .application v :: (between ++ .application u :: suffix) := by
    rw [frame.split,submit.1]
    simp [List.append_assoc]
  have release := proof.release_at split submit.2.1 request
  obtain ⟨same,unchanged,_⟩ := frame.held.preserves
  have currentName := unchanged.trans named'
  obtain ⟨calls,conn,decoded,pos⟩ := proof.connection currentName
  have actualWire := wire
  obtain ⟨session,sent,_,initial,called,singleton,_,_,_,tracked,serial,_⟩ := wire
  obtain ⟨other,start,used⟩ := batch.session
  cases initial.unique start
  cases Except.ok.inj (used.symm.trans called)
  have tagEq : tag = 0x5052544c := by
    have eq := batch.singleton.symm.trans singleton
    simpa using eq
  subst tag
  exact ⟨frame,before,step,free,⟨left,v,between,submit,release⟩,emit,matched,batch,actualWire,
    by rw [same]; exact tracked,serial,same ▸ batch.payload,same ▸ batch.retained,
    caller,calls,named,currentName,conn,decoded,pos⟩

/-- All intermediate retry positions, even repeat acknowledgments of
zero, use the same wire bytes, owner, receipt and correlation serial. -/
theorem Emission.cursor
    (h : Emission address complete uid firstBus bus profile p mode settings entries past bytes offset
      earlierCalls suffix prior u o d job req w)
    {left right : List (Call σ μ ε)} (split : suffix = left ++ right) :
    ∃ s, Holding ρ firstBus.hooks o.state bytes left s (left.map acknowledged).sum ∧
      s.write? = some (w.bytes,(left.map acknowledged).sum) ∧
      (left.map acknowledged).sum < w.bytes.size ∧
      s.model.Tracks w.serial ∧ s.model.job = some job ∧
      s.model.pending? = some req.payload ∧ s.model.callPending = true := by
  obtain ⟨s,n,held⟩ := h.frame.held.take split
  obtain ⟨same,_,_,rfl,lt,_⟩ := held.preserves
  refine ⟨s,held,?_,?_,?_,?_,?_,?_⟩
  · rw [← h.batch.data]; exact held.pending
  · rwa [← h.batch.data]
  · rw [same,← h.frame.held.preserves.1]; exact h.tracked
  · rw [same,h.batch.retained]
  · rw [same,h.batch.payload]
  · rw [same,h.batch.pending]

/-- A successful recheck concerns precisely the queued command that
produced these bytes. This implication alone does not force a recheck. -/
theorem Emission.recheck
    (h : Emission address complete uid firstBus bus profile p mode settings entries past bytes offset
      earlierCalls suffix prior u o d job req w)
    {windows : Windows.State σ μ .default} {now : Instant}
    (ok : bus.pump.model.firstByte windows now = true) :
    ∃ window, live windows job.owner = some window ∧
      Portal.Commands.prepare .default (ledger windows now window) job.peer job.receipt = .ok req ∧
      bus.pump.model.active = ruleFor req.payload ∧
      (ledger windows now window).accepts .default req.token = true := by
  obtain ⟨window,live,prepared,rule⟩ := h.batch.retry h.frame.held.preserves.1 ok
  obtain ⟨_,executed,_⟩ := Portal.Commands.prepare_ok _ _ _ _ _ prepared
  exact ⟨window,live,prepared,rule,(Cmd.execute_checked _ _ _ _ _ executed).2⟩

/-- Session bytes and allowlisted controls have no protected method
emission. A preexisting model flag alone does not identify the frame. -/
inductive Handoff (address : Address) (complete : Completion → Option μ) (uid : UInt32)
    (firstBus bus : Loop.Service (Model μ ε) σ μ ε)
    (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (settings : Option (Runtime.Config μ .default))
    (entries : List (Windows.History.Entry σ μ ε ρ .default)) (past : List (Call σ μ ε))
    (bytes : ByteArray) (offset : Nat) : Prop where
  | startup {wire post : _} (session : Session.start .default address uid = .ok (wire,bytes))
      (frame : FrameAt ρ firstBus.hooks (Loop.portals σ μ ε address complete).config uid firstBus.pump
        past bus.pump bytes offset [] post firstBus.pump)
  | protocol {prior : Endpoint (Model μ ε) σ μ ε} {pre post i chunk wire reply o : _}
      (frame : FrameAt ρ firstBus.hooks (Loop.portals σ μ ε address complete).config uid firstBus.pump
        past bus.pump bytes offset (pre ++ [i]) post o.state)
      (before : Calls ρ firstBus.hooks firstBus.pump pre prior)
      (step : Pump.step prior i = .ok o)
      (selected : Pump.History.Feeding prior i chunk) (session : prior.SessionIs wire)
      (fed : wire.feed chunk = .ok reply)
      (event : reply.event = .ignored ∨ ∃ guid, reply.event = .authenticated guid)
      (data : bytes = reply.send)
  | controls {prior base : Endpoint (Model μ ε) σ μ ε} {pre post i d reply o : _}
      (frame : FrameAt ρ firstBus.hooks (Loop.portals σ μ ε address complete).config uid firstBus.pump
        past bus.pump bytes offset (pre ++ [i]) post o.state)
      (before : Calls ρ firstBus.hooks firstBus.pump pre prior)
      (step : Pump.step prior i = .ok o)
      (cause : (∃ chunk wire response, Pump.History.Feeding prior i chunk ∧ prior.SessionIs wire ∧
          wire.feed chunk = .ok response ∧ Pump.Prepared prior chunk response base ∧
          reply = response.send) ∨
        (∃ u input, i = .application u ∧ Loop.portalInput u = .ok input ∧
          prior.model.application input = .ok d ∧ base = prior ∧ reply = .empty))
      (allowed : Housekeeping address complete base d reply o bytes)
      (same : bus.pump.model = o.state.model)
  | method {earlierCalls suffix prior u o d job req w : _}
      (emission : Emission address complete uid firstBus bus profile p mode settings entries past
        bytes offset earlierCalls suffix prior u o d job req w)

/-- Classify the actual scheduled write before observing success,
refusal or an external error. Every protected singleton has an ordered
source and an exact pending reply, including on partial continuations. -/
theorem Evidence.pump_handoff
    (proof : Evidence address complete uid firstBus bus profile p mode
      beginning current settings entries past)
    {host : Loop.State (Model μ ε) σ μ ε ρ} {r : Posix.Ready} {t : Instant}
    (link : host.service = some bus)
    (work : host.work current.display current.out r t = .ok (.write bytes offset)) :
    bus.Writes current.display current.out r t bytes offset ∧
    Handoff address complete uid firstBus bus profile p mode settings entries past bytes offset := by
  obtain ⟨writes,pre,post,created,frame,classified⟩ := proof.portal_write link work
  refine ⟨writes,?_⟩
  cases classified with
  | start initial session same => exact .startup session (initial ▸ frame)
  | installed host before link hooks work live free ok state stored same source =>
    subst created
    cases source with
    | protocol selected session fed event data =>
      exact .protocol frame before ok selected session fed event data
    | service selected session fed prepared _ controls =>
      exact .controls frame before ok (.inl ⟨_,_,_,selected,session,fed,prepared,rfl⟩) controls same
    | control app decode callback controls =>
      exact .controls frame before ok (.inr ⟨_,_,app,decode,callback,rfl,rfl⟩) controls same
    | method app pending commit batch =>
      cases app
      exact .method (proof.emission frame before ok batch)

end LeanGtk.Driver.XHost.Source
