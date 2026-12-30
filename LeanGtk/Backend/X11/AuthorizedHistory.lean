import LeanGtk.Backend.X11.HandoffHistory

/-! # Observed X11 portal handoffs (Plan.md §4.11 C-0, review/PLAN.md §3c)

Identify a protected method by the current dispatch flag and decoded
message kind. The observation contains no job, source, history position
or ledger. Reported byte counts and the transport clock are inputs.
The IO binding and its lock are separate results in Driver.
-/

namespace LeanGtk.Driver.XHost.Source

open DBus Portal.Dispatch

variable {σ μ ε ρ : Type} {address : Address} {complete : Completion → Option μ}
  {uid : UInt32} {firstBus bus : Loop.Service (Model μ ε) σ μ ε}
  {profile : Option Windows.Restricted.Profile} {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
  {beginning current : Batch (Model μ ε) σ μ ε ρ}
  {settings : Option (Runtime.Config μ .default)}
  {entries : List (Windows.History.Entry σ μ ε ρ .default)}
  {past earlierCalls suffix : List (Call σ μ ε)} {bytes : ByteArray} {offset : Nat}
  {prior : Endpoint (Model μ ε) σ μ ε}
  {u : Loop.Update σ μ ε} {d : Decision μ ε .default}
  {job : Portal.Dispatch.Job μ ε} {req : Portal.Commands.Prepared}
  {w : Session.Write .default} {msg : Wire.Message}
  {o : Pump.Output (Model μ ε) (Loop.Update σ μ ε) (Notice μ) .default}
  {host : Loop.State (Model μ ε) σ μ ε ρ} {r : Posix.Ready} {t sample now : Instant}
  {config : X11.Backend.Config μ .default} {name data : ByteArray} {stop : Option Duration}
  {x : X11.Multi.State σ μ ε ρ .default} {out : X11.Multi.Output μ ε}

/-- Independent observation of a method-call message on a pending portal
job. No assertion about the message body, destination or serial. -/
def PendingCall (bus : Loop.Service (Model μ ε) σ μ ε) (bytes : ByteArray)
    (msg : Wire.Message) : Prop :=
  bus.pump.model.callPending = true ∧ Wire.Message.decode .default bytes = .ok msg ∧ msg.kind = 1

/-- Every protected singleton has such an observation, and its exact
headers, payload and serial survive transport retries. -/
theorem Emission.observed
    (h : Emission address complete uid firstBus bus profile p mode settings entries past bytes offset
      earlierCalls suffix prior u o d job req w) :
    ∃ m, PendingCall bus bytes m ∧ Pump.CallHeaders m (Portal.Dispatch.method req.payload) ∧
      m.body = (Portal.Dispatch.method req.payload).body ∧ m.serial = w.serial := by
  obtain ⟨m,_,read,headers,serial,body⟩ := h.batch.message
  exact ⟨m,⟨h.call_pending,read,headers.2.1⟩,headers,body,serial⟩

/-- Classify the independent observation. A retained flag during an
ignored event cannot make the protocol response into a method call. -/
theorem Handoff.observed
    (h : Handoff address complete uid firstBus bus profile p mode settings entries past bytes offset)
    (launch : Pump.start .default (Loop.portals σ μ ε address complete).config uid = .ok firstBus.pump)
    (seen : PendingCall bus bytes msg) :
    ∃ earlierCalls suffix prior u o d job req w,
      Emission address complete uid firstBus bus profile p mode settings entries past bytes offset
        earlierCalls suffix prior u o d job req w ∧
      Pump.CallHeaders msg (Portal.Dispatch.method req.payload) ∧ msg.body = (Portal.Dispatch.method req.payload).body ∧
      msg.serial = w.serial := by
  obtain ⟨pending,read,call⟩ := seen
  cases h with
  | startup _ frame =>
    rw [frame.held.preserves.1,(Pump.start_ok launch).2.1] at pending
    cases pending
  | @protocol prior pre post i chunk wire reply o frame before _ selected session fed _ eq same =>
    have nonempty : reply.send ≠ .empty := by
      intro no
      have lt := (Pump.State.pending frame.held.pending).1
      rw [eq,no] at lt
      exact Nat.not_lt_zero _ lt
    rw [eq] at read
    have unnamed := Session.State.feed_call_before_registration fed nonempty read call
    have initial := (before.reachable launch).initial selected.1
      ((session.name selected.1).trans unnamed)
    rw [same,initial] at pending
    cases pending
  | controls _ _ _ _ allowed same =>
    rw [same,allowed.pending] at pending
    contradiction
  | method emitted =>
    obtain ⟨m,observed,headers,body,serial⟩ := emitted.observed
    cases Except.ok.inj (read.symm.trans observed.2.1)
    exact ⟨_,_,_,_,_,_,_,_,_,emitted,headers,body,serial⟩

/-- Every fresh connection, including one after an earlier disconnect,
starts with the authentication buffer at zero. It inherits no command,
pending method, shown dialog or charged queue entry. -/
theorem portal_restart
    (openBus : Loop.start (Loop.portals σ μ ε address complete).config uid now
      (Loop.portals σ μ ε address complete).hooks = .ok firstBus) :
    firstBus.queue = #[] ∧ firstBus.cost = 0 ∧ firstBus.excess = none ∧
    firstBus.pump.model.job = none ∧ firstBus.pump.model.shown = none ∧
    firstBus.pump.model.callPending = false ∧ firstBus.pump.uniqueName = none ∧
    ∃ wire auth, Session.start .default address uid = .ok (wire,auth) ∧
      firstBus.pump.Storage auth 0 .empty false := by
  obtain ⟨_,queue,excess,cost,_,launch⟩ := Loop.start_queue openBus
  obtain ⟨_,model,live,wire,auth,start,storage⟩ := Pump.start_ok launch
  obtain ⟨other,_,fresh,session⟩ := Pump.start_session launch
  refine ⟨queue,cost,excess,?_,?_,?_,(session.name live).trans (Session.start_name fresh),
    wire,auth,start,storage⟩
  all_goals rw [model]; rfl

/-- No later returned batch or intermediate collection revives a service.
To make another handoff a driver must establish a new connection. -/
theorem retired_boundary {next : Batch (Model μ ε) σ μ ε ρ}
    (path : Batch.Reached stop current next) (gone : current.loop.service = none) :
    ¬ Boundary stop next bus := by
  have none := path.retired gone
  intro edge
  cases edge with
  | pending link => rw [none] at link; contradiction
  | collected sent link =>
    have after := (Loop.State.sent_service sent).2.2
    split at after <;> rw [after.1,none] at link <;> contradiction

/-- The actual response path for an exception, including a refusal
before native send. A close error cannot put the service back. -/
theorem write_refused (host : Loop.State (Model μ ε) σ μ ε ρ)
    (time : Instant) (bytes : ByteArray) (offset : Nat) (err : Error) (closed : Result Unit) :
    let failed := serviceResult host time (.ok (.write bytes offset)) (.error err)
    failed = host.failed err ∧ failed.service = none ∧
    (peerClosed failed closed).service = none ∧
    ∀ later, (peerClosed failed closed).permit current.display current.out later = false := by
  have gone := (host.failed_once err err).1
  have retired := (peerClosed_service (host.failed err) closed).1.trans gone
  refine ⟨rfl,gone,retired,fun _ => ?_⟩
  change (peerClosed (host.failed err) closed).permit _ _ _ = false
  simp [Loop.State.permit,retired]

/-- Follow a reported count through the actual service result if the
connection survives. An overcount cannot be retained. At completion the
buffer clears, while the model still awaits the portal's reply. -/
theorem write_progress (link : host.service = some bus)
    (work : host.work current.display current.out r t = .ok (.write bytes offset))
    {n : Nat} {next : Loop.Service (Model μ ε) σ μ ε}
    (live : (serviceResult host t (.ok (.write bytes offset)) (.ok n)).service = some next) :
    next.queue = bus.queue ∧ next.cost = bus.cost ∧ next.pump.model = bus.pump.model ∧
    offset + n ≤ bytes.size ∧
    next.pump.write? = (if offset + n < bytes.size then some (bytes,offset+n) else none) ∧
    (n = 0 → next.pump = bus.pump) := by
  obtain ⟨other,found,writes⟩ := Loop.State.work_write_iff.mp work
  cases Option.some.inj (link.symm.trans found)
  change (host.serviceStep (.written n) t).service = some next at live
  obtain ⟨result,ok,_,kept,_⟩ := Loop.State.serviceStep_live link live
  obtain ⟨same,size,buffer,_⟩ := Pump.History.progress writes.2.1 ok
  obtain ⟨queue,cost⟩ := Loop.State.serviceStep_preserved link live rfl
  rw [kept.pump]
  refine ⟨queue,cost,same.keeps.1,size,buffer,?_⟩
  rintro rfl
  cases Except.ok.inj (ok.symm.trans (Pump.History.zero (Pump.History.step_open ok) writes.2.1))
  rfl

/-- The service drops a protected frame when its peer disconnects.
The exact job determines the first disconnect answer. Event queue
overflow can suppress notices, but cannot retain the service. -/
theorem Emission.disconnect
    (h : Emission address complete uid firstBus bus profile p mode settings entries past bytes offset
      earlierCalls suffix prior u o d job req w)
    (proof : Evidence address complete uid firstBus bus profile p mode
      beginning current settings entries past)
    (link : host.service = some bus) (time : Instant) :
    let reason := Error.protocol "D-Bus" "the connection to the portal was lost"
    bus.pump.model.disconnected.toList.head? = some (ended job.owner job.receipt (some reason)) ∧
    (host.serviceStep .eof time).service = none ∧
    (host.serviceStep .eof time).permit current.display current.out time = false := by
  have guarded : bus.hooks.protectedWrite bus.pump.model = true := by
    rw [proof.hooks]; exact h.call_pending
  have writing : bus.pump.write?.isSome = true := by rw [h.frame.held.pending]; rfl
  rw [Loop.State.protected_disconnect link writing guarded]
  have gone := (host.failed_once (.protocol "D-Bus" "peer closed during dispatch")
    (.protocol "D-Bus" "peer closed during dispatch")).1
  refine ⟨?_,gone,by simp [Loop.State.permit,gone]⟩
  rw [State.disconnected_exact,h.retained]
  rfl

/-- An attempt at zero either accepts the exact request or refuses it.
A positive cursor is only a continuation of the same stored message.
The positive count comes from a transport reply, never a grant. -/
def Attempt (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (settings : Option (Runtime.Config μ .default))
    (entries : List (Windows.History.Entry σ μ ε ρ .default))
    (current : Batch (Model μ ε) σ μ ε ρ) (host : Loop.State (Model μ ε) σ μ ε ρ)
    (bus : Loop.Service (Model μ ε) σ μ ε) (job : Portal.Dispatch.Job μ ε)
    (req : Portal.Commands.Prepared) (w : Session.Write .default)
    (bytes : ByteArray) (offset : Nat) (suffix : List (Call σ μ ε)) (sample : Instant) : Prop :=
  let permit := host.permit current.display current.out sample
  let checked := PermitAt profile p mode settings entries current bus job req sample
  bytes = w.bytes ∧ offset = (suffix.map acknowledged).sum ∧
  bus.pump.write? = some (w.bytes,offset) ∧ bus.pump.model.Tracks w.serial ∧
  bus.pump.model.job = some job ∧ bus.pump.model.pending? = some req.payload ∧
  ((offset = 0 ∧ (∀ left n right, suffix = left ++ .written n :: right → n = 0) ∧
      ((permit = true ∧ checked) ∨ (permit = false ∧ ¬ checked))) ∨
   (0 < offset ∧ offset < w.bytes.size ∧
     ∃ left n right, suffix = left ++ .written n :: right ∧ 0 < n ∧
       ∃ earlier : Loop.State (Model μ ε) σ μ ε ρ, ∃ old next x out r t,
         earlier.service = some old ∧
         earlier.work x out r t = .ok (.write w.bytes (left.map acknowledged).sum) ∧
         (earlier.serviceStep (.written n) t).service = some next ∧
         old.pump.model = bus.pump.model ∧
         old.pump.write? = some (w.bytes,(left.map acknowledged).sum) ∧
         next.pump.write? = some (w.bytes,(left.map acknowledged).sum+n) ∧
         Calls ρ bus.hooks next.pump right bus.pump))

/-- Derive both the continuation cursor and the decision at the actual
sample, without assuming an earlier zero acknowledgment had a permit. -/
theorem Emission.attempt
    (h : Emission address complete uid firstBus bus profile p mode settings entries past bytes offset
      earlierCalls suffix prior u o d job req w)
    (proof : Evidence address complete uid firstBus bus profile p mode
      beginning current settings entries past)
    (link : host.service = some bus) (sample : Instant) :
    Attempt profile p mode settings entries current host bus job req w bytes offset suffix sample := by
  obtain ⟨same,_,_,sum,lt,_⟩ := h.frame.held.preserves
  refine ⟨h.batch.data,sum,by rw [← h.batch.data]; exact h.frame.held.pending,
    h.tracked,h.retained,h.pending,?_⟩
  by_cases zero : offset = 0
  · refine .inl ⟨zero,?_,?_⟩
    · intro left n right split
      exact Nat.eq_zero_of_not_pos fun gt =>
        (Nat.ne_of_gt (h.frame.held.positive.mpr ⟨left,n,right,split,gt⟩)) zero
    · have exactCheck := h.permit_iff proof link sample
      cases ok : host.permit current.display current.out sample with
      | true => exact .inl ⟨rfl,exactCheck.mp ok⟩
      | false => exact .inr ⟨rfl,fun checked => Bool.false_ne_true (ok.symm.trans (exactCheck.mpr checked))⟩
  · have positive := Nat.pos_of_ne_zero zero
    obtain ⟨left,n,right,split,gt⟩ := h.frame.held.positive.mp positive
    obtain ⟨earlier,old,next,x,out,r,t,_,connected,_,work,live,model,before,after,_,rest⟩ :=
      h.progress split
    rw [h.batch.data] at lt
    exact .inr ⟨positive,lt,left,n,right,split,gt,earlier,old,next,x,out,r,t,connected,work,live,
      model.trans same.symm,before,after,
      by rw [proof.hooks,← proof.initialHooks]; exact rest⟩

/-- A permit cannot be reused for a later retry beyond its own deadline,
even when all other inputs to the permit remain fixed. -/
theorem Emission.expires
    (h : Emission address complete uid firstBus bus profile p mode settings entries past bytes offset
      earlierCalls suffix prior u o d job req w)
    (proof : Evidence address complete uid firstBus bus profile p mode
      beginning current settings entries past)
    (link : host.service = some bus)
    (permit : host.permit current.display current.out sample = true) :
    ∃ cfg issued, settings = some cfg ∧
      Windows.History.ValidatedMint profile mode p cfg true entries job.owner req.token issued ∧
      sample - current.display.epoch ≤ issued + Limits.default.activationWindow ∧
      ∀ later, issued + Limits.default.activationWindow < later - current.display.epoch →
        host.permit current.display current.out later = false := by
  obtain ⟨_,cfg,_,issued,_,rfl,_,_,_,_,_,request,_,_,_,valid,_,_,bound⟩ :=
    (h.permit_iff proof link sample).mp permit
  exact ⟨cfg,issued,rfl,valid,bound,fun _ late => Loop.portals_expired link proof.hooks
    h.call_pending proof.history h.retained request valid late⟩

/-- Every scheduled write, classified from the real starts and the
selected operation. The handoff retains the three non-method origins
separately. All pending calls carry an exact command, reply correlation,
and decision for each sample. -/
theorem portal_attempt_history (requested available vsync latching : Bool)
    (openBus : Loop.start (Loop.portals σ μ ε address complete).config uid now
      (Loop.portals σ μ ε address complete).hooks = .ok firstBus)
    (start : X11.Multi.start p config name data mode now = .ok (x,out))
    (path : Batch.Reached stop
      (desktop address complete firstBus x out requested available vsync latching) current)
    (live : Boundary stop current bus) (link : host.service = some bus)
    (work : host.work current.display current.out r t = .ok (.write bytes offset)) :
    bus.Writes current.display current.out r t bytes offset ∧
    ∃ settings entries past, Evidence address complete uid firstBus bus none p mode
      (desktop address complete firstBus x out requested available vsync latching)
      current settings entries past ∧
      Handoff address complete uid firstBus bus none p mode settings entries past bytes offset ∧
      ∀ msg, PendingCall bus bytes msg →
        ∃ earlierCalls suffix prior u o d job req w,
          Emission address complete uid firstBus bus none p mode settings entries past bytes offset
            earlierCalls suffix prior u o d job req w ∧
          Pump.CallHeaders msg (method req.payload) ∧ msg.body = (method req.payload).body ∧
          msg.serial = w.serial ∧
          ∀ sample, Attempt none p mode settings entries current host bus job req w
            bytes offset suffix sample := by
  obtain ⟨settings,entries,past,proof⟩ :=
    service_source_history requested available vsync latching openBus start path live
  obtain ⟨writes,handoff⟩ := proof.pump_handoff link work
  refine ⟨writes,settings,entries,past,proof,handoff,?_⟩
  intro msg seen
  obtain ⟨earlierCalls,suffix,prior,u,o,d,job,req,w,h,headers,body,serial⟩ :=
    handoff.observed proof.launch seen
  exact ⟨earlierCalls,suffix,prior,u,o,d,job,req,w,h,headers,body,serial,h.attempt proof link⟩

/-- Observe just the selected operation, live service, bytes, dispatch
flag and successful permit at the independent attempt sample. This is a
handoff to transport, with no claim about a native return count. -/
structure ObservedStart (current : Batch (Model μ ε) σ μ ε ρ)
    (host : Loop.State (Model μ ε) σ μ ε ρ) (bus : Loop.Service (Model μ ε) σ μ ε)
    (r : Posix.Ready) (t sample : Instant) (bytes : ByteArray) (msg : Wire.Message) : Prop where
  link : host.service = some bus
  work : host.work current.display current.out r t = .ok (.write bytes 0)
  seen : PendingCall bus bytes msg
  permit : host.permit current.display current.out sample = true

/-- Every permitted protected start yields this independent observation.
No caller needs to guess how the wire message was encoded. -/
theorem Emission.observed_start
    (h : Emission address complete uid firstBus bus profile p mode settings entries past bytes 0
      earlierCalls suffix prior u o d job req w)
    (link : host.service = some bus)
    (work : host.work current.display current.out r t = .ok (.write bytes 0))
    (permit : host.permit current.display current.out sample = true) :
    ∃ msg, ObservedStart current host bus r t sample bytes msg := by
  obtain ⟨msg,seen,_⟩ := h.observed
  exact ⟨msg,link,work,seen,permit⟩

/-- Recover a validated mint for the original owner's exact request from
an observed protected start, including a newly permitted retry. Neither
a generating frame nor a ledger correspondence is an input. -/
theorem portal_handoff_has_mint (requested available vsync latching : Bool)
    (openBus : Loop.start (Loop.portals σ μ ε address complete).config uid now
      (Loop.portals σ μ ε address complete).hooks = .ok firstBus)
    (start : X11.Multi.start p config name data mode now = .ok (x,out))
    (path : Batch.Reached stop
      (desktop address complete firstBus x out requested available vsync latching) current)
    (live : Boundary stop current bus)
    (observed : ObservedStart current host bus r t sample bytes msg) :
    ∃ settings entries past earlierCalls suffix prior u o d job req w,
      Evidence address complete uid firstBus bus none p mode
        (desktop address complete firstBus x out requested available vsync latching)
        current settings entries past ∧
      Emission address complete uid firstBus bus none p mode settings entries past bytes 0
        earlierCalls suffix prior u o d job req w ∧
      Pump.CallHeaders msg (method req.payload) ∧ msg.body = (method req.payload).body ∧
      msg.serial = w.serial ∧
      PermitAt none p mode settings entries current bus job req sample := by
  obtain ⟨_,settings,entries,past,proof,_,classify⟩ :=
    portal_attempt_history requested available vsync latching openBus start path live
      observed.link observed.work
  obtain ⟨earlierCalls,suffix,prior,u,o,d,job,req,w,h,headers,body,serial,_⟩ :=
    classify msg observed.seen
  exact ⟨settings,entries,past,earlierCalls,suffix,prior,u,o,d,job,req,w,proof,h,headers,body,
    serial,(h.permit_iff proof observed.link sample).mp observed.permit⟩

/-- Refusal preserves the provenance of the denied request. If the
transport reports an error, the actual result retires this connection
even if closing it also fails. No particular IO response is assumed. -/
theorem portal_handoff_refused (requested available vsync latching : Bool)
    (openBus : Loop.start (Loop.portals σ μ ε address complete).config uid now
      (Loop.portals σ μ ε address complete).hooks = .ok firstBus)
    (start : X11.Multi.start p config name data mode now = .ok (x,out))
    (path : Batch.Reached stop
      (desktop address complete firstBus x out requested available vsync latching) current)
    (live : Boundary stop current bus) (link : host.service = some bus)
    (work : host.work current.display current.out r t = .ok (.write bytes 0))
    (seen : PendingCall bus bytes msg)
    (refused : host.permit current.display current.out sample = false) :
    ∃ settings entries past earlierCalls suffix prior u o d job req w,
      Evidence address complete uid firstBus bus none p mode
        (desktop address complete firstBus x out requested available vsync latching)
        current settings entries past ∧
      Emission address complete uid firstBus bus none p mode settings entries past bytes 0
        earlierCalls suffix prior u o d job req w ∧
      Pump.CallHeaders msg (method req.payload) ∧ msg.body = (method req.payload).body ∧
      msg.serial = w.serial ∧
      ¬ PermitAt none p mode settings entries current bus job req sample ∧
      ∀ err closed, (peerClosed (serviceResult host t (.ok (.write bytes 0)) (.error err))
        closed).service = none := by
  obtain ⟨_,settings,entries,past,proof,_,classify⟩ :=
    portal_attempt_history requested available vsync latching openBus start path live link work
  obtain ⟨earlierCalls,suffix,prior,u,o,d,job,req,w,h,headers,body,serial,_⟩ :=
    classify msg seen
  refine ⟨settings,entries,past,earlierCalls,suffix,prior,u,o,d,job,req,w,proof,h,headers,body,
    serial,?_,fun err closed => (write_refused (current := current) host t bytes 0 err closed).2.2.1⟩
  rw [← h.permit_iff proof link,refused]
  exact Bool.false_ne_true

/-! ## Approval at the actual checked report -/

open Posix (WriteReport)

variable {n : Nat}

/-- The reported zero-offset count is bounded and was produced only
after the permit succeeded. Both zero progress and a complete first
write require this evidence. -/
theorem checked_first (called : Witnessed host current.display current.out r t (.written n))
    (work : host.work current.display current.out r t = .ok (.write bytes 0)) :
    n ≤ bytes.size ∧
    ∃ report : WriteReport bytes 0 (host.permit current.display current.out),
      report.count = n ∧ ∃ sample, report.sample = some sample ∧
        host.permit current.display current.out sample = true := by
  obtain ⟨_,_,selected,report,rfl⟩ := called.written
  rw [work] at selected
  cases selected
  exact ⟨by simpa using report.fits,report,rfl,report.first⟩

/-- Even a complete first write, where no later cursor exists, must
have an approved sample for the exact protected call and receipt.
The native result need not produce a surviving service or display turn. -/
theorem portal_reported_start (requested available vsync latching : Bool)
    (openBus : Loop.start (Loop.portals σ μ ε address complete).config uid now
      (Loop.portals σ μ ε address complete).hooks = .ok firstBus)
    (start : X11.Multi.start p config name data mode now = .ok (x,out))
    (path : Batch.Reached stop
      (desktop address complete firstBus x out requested available vsync latching) current)
    (live : Boundary stop current bus) (link : host.service = some bus)
    (work : host.work current.display current.out r t = .ok (.write bytes 0))
    (called : Witnessed host current.display current.out r t (.written n))
    (seen : PendingCall bus bytes msg) :
    n ≤ bytes.size ∧
    ∃ report : WriteReport bytes 0 (host.permit current.display current.out),
      report.count = n ∧ ∃ sample, report.sample = some sample ∧
      ObservedStart current host bus r t sample bytes msg ∧
      ∃ settings entries past earlierCalls suffix prior u o d job req w,
        Evidence address complete uid firstBus bus none p mode
          (desktop address complete firstBus x out requested available vsync latching)
          current settings entries past ∧
        Emission address complete uid firstBus bus none p mode settings entries past bytes 0
          earlierCalls suffix prior u o d job req w ∧
        Pump.CallHeaders msg (method req.payload) ∧ msg.body = (method req.payload).body ∧
        msg.serial = w.serial ∧ PermitAt none p mode settings entries current bus job req sample := by
  obtain ⟨size,report,count,sample,taken,approved⟩ := checked_first called work
  have observation : ObservedStart current host bus r t sample bytes msg :=
    ⟨link,work,seen,approved⟩
  exact ⟨size,report,count,sample,taken,observation,
    portal_handoff_has_mint requested available vsync latching openBus start path live observation⟩

private theorem first_progress (calls : List (Call σ μ ε))
    (positive : 0 < (calls.map acknowledged).sum) :
    ∃ left n right, calls = left ++ .written n :: right ∧
      (left.map acknowledged).sum = 0 ∧ 0 < n := by
  induction calls with
  | nil => simp at positive
  | cons head rest ih =>
    simp only [List.map_cons,List.sum_cons] at positive
    by_cases zero : acknowledged head = 0
    · obtain ⟨left,n,right,rfl,empty,pos⟩ := ih (by omega)
      exact ⟨head :: left,n,right,rfl,by simp [zero,empty],pos⟩
    · cases head <;> simp [acknowledged] at zero
      rename_i n
      exact ⟨[],n,rest,rfl,rfl,by omega⟩


/-- The first positive count is tied to the previous initialized prefix
for this exact job and frame. The supplied suffix belongs to the still
pending emission, so this first advance was strictly partial. -/
def ApprovedPrefix (address : Address) (complete : Completion → Option μ) (uid : UInt32)
    (firstBus bus : Loop.Service (Model μ ε) σ μ ε) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (stop : Option Duration)
    (beginning : Batch (Model μ ε) σ μ ε ρ)
    (bytes : ByteArray) (earlierCalls suffix : List (Call σ μ ε))
    (prior : Endpoint (Model μ ε) σ μ ε) (u : Loop.Update σ μ ε)
    (o : Pump.Output (Model μ ε) (Loop.Update σ μ ε) (Notice μ) .default)
    (d : Decision μ ε .default) (job : Portal.Dispatch.Job μ ε)
    (req : Portal.Commands.Prepared) (w : Session.Write .default) : Prop :=
  ∃ left n right, suffix = left ++ .written n :: right ∧
    (left.map acknowledged).sum = 0 ∧ 0 < n ∧ n < bytes.size ∧
    ∃ batch old next, ∃ earlier : Loop.State (Model μ ε) σ μ ε ρ, ∃ r t,
      Batch.Reached stop beginning batch ∧ Boundary stop batch old ∧
      earlier.service = some old ∧ earlier.work batch.display batch.out r t = .ok (.write bytes 0) ∧
      Witnessed earlier batch.display batch.out r t (.written n) ∧
      (earlier.serviceStep (.written n) t).service = some next ∧
      next.pump.write? = some (bytes,n) ∧ Calls ρ firstBus.hooks next.pump right bus.pump ∧
      ∃ report : WriteReport bytes 0 (earlier.permit batch.display batch.out),
        report.count = n ∧ ∃ sample, report.sample = some sample ∧
        earlier.permit batch.display batch.out sample = true ∧
        ∃ settings entries,
          let pre := (earlierCalls ++ [.application u]) ++ left
          Evidence address complete uid firstBus old none p mode beginning batch settings entries pre ∧
          Emission address complete uid firstBus old none p mode settings entries pre bytes 0
            earlierCalls left prior u o d job req w ∧
          PermitAt none p mode settings entries batch old job req sample

/-- Earlier positive progress cannot have been injected into the pump.
Locate the first such count in the frame and invert that particular
certified call, reconstructing the authorization at its own clock. -/
theorem Emission.approved_prefix {requested available vsync latching : Bool}
    (h : Emission address complete uid firstBus bus none p mode settings entries past bytes offset
      earlierCalls suffix prior u o d job req w)
    (openBus : Loop.start (Loop.portals σ μ ε address complete).config uid now
      (Loop.portals σ μ ε address complete).hooks = .ok firstBus)
    (start : X11.Multi.start p config name data mode now = .ok (x,out))
    (trace : CheckedCalls stop (desktop address complete firstBus x out requested available vsync latching)
      firstBus past bus.pump) (pos : 0 < offset) :
    ApprovedPrefix address complete uid firstBus bus p mode stop
      (desktop address complete firstBus x out requested available vsync latching)
      bytes earlierCalls suffix prior u o d job req w := by
  rw [h.frame.held.preserves.2.2.2.1] at pos
  obtain ⟨left,k,right,split,zero,positive⟩ := first_progress suffix pos
  have parts : past = ((earlierCalls ++ [.application u]) ++ left) ++ .written k :: right := by
    simp only [h.frame.split,split,List.append_assoc]
  obtain ⟨earlier,old,next,batch,r,t,before,path,edge,front,link,_,called,live,rest⟩ :=
    trace.position parts
  obtain ⟨s,held,_⟩ := h.cursor split
  rw [zero] at held
  have eq := before.calls.unique (h.frame.formation.calls.append held.calls)
  subst s
  obtain ⟨settings',entries',proof⟩ := front.evidence openBus start
  have frame : FrameAt ρ firstBus.hooks (Loop.portals σ μ ε address complete).config uid
      firstBus.pump ((earlierCalls ++ [.application u]) ++ left) old.pump bytes 0
      (earlierCalls ++ [.application u]) left o.state := ⟨rfl,h.frame.formation,held⟩
  have original := proof.emission frame h.before h.step h.batch
  obtain ⟨data,off,work,_⟩ := called.written
  obtain ⟨other,found,writes⟩ := Loop.State.work_write_iff.mp work
  cases Option.some.inj (link.symm.trans found)
  cases Option.some.inj (held.pending.symm.trans writes.2.1)
  obtain ⟨_,report,count,sample,taken,approved⟩ := checked_first called work
  obtain ⟨_,_,_,_,pending,_⟩ := write_progress link work live
  have pending' : next.pump.write? = some (bytes,k) := by
    simp only [Nat.zero_add] at pending
    have lt : k < bytes.size := by
      have bound := h.frame.held.preserves.2.2.2.2.1
      rw [h.frame.held.preserves.2.2.2.1,split,List.map_append,List.sum_append,zero] at bound
      simp only [List.map_cons,List.sum_cons,acknowledged] at bound
      omega
    exact pending.trans (ite_eq_left lt)
  exact ⟨left,k,right,split,zero,positive,(Pump.State.pending pending').1,batch,old,next,
    earlier,r,t,path,edge,link,work,called,live,pending',rest,report,count,sample,taken,approved,
    settings',entries',proof,original,(original.permit_iff proof link sample).mp approved⟩


/-- Every positive protected cursor at a reachable desktop boundary has
a preceding, approved first-byte advance in the same connection. No
scheduled retry, job, serial, approval or ledger is an input. -/
theorem portal_cursor_approved (requested available vsync latching : Bool)
    (openBus : Loop.start (Loop.portals σ μ ε address complete).config uid now
      (Loop.portals σ μ ε address complete).hooks = .ok firstBus)
    (start : X11.Multi.start p config name data mode now = .ok (x,out))
    (path : Batch.Reached stop
      (desktop address complete firstBus x out requested available vsync latching) current)
    (live : Boundary stop current bus) (cursor : bus.pump.write? = some (bytes,offset))
    (positive : 0 < offset) (seen : PendingCall bus bytes msg) :
    let initial := desktop address complete firstBus x out requested available vsync latching
    ∃ settings entries past earlierCalls suffix prior u o d job req w,
      Evidence address complete uid firstBus bus none p mode initial current settings entries past ∧
      CheckedCalls stop initial firstBus past bus.pump ∧
      Emission address complete uid firstBus bus none p mode settings entries past bytes offset
        earlierCalls suffix prior u o d job req w ∧
      Pump.CallHeaders msg (method req.payload) ∧ msg.body = (method req.payload).body ∧
      msg.serial = w.serial ∧
      ApprovedPrefix address complete uid firstBus bus p mode stop initial bytes
        earlierCalls suffix prior u o d job req w := by
  obtain ⟨settings,entries,past,proof,trace⟩ :=
    service_checked_history requested available vsync latching openBus start path live
  obtain ⟨earlierCalls,suffix,prior,u,o,d,job,req,w,h,headers,body,serial⟩ :=
    (proof.occupied_handoff cursor).observed proof.launch seen
  exact ⟨settings,entries,past,earlierCalls,suffix,prior,u,o,d,job,req,w,
    proof,trace,h,headers,body,serial,h.approved_prefix openBus start trace positive⟩


/-- Invert the supplied report itself, preserving the actual timestamp
even if two permitted attempts returned the same count. This statement
also applies before a terminal or unsuccessful service transition. -/
theorem portal_exact_report (requested available vsync latching : Bool)
    (openBus : Loop.start (Loop.portals σ μ ε address complete).config uid now
      (Loop.portals σ μ ε address complete).hooks = .ok firstBus)
    (start : X11.Multi.start p config name data mode now = .ok (x,out))
    (path : Batch.Reached stop
      (desktop address complete firstBus x out requested available vsync latching) current)
    (live : Boundary stop current bus) (link : host.service = some bus)
    (work : host.work current.display current.out r t = .ok (.write bytes 0))
    (report : WriteReport bytes 0 (host.permit current.display current.out))
    (seen : PendingCall bus bytes msg) :
    report.count ≤ bytes.size ∧
    (plain (host.permit current.display current.out)
      (.ok (.write bytes 0) : Result (Loop.Work σ μ ε)) (.ok report)).bind
        (serviceDecision (.ok (.write bytes 0))) = .ok (some (.written report.count)) ∧
    ∃ sample, report.sample = some sample ∧
      ObservedStart current host bus r t sample bytes msg ∧
      ∃ settings entries past earlierCalls suffix prior u o d job req w,
        Evidence address complete uid firstBus bus none p mode
          (desktop address complete firstBus x out requested available vsync latching)
          current settings entries past ∧
        Emission address complete uid firstBus bus none p mode settings entries past bytes 0
          earlierCalls suffix prior u o d job req w ∧
        Pump.CallHeaders msg (method req.payload) ∧ msg.body = (method req.payload).body ∧
        msg.serial = w.serial ∧ PermitAt none p mode settings entries current bus job req sample := by
  obtain ⟨sample,taken,approved⟩ := report.first
  have observation : ObservedStart current host bus r t sample bytes msg :=
    ⟨link,work,seen,approved⟩
  exact ⟨by simpa using report.fits,rfl,sample,taken,observation,
    portal_handoff_has_mint requested available vsync latching openBus start path live observation⟩

/-! ## One approved start for every byte -/

/-- Protected bytes on this connection began with this write. `old` is the service of the same
connection at the turn of the write and `bus` the service now, so no other connection lies between
them. The writer reported `n` bytes, more than zero, from the first byte on. Its own sample of the
clock was permitted for the job with this owner, receipt, token and serial, no later than the
deadline of the token, and no sample after the deadline is permitted. -/
structure ApprovedStart (address : Address) (complete : Completion → Option μ) (uid : UInt32)
    (firstBus bus : Loop.Service (Model μ ε) σ μ ε) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (stop : Option Duration) (beginning : Batch (Model μ ε) σ μ ε ρ)
    (bytes : ByteArray) (serial : UInt32) (job : Portal.Dispatch.Job μ ε)
    (req : Portal.Commands.Prepared) (batch : Batch (Model μ ε) σ μ ε ρ)
    (old : Loop.Service (Model μ ε) σ μ ε) (sample : Instant) (n : Nat) : Prop where
  reached : Batch.Reached stop beginning batch
  connected : Boundary stop batch old
  later : ∃ calls, Calls ρ firstBus.hooks old.pump calls bus.pump
  cursor : old.pump.write? = some (bytes,0)
  retained : old.pump.model.job = some job
  payload : old.pump.model.pending? = some req.payload
  tracked : old.pump.model.Tracks serial
  positive : 0 < n
  fits : n ≤ bytes.size
  approved : ∃ earlier : Loop.State (Model μ ε) σ μ ε ρ, ∃ r t cfg entries past issued,
    earlier.service = some old ∧ earlier.work batch.display batch.out r t = .ok (.write bytes 0) ∧
    (∃ report : WriteReport bytes 0 (earlier.permit batch.display batch.out),
      report.count = n ∧ report.sample = some sample) ∧
    earlier.permit batch.display batch.out sample = true ∧
    Evidence address complete uid firstBus old none p mode beginning batch (some cfg) entries past ∧
    PermitAt none p mode (some cfg) entries batch old job req sample ∧
    Windows.History.ValidatedMint none mode p cfg true entries job.owner req.token issued ∧
    sample - batch.display.epoch ≤ issued + Limits.default.activationWindow ∧
    ∀ late, issued + Limits.default.activationWindow < late - batch.display.epoch →
      earlier.permit batch.display batch.out late = false

/-- A positive report at the first byte is itself the approved start. -/
theorem Emission.approved_now
    (h : Emission address complete uid firstBus bus none p mode settings entries past bytes 0
      earlierCalls suffix prior u o d job req w)
    (proof : Evidence address complete uid firstBus bus none p mode
      beginning current settings entries past)
    (path : Batch.Reached stop beginning current) (live : Boundary stop current bus)
    (link : host.service = some bus)
    (work : host.work current.display current.out r t = .ok (.write bytes 0))
    (report : WriteReport bytes 0 (host.permit current.display current.out))
    (taken : report.sample = some sample) (positive : 0 < report.count) :
    ApprovedStart address complete uid firstBus bus p mode stop beginning bytes w.serial job req
      current bus sample report.count := by
  obtain ⟨time,same,permit⟩ := report.first
  cases Option.some.inj (taken.symm.trans same)
  obtain ⟨cfg,issued,rfl,valid,bound,late⟩ := h.expires proof link permit
  exact ⟨path,live,⟨[],.start⟩,h.frame.held.pending,h.retained,h.pending,h.tracked,positive,
    by simpa using report.fits,host,r,t,cfg,entries,past,issued,link,work,⟨report,rfl,taken⟩,permit,
    proof,(h.permit_iff proof link sample).mp permit,valid,bound,late⟩

/-- The first positive count below a cursor belongs to the same connection. -/
theorem ApprovedPrefix.approved
    (h : ApprovedPrefix address complete uid firstBus bus p mode stop beginning bytes
      earlierCalls suffix prior u o d job req w) :
    ∃ batch old sample n, n ≤ (suffix.map acknowledged).sum ∧
      ApprovedStart address complete uid firstBus bus p mode stop beginning bytes w.serial job req
        batch old sample n := by
  obtain ⟨left,n,right,split,_,positive,short,batch,old,next,earlier,r,t,path,live,link,work,called,
    alive,_,rest,report,count,sample,taken,permit,settings,entries,proof,original,approval⟩ := h
  obtain ⟨cfg,issued,rfl,valid,bound,late⟩ := original.expires proof link permit
  refine ⟨batch,old,sample,n,?_,path,live,
    ⟨[.written n] ++ right,Calls.append (.more earlier .start link
      (proof.hooks.trans proof.initialHooks.symm) called.scheduled alive) rest⟩,
    original.frame.held.pending,original.retained,original.pending,original.tracked,positive,
    Nat.le_of_lt short,earlier,r,t,cfg,entries,_,issued,link,work,⟨report,count,taken⟩,permit,proof,
    approval,valid,bound,late⟩
  rw [split]
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,acknowledged]
  omega

/-- A host turn that leaves a pending buffer anywhere else took a positive count for it. No other
input of the pump moves the cursor or empties the buffer. -/
theorem _root_.LeanGtk.Driver.XHost.Serviced.moved {after : Loop.State (Model μ ε) σ μ ε ρ}
    {next : Loop.Service (Model μ ε) σ μ ε} (served : Serviced host r x out after)
    (link : host.service = some bus) (pending : bus.pump.write? = some (bytes,offset))
    (alive : after.service = some next) (moved : next.pump.write? ≠ some (bytes,offset)) :
    ∃ t n, host.work x out r t = .ok (.write bytes offset) ∧ 0 < n ∧
      Witnessed host x out r t (.written n) := by
  rcases served.witnessed alive with same | ⟨t,i,called,live⟩
  · cases Option.some.inj (link.symm.trans same)
    exact absurd pending moved
  obtain ⟨o,step,_,kept,_⟩ := Loop.State.serviceStep_live link live
  rw [kept.pump] at moved
  rcases (Pump.History.pending_step pending step).2 with ⟨n,rfl,_,view⟩ | ⟨view,_⟩
  · obtain ⟨data,off,work,_⟩ := called.written
    obtain ⟨other,found,writes⟩ := Loop.State.work_write_iff.mp work
    cases Option.some.inj (link.symm.trans found)
    cases Option.some.inj (pending.symm.trans writes.2.1)
    refine ⟨t,n,work,Nat.pos_of_ne_zero fun zero => ?_,called⟩
    rw [zero,Nat.add_zero,ite_eq_left (Pump.State.pending pending).1] at view
    exact moved view
  · exact absurd view moved

/-- Decide again with another ledger. Everything but the token is fixed by the receipt and the peer. -/
theorem prepare_again {lim : Limits} {before now : Activation.State} {peer : Portal.Commands.Peer}
    {receipt : Commands.Receipt μ ε} {req : Portal.Commands.Prepared}
    (ok : Portal.Commands.prepare lim before peer receipt = .ok req)
    (accepted : now.accepts lim req.token = true) :
    Portal.Commands.prepare lim now peer receipt = .ok req := by
  obtain ⟨_,executed,_⟩ := Portal.Commands.prepare_ok _ _ _ _ _ ok
  obtain ⟨cmd,_⟩ := Cmd.execute_checked _ _ _ _ _ executed
  have again : receipt.command.execute lim now = .ok (.privileged req.token req.operation) := by
    rw [cmd]
    cases req.operation <;> simp [Cmd.guarded,Cmd.execute,accepted]
  unfold Portal.Commands.prepare at ok ⊢
  rw [executed] at ok
  rw [again]
  exact ok

/-- After the emission nothing but the window, its token and the deadline decides. In particular a
start in time is permitted. -/
theorem Emission.permit_live
    (h : Emission address complete uid firstBus bus profile p mode settings entries past bytes offset
      earlierCalls suffix prior u o d job req w)
    (proof : Evidence address complete uid firstBus bus profile p mode
      beginning current settings entries past)
    (link : host.service = some bus) (sample : Instant) :
    host.permit current.display current.out sample = true ↔
      ∃ m window, Loop.Settled current.display current.out m ∧ live m.state job.owner = some window ∧
        (ledger m.state (sample - current.display.epoch) window).accepts .default req.token = true := by
  constructor
  · intro permit
    obtain ⟨m,_,window,_,settled,_,_,_,found,_,_,_,_,_,accepted,_⟩ :=
      (h.permit_iff proof link sample).mp permit
    exact ⟨m,window,settled,found,accepted⟩
  · rintro ⟨m,window,settled,found,accepted⟩
    apply (Loop.State.protected_permit_iff link (by rw [proof.hooks]; exact h.call_pending)).mpr
    refine ⟨m,settled,?_⟩
    rw [proof.hooks]
    change bus.pump.model.firstByte m.state (sample - current.display.epoch) = true
    obtain ⟨_,_,checked⟩ := h.batch.prepared
    obtain ⟨_,_,_,rule⟩ := h.batch.retry (current := o.state) rfl h.batch.first
    have active : bus.pump.model.active = ruleFor req.payload := by
      rw [h.frame.held.preserves.1]; exact rule
    simp [State.firstByte,State.authorize,h.call_pending,h.retained,found,
      prepare_again checked accepted,Except.toOption,active,guard]

/-- Every connection that is still served has an open pump. -/
theorem Calls.opened {first last : Endpoint (Model μ ε) σ μ ε} {policy : Loop.Hooks (Model μ ε) σ μ ε}
    (trace : Calls ρ policy first past last) (fresh : first.closed = false) : last.closed = false := by
  induction trace with
  | start => exact fresh
  | more host _ link _ _ live _ =>
    obtain ⟨_,_,opened,kept,_⟩ := Loop.State.serviceStep_live link live
    rw [kept.pump]
    exact opened

/-- An accepted count keeps the connection, moves the cursor by exactly this count, and changes
nothing of the job. The last count empties the buffer, and the job waits for its reply. -/
theorem write_accepted (opened : bus.pump.closed = false) (link : host.service = some bus)
    (work : host.work current.display current.out r t = .ok (.write bytes offset))
    (room : host.notices.length ≤ Limits.default.eventQueue) {n : Nat}
    (fits : offset + n ≤ bytes.size) :
    ∃ next, (serviceResult host t (.ok (.write bytes offset)) (.ok n)).service = some next ∧
      next.pump.model = bus.pump.model ∧
      next.pump.write? = if offset + n < bytes.size then some (bytes,offset+n) else none := by
  obtain ⟨other,found,writes⟩ := Loop.State.work_write_iff.mp work
  cases Option.some.inj (link.symm.trans found)
  obtain ⟨result,step⟩ := Pump.written_exists opened writes.2.1 (show n ≤ bytes.size - offset by omega)
  obtain ⟨_,still,_,silent,_⟩ := (Pump.History.progress writes.2.1 step).1.keeps
  have alive : ∃ next, (host.serviceStep (.written n) t).service = some next := by
    cases Loop.State.serviceStep_result link (.written n) t with
    | lost e reason _ =>
      rcases reason with ⟨no,_⟩ | failed | ⟨o,same,over,_⟩
      · cases no
      · rw [step] at failed; cases failed
      · cases Except.ok.inj (step.symm.trans same)
        simp only [still,opened,silent,Bool.false_eq_true,ite_false,Array.size_empty] at over
        omega
    | closed again gone =>
      cases Except.ok.inj (step.symm.trans again)
      rw [still,opened] at gone
      cases gone
    | active _ _ same => exact ⟨_,same⟩
  obtain ⟨next,alive⟩ := alive
  obtain ⟨_,_,model,_,cursor,_⟩ := write_progress link work (n := n) alive
  exact ⟨next,alive,model,cursor⟩

/-- The loop of `runWithPortals` from its real start. The display and the connection to the desktop
service are opened as `XHost.run` opens them, any number of turns returned, and `bus` is the service
at a point where a turn can write to it. -/
structure DesktopRun (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (config : X11.Backend.Config μ .default) (name data : ByteArray) (now : Instant)
    (address : Address) (complete : Completion → Option μ) (uid : UInt32) (stop : Option Duration)
    (firstBus : Loop.Service (Model μ ε) σ μ ε) (beginning current : Batch (Model μ ε) σ μ ε ρ)
    (bus : Loop.Service (Model μ ε) σ μ ε) : Prop where
  opened : Loop.start (Loop.portals σ μ ε address complete).config uid now
    (Loop.portals σ μ ε address complete).hooks = .ok firstBus
  started : ∃ x out requested available vsync latching,
    X11.Multi.start p config name data mode now = .ok (x,out) ∧
    beginning = desktop address complete firstBus x out requested available vsync latching
  reached : Batch.Reached stop beginning current
  boundary : Boundary stop current bus

variable {complete : Completion → Option μ}

/-- The program is told that a command ended when its connection is lost before its first byte. -/
theorem DesktopRun.told
    (run : DesktopRun p mode config name data now address complete uid stop firstBus beginning current bus)
    (link : host.service = some bus) (retained : bus.pump.model.job = some job)
    (room : host.notices.length + (bus.disconnect bus.pump.model).size + bus.queue.size ≤
      Limits.default.eventQueue) (err : Error) {told : μ}
    (answer : complete (ended job.owner job.receipt
      (some (.protocol "D-Bus" "the connection to the portal was lost"))) = some told) :
    .message job.owner told ∈ (host.failed err).notices := by
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := run.started
  have policy := (run.boundary.disconnect run.reached rfl).trans (Loop.start_queue run.opened).2.2.2.2.1
  rw [(host.failed_notices bus err link room).2,policy,Loop.portals_disconnected]
  have first : ended job.owner job.receipt
      (some (.protocol "D-Bus" "the connection to the portal was lost")) ∈ bus.pump.model.disconnected := by
    rw [← Array.mem_toList_iff,State.disconnected_exact,retained]
    simp
  have owner : (ended job.owner job.receipt
      (some (.protocol "D-Bus" "the connection to the portal was lost"))).owner = job.owner := by
    unfold ended; split <;> rfl
  simp only [List.mem_append,Array.mem_toList_iff,Array.mem_append,Array.mem_filterMap]
  exact .inr (.inl ⟨_,first,by rw [answer,owner]; rfl⟩)

end LeanGtk.Driver.XHost.Source
