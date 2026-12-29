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

end LeanGtk.Driver.XHost.Source
