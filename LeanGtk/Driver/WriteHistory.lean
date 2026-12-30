import LeanGtk.Driver.Posix
import LeanGtk.Backend.X11.AuthorizedHistory

/-! # Checked service writes (Plan.md §4.11 C-0, review/PLAN.md §3c)

The decision interpreted by `Socket.writeReported` distinguishes another
attempt to start the message from continuation at a positive offset.
The clock sample is supplied under the lock. Scheduling after the check,
native send behavior and the truth of reported counts remain external.
-/

namespace LeanGtk.Driver.Posix

variable {data bytes : ByteArray} {offset : Nat} {check : Nat → Bool}
  {authorize : Nat → Option ByteArray} {off : USize}

/-- At zero, the action consumes a clock sample on every attempt. It
returns the entire original buffer exactly when the check succeeds. -/
theorem writePlan_first :
    writePlan data offset check = .first authorize ↔
      offset = 0 ∧ ∀ t, authorize t = if check t then some data else none := by
  cases offset with
  | zero =>
    simp only [writePlan,WritePlan.first.injEq,true_and]
    exact ⟨fun h t => congrFun h.symm t,fun h => (funext h).symm⟩
  | succ n =>
    simp only [writePlan]
    split <;> simp

/-- Success at an observed first attempt yields a permit at its own
sample time. Earlier successful checks are irrelevant. -/
theorem writePlan_authorized {t : Nat}
    (selected : writePlan data offset check = .first authorize) :
    authorize t = some bytes ↔ offset = 0 ∧ check t = true ∧ bytes = data := by
  obtain ⟨zero,checked⟩ := writePlan_first.mp selected
  rw [checked,zero]
  cases check t <;> simp [eq_comm]

/-- Both range checks precede the conversion to a native offset. -/
theorem writePlan_invalid :
    writePlan data offset check = .invalid ↔ data.size < offset ∨ USize.size ≤ offset := by
  cases offset with
  | zero => simp [writePlan,Nat.not_le.mpr (show 0 < USize.size by have := USize.le_size; omega)]
  | succ n => simp [writePlan]; omega

/-- A continuation cannot wrap, replace the buffer, or start at zero. -/
theorem writePlan_resume :
    writePlan data offset check = .resume bytes off ↔
      0 < offset ∧ offset ≤ data.size ∧ bytes = data ∧ off.toNat = offset := by
  cases offset with
  | zero => simp [writePlan]
  | succ n =>
    simp only [writePlan]
    split
    · have := off.toNat_lt_size
      simp only [reduceCtorEq,false_iff]
      omega
    · rename_i fits
      have cast : (n+1).toUSize.toNat = n+1 := by
        rw [Nat.toUSize,USize.toNat_ofNat',Nat.mod_eq_of_lt (show n+1 < USize.size by omega)]
      constructor
      · intro ok
        cases ok
        exact ⟨by omega,by omega,rfl,cast⟩
      · rintro ⟨_,_,rfl,value⟩
        rw [USize.toNat_inj.mp (cast.trans value.symm)]

end LeanGtk.Driver.Posix

namespace LeanGtk.Driver.XHost.Source

open DBus Portal.Dispatch Posix

variable {σ μ ε ρ : Type} {address : Address} {complete : Completion → Option μ}
  {uid : UInt32} {firstBus bus : Loop.Service (Model μ ε) σ μ ε}
  {profile : Option Windows.Restricted.Profile} {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
  {settings : Option (Runtime.Config μ .default)}
  {entries : List (Windows.History.Entry σ μ ε ρ .default)}
  {past earlierCalls suffix : List (Call σ μ ε)} {bytes : ByteArray} {offset : Nat}
  {prior : Endpoint (Model μ ε) σ μ ε}
  {u : Loop.Update σ μ ε} {d : Decision μ ε .default}
  {job : Portal.Dispatch.Job μ ε} {req : Portal.Commands.Prepared}
  {w : Session.Write .default}
  {o : Pump.Output (Model μ ε) (Loop.Update σ μ ε) (Notice μ) .default}

/-- The actual serialized singleton passed the pump's display-reply
limit. Even on a 32-bit target the complete message fits in a word. -/
theorem Emission.word_bound
    (h : Emission address complete uid firstBus bus profile p mode settings entries past bytes offset
      earlierCalls suffix prior u o d job req w) : w.bytes.size < USize.size := by
  obtain ⟨session,sent,_,initial,called,cmd,serialized,_⟩ := h.wire
  obtain ⟨other,start,used⟩ := h.batch.session
  cases initial.unique start
  cases Except.ok.inj (used.symm.trans called)
  rw [cmd] at serialized
  cases serialized with
  | send _ check _ =>
    have bound := (Limits.check_eq_ok_iff ..).mp check
    change ByteArray.empty.size + w.bytes.size ≤ 16777216 at bound
    have := USize.le_size
    omega

/-- Either the lock holder needs a new sample or a positive count
already advanced this exact frame. The continuation word cannot be zero. -/
def FramePlan (bytes : ByteArray) (offset : Nat) (check : Nat → Bool)
    (post : List (Call σ μ ε)) : Prop :=
  (offset = 0 ∧
    (∀ left n right, post = left ++ .written n :: right → n = 0) ∧
    ∃ authorize, writePlan bytes offset check = .first authorize ∧
      ∀ t, (∀ sent, authorize t = some sent ↔ check t = true ∧ sent = bytes) ∧
        (authorize t = none ↔ check t = false)) ∨
  (∃ left n right off, post = left ++ .written n :: right ∧ 0 < n ∧
    writePlan bytes offset check = .resume bytes off ∧ off.toNat = offset ∧
    0 < off.toNat ∧ off.toNat < bytes.size)

private theorem plan_of_holding {s : Endpoint (Model μ ε) σ μ ε}
    (held : Holding ρ firstBus.hooks o.state bytes suffix s offset)
    (bound : bytes.size < USize.size) (check : Nat → Bool) :
    FramePlan bytes offset check suffix := by
  obtain ⟨_,_,_,_,lt,_⟩ := held.preserves
  cases offset with
  | zero =>
    refine .inl ⟨rfl,?_,_,rfl,?_⟩
    · intro left n right split
      exact Nat.eq_zero_of_not_pos fun positive =>
        (Nat.lt_irrefl 0) (held.positive.mpr ⟨left,n,right,split,positive⟩)
    · intro t
      cases check t <;> simp [eq_comm]
  | succ n =>
    obtain ⟨left,k,right,split,positive⟩ := held.positive.mp (Nat.succ_pos n)
    have exactWord : (n+1).toUSize.toNat = n+1 := by
      rw [Nat.toUSize,USize.toNat_ofNat',Nat.mod_eq_of_lt (show n+1 < USize.size by omega)]
    exact .inr ⟨left,k,right,(n+1).toUSize,split,positive,
      writePlan_resume.mpr ⟨Nat.succ_pos _,Nat.le_of_lt lt,rfl,exactWord⟩,
      exactWord,by omega,by omega⟩

/-- The currently scheduled bytes admit exactly a fresh attempt or a
positive continuation of this emitted message. A denied attempt sends
no bytes, regardless of the clock used to schedule it. -/
theorem Emission.write_plan
    (h : Emission address complete uid firstBus bus profile p mode settings entries past bytes offset
      earlierCalls suffix prior u o d job req w)
    (check : Nat → Bool) : FramePlan w.bytes offset check suffix := by
  rw [← h.batch.data]
  exact plan_of_holding h.frame.held (h.batch.data.symm ▸ h.word_bound) check

/-- For any intermediate transport position, the same split applies to
that prefix's clock check, pending serial and exact unmodified buffer.
Zero-count acknowledgments never open the continuation branch. -/
theorem Emission.cursor_plan
    (h : Emission address complete uid firstBus bus profile p mode settings entries past bytes offset
      earlierCalls suffix prior u o d job req w)
    {left right : List (Call σ μ ε)} (split : suffix = left ++ right)
    (check : Nat → Bool) :
    ∃ s, Holding ρ firstBus.hooks o.state bytes left s (left.map acknowledged).sum ∧
      s.write? = some (w.bytes,(left.map acknowledged).sum) ∧
      s.model.Tracks w.serial ∧ s.model.job = some job ∧
      s.model.pending? = some req.payload ∧ s.model.callPending = true ∧
      FramePlan w.bytes (left.map acknowledged).sum check left := by
  obtain ⟨s,held,pending,_,tracked,found,payload,flag⟩ := h.cursor split
  refine ⟨s,held,pending,tracked,found,payload,flag,?_⟩
  rw [← h.batch.data]
  exact plan_of_holding held (h.batch.data.symm ▸ h.word_bound) check

variable {beginning current : Batch (Model μ ε) σ μ ε ρ}
  {host : Loop.State (Model μ ε) σ μ ε ρ} {authorize : Nat → Option ByteArray}

/-- A first attempt at the descriptor samples its own time, independent
of the scheduler's clock. The exact buffer is authorized precisely when
the request is valid in the currently settled application history. -/
theorem Emission.authorized_at
    (h : Emission address complete uid firstBus bus profile p mode settings entries past bytes offset
      earlierCalls suffix prior u o d job req w)
    (proof : Evidence address complete uid firstBus bus profile p mode
      beginning current settings entries past)
    (link : host.service = some bus)
    (selected : writePlan bytes offset (host.permit current.display current.out) = .first authorize)
    (sample : Instant) (sent : ByteArray) :
    authorize sample = some sent ↔
      sent = w.bytes ∧ PermitAt profile p mode settings entries current bus job req sample := by
  rw [writePlan_authorized selected,h.permit_iff proof link,(writePlan_first.mp selected).1,
    h.batch.data]
  simp only [true_and,and_comm]

/-- A newly sampled time strictly past the inclusive deadline revokes
even a retry whose previous attempt obtained a permit but made no progress. -/
theorem Emission.expired_retry
    {config : Runtime.Config μ .default}
    (h : Emission address complete uid firstBus bus profile p mode (some config) entries past bytes offset
      earlierCalls suffix prior u o d job req w)
    (proof : Evidence address complete uid firstBus bus profile p mode
      beginning current (some config) entries past)
    (link : host.service = some bus)
    (selected : writePlan bytes offset (host.permit current.display current.out) = .first authorize)
    {sample issued : Instant}
    (valid : Windows.History.ValidatedMint profile mode p config true entries job.owner req.token issued)
    (late : issued + Limits.default.activationWindow < sample - current.display.epoch) :
    authorize sample = none := by
  obtain ⟨_,_,prepared⟩ := h.batch.prepared
  have request := (Portal.Commands.prepare_ok _ _ _ _ _ prepared).1
  have no := Loop.portals_expired (out := current.out) link proof.hooks h.call_pending proof.history
    h.retained request valid late
  rw [(writePlan_first.mp selected).2,no]
  rfl

/-- Even with the display snapshot held fixed, a successful check
cannot be cached. Its own history supplies the inclusive deadline after
which this same first-byte decision must refuse. -/
theorem Emission.approval_expires
    (h : Emission address complete uid firstBus bus profile p mode settings entries past bytes offset
      earlierCalls suffix prior u o d job req w)
    (proof : Evidence address complete uid firstBus bus profile p mode
      beginning current settings entries past)
    (link : host.service = some bus)
    (selected : writePlan bytes offset (host.permit current.display current.out) = .first authorize)
    {sample : Instant} {sent : ByteArray} (granted : authorize sample = some sent) :
    ∃ config issued, settings = some config ∧
      Windows.History.ValidatedMint profile mode p config true entries job.owner req.token issued ∧
      sample - current.display.epoch ≤ issued + Limits.default.activationWindow ∧
      ∀ later, issued + Limits.default.activationWindow < later - current.display.epoch →
        authorize later = none := by
  obtain ⟨_,_,config,_,issued,_,rfl,_,_,_,_,_,_,_,_,_,valid,_,_,bound⟩ :=
    (h.authorized_at proof link selected sample sent).mp granted
  exact ⟨config,issued,rfl,valid,bound,fun _ late => h.expired_retry proof link selected valid late⟩

/-- Reopening the same key cannot make this retired owner live. -/
theorem Emission.retired_retry
    (h : Emission address complete uid firstBus bus profile p mode settings entries past bytes offset
      earlierCalls suffix prior u o d job req w)
    (proof : Evidence address complete uid firstBus bus profile p mode
      beginning current settings entries past)
    (link : host.service = some bus)
    (selected : writePlan bytes offset (host.permit current.display current.out) = .first authorize)
    (gone : ∀ m, Loop.Settled current.display current.out m → m.state.roster.live job.owner = false)
    (sample : Instant) : authorize sample = none := by
  have no := Loop.portals_stale_owner (t := sample) link proof.hooks h.call_pending h.retained gone
  rw [(writePlan_first.mp selected).2,no]
  rfl

/-- At a positive offset the continuation retains the singleton message
and its cumulative byte count. At zero, every new permit is tied to its
own check time and no acknowledgment in the current suffix is positive. -/
def OffsetDecision (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (settings : Option (Runtime.Config μ .default))
    (entries : List (Windows.History.Entry σ μ ε ρ .default))
    (current : Batch (Model μ ε) σ μ ε ρ) (host : Loop.State (Model μ ε) σ μ ε ρ)
    (bus : Loop.Service (Model μ ε) σ μ ε)
    (job : Portal.Dispatch.Job μ ε) (req : Portal.Commands.Prepared) (w : Session.Write .default)
    (bytes : ByteArray) (offset : Nat) (suffix : List (Call σ μ ε)) : Prop :=
  let check := host.permit current.display current.out
  bytes = w.bytes ∧ offset = (suffix.map acknowledged).sum ∧
  ((offset = 0 ∧
    (∀ left n right, suffix = left ++ .written n :: right → n = 0) ∧
    ∃ authorize, writePlan bytes offset check = .first authorize ∧
      ∀ sample,
        (∀ sent, authorize sample = some sent ↔ sent = w.bytes ∧
          PermitAt profile p mode settings entries current bus job req sample) ∧
        (authorize sample = none ↔ check sample = false)) ∨
   (∃ left n right off, suffix = left ++ .written n :: right ∧ 0 < n ∧
     writePlan bytes offset check = .resume w.bytes off ∧ off.toNat = offset ∧
     0 < off.toNat ∧ off.toNat < w.bytes.size))

/-- Both choices are derived from the production decision. No check
result is inferred from a reported byte count. -/
theorem Emission.offset_decision
    (h : Emission address complete uid firstBus bus profile p mode settings entries past bytes offset
      earlierCalls suffix prior u o d job req w)
    (proof : Evidence address complete uid firstBus bus profile p mode
      beginning current settings entries past)
    (link : host.service = some bus) :
    OffsetDecision profile p mode settings entries current host bus job req w bytes offset suffix := by
  obtain ⟨_,_,_,total,_⟩ := h.frame.held.preserves
  refine ⟨h.batch.data,total,?_⟩
  rcases h.write_plan (host.permit current.display current.out) with
    ⟨zero,all,auth,selected,checked⟩ | ⟨left,n,right,off,split,positive,selected,rest⟩
  · rw [← h.batch.data] at selected
    exact .inl ⟨zero,all,auth,selected,fun t =>
      ⟨h.authorized_at proof link selected t,(checked t).2⟩⟩
  · exact .inr ⟨left,n,right,off,split,positive,by rw [h.batch.data]; exact selected,rest⟩

/-- Every earlier acknowledgment in the suffix belongs to a write
selected for this same frame. The plan describes the prior host and
its own permit function. A zero count leaves the pump unchanged. -/
theorem Emission.progress_plan
    (h : Emission address complete uid firstBus bus profile p mode settings entries past bytes offset
      earlierCalls suffix prior u o d job req w)
    {left right : List (Call σ μ ε)} {n : Nat}
    (split : suffix = left ++ .written n :: right) :
    let off := (left.map acknowledged).sum
    ∃ earlier : Loop.State (Model μ ε) σ μ ε ρ, ∃ old next x out r time,
      Calls ρ firstBus.hooks o.state left old.pump ∧ earlier.service = some old ∧
      earlier.work x out r time = .ok (.write w.bytes off) ∧
      FramePlan w.bytes off (earlier.permit x out) left ∧
      (earlier.serviceStep (.written n) time).service = some next ∧
      old.pump.model.Tracks w.serial ∧ old.pump.model.job = some job ∧
      old.pump.model.pending? = some req.payload ∧ old.pump.model.callPending = true ∧
      old.pump.write? = some (w.bytes,off) ∧ next.pump.write? = some (w.bytes,off+n) ∧
      (n = 0 → next.pump = old.pump) ∧ Calls ρ firstBus.hooks next.pump right bus.pump := by
  obtain ⟨earlier,old,next,x,out,r,time,before,service,_,work,live,_,pending,after,zero,rest⟩ :=
    h.progress split
  obtain ⟨s,held,_,tracked,found,payload,flag,plan⟩ := h.cursor_plan split (earlier.permit x out)
  cases before.unique held.calls
  exact ⟨earlier,old,next,x,out,r,time,before,service,work,plan,live,tracked,found,payload,flag,
    pending,after,zero,rest⟩

/-- Keep all four kinds of scheduled write. A protected observation
needs only the generating application position and the pending flag.
It supplies neither the authorized request nor a ledger equality. -/
structure OffsetHistory (address : Address) (complete : Completion → Option μ) (uid : UInt32)
    (firstBus bus : Loop.Service (Model μ ε) σ μ ε)
    (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (settings : Option (Runtime.Config μ .default))
    (entries : List (Windows.History.Entry σ μ ε ρ .default)) (past : List (Call σ μ ε))
    (current : Batch (Model μ ε) σ μ ε ρ) (host : Loop.State (Model μ ε) σ μ ε ρ)
    (bytes : ByteArray) (offset : Nat) : Prop where
  handoff : Handoff address complete uid firstBus bus profile p mode settings entries past bytes offset
  origin : ∃ pre post created,
    FrameAt ρ firstBus.hooks (Loop.portals σ μ ε address complete).config uid firstBus.pump
      past bus.pump bytes offset pre post created
  application : ∀ earlierCalls u suffix created,
    FrameAt ρ firstBus.hooks (Loop.portals σ μ ε address complete).config uid firstBus.pump
      past bus.pump bytes offset (earlierCalls ++ [.application u]) suffix created →
    bus.pump.model.callPending = true →
    ∃ prior o d job req w, created = o.state ∧
      Emission address complete uid firstBus bus profile p mode settings entries past bytes offset
        earlierCalls suffix prior u o d job req w ∧
      OffsetDecision profile p mode settings entries current host bus job req w bytes offset suffix

/-- Refine any scheduled write at an initialized evidence boundary,
including a retry or an attempt followed by failure. -/
theorem Evidence.offset_history
    (proof : Evidence address complete uid firstBus bus profile p mode
      beginning current settings entries past)
    {r : Posix.Ready} {t : Instant}
    (link : host.service = some bus)
    (work : host.work current.display current.out r t = .ok (.write bytes offset)) :
    bus.Writes current.display current.out r t bytes offset ∧
    OffsetHistory address complete uid firstBus bus profile p mode settings entries past current host
      bytes offset := by
  obtain ⟨writes,handoff⟩ := proof.pump_handoff link work
  refine ⟨writes,handoff,proof.frame writes.2.1,?_⟩
  intro earlierCalls u suffix created frame pending
  obtain ⟨prior,o,d,job,req,w,stored,h⟩ := handoff.application_pending frame pending
  exact ⟨prior,o,d,job,req,w,stored,h,h.offset_decision proof link⟩

/-- From the ordinary desktop and service starts to the checked write
decision at any live service boundary. The scheduling time is separate
from the universally quantified clock sample of each first attempt.
A reported positive count does not constitute proof of a native send. -/
theorem service_offset_history {config : X11.Backend.Config μ .default} {now : Instant}
    {name data : ByteArray} {x : X11.Multi.State σ μ ε ρ .default}
    {out : X11.Multi.Output μ ε} {stop : Option Duration} {r : Posix.Ready} {t : Instant}
    (requested available vsync latching : Bool)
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
      OffsetHistory address complete uid firstBus bus none p mode settings entries past current host
        bytes offset := by
  obtain ⟨settings,entries,past,proof⟩ :=
    service_source_history requested available vsync latching openBus start path live
  obtain ⟨writes,history⟩ := proof.offset_history link work
  exact ⟨writes,settings,entries,past,proof,history⟩

end LeanGtk.Driver.XHost.Source
