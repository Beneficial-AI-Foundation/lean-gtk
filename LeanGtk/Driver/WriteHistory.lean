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


/-! ## Approval at the actual checked report -/

variable {config : X11.Backend.Config μ .default} {now : Instant} {name data : ByteArray}
  {x : X11.Multi.State σ μ ε ρ .default} {out : X11.Multi.Output μ ε}
  {stop : Option Duration} {r : Posix.Ready} {t : Instant} {n : Nat} {msg : Wire.Message}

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

end LeanGtk.Driver.XHost.Source
