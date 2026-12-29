import LeanGtk.Driver.Posix
import LeanGtk.Backend.X11.HandoffHistory

/-! # Checked service writes (Plan.md §4.11 C-0, review/PLAN.md §3c)

The decision interpreted by `Socket.writeChecked` distinguishes another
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

end LeanGtk.Driver.XHost.Source
