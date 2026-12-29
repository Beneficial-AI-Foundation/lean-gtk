import LeanGtk.Backend.DBus.Pump

/-! # D-Bus pump transitions (review/PLAN.md §3c, Plan.md §4.9–10)

The offset belongs to the whole immutable batch. It is not a per-message
cursor. The driver supplies the acknowledgment, so matching actual socket
writes and checking permission at the first byte are separate obligations.
-/

namespace LeanGtk.DBus.Pump.History

variable {σ α μ : Type} {lim : Limits} {cfg : Config σ α μ} {uid : UInt32}
  {s : State σ α μ lim} {out : Output σ α μ lim} {i : Input α}
  {bytes : ByteArray} {offset count : Nat}

/-- Successful prefixes of one connection. Reconnection starts a new prefix. -/
inductive Reachable (cfg : Config σ α μ) (uid : UInt32) : State σ α μ lim → Prop where
  | start {s : State σ α μ lim} : start lim cfg uid = .ok s → Reachable cfg uid s
  | next {s : State σ α μ lim} {i : Input α} {out : Output σ α μ lim} : Reachable cfg uid s → step s i = .ok out → Reachable cfg uid out.state

/-- Every reachable state still uses the handlers supplied to the launch. -/
theorem Reachable.configured (run : Reachable cfg uid s) : s.Configured cfg := by
  induction run with
  | start ok => exact (start_ok ok).1
  | next _ ok ih => exact step_configured ok ih

/-- The cursor points inside the original batch or is zero. -/
theorem Reachable.normalized (run : Reachable cfg uid s) : s.Normalized := by
  induction run with
  | start ok => exact start_normalized ok
  | next _ ok ih => exact step_normalized ok ih

/-- A successful application runs the installed callback before serialization.
It cannot append to an earlier batch. Messages are those of that same decision. -/
theorem Reachable.application (run : Reachable cfg uid s) {value : α}
    (ok : step s (.application value) = .ok out) :
    s.write? = none ∧ s.canSubmit = true ∧
    ∃ d, cfg.application s.model value = .ok d ∧ Batch s d .empty (.ok out) ∧
      out.messages = d.messages ∧ ∃ batch, out.state.Storage batch 0 .empty false := by
  obtain ⟨live,ready,d,handler,batch⟩ := (application_iff run.configured value).mp ok
  have free : s.write? = none := by simp [State.canSubmit] at ready; exact ready.1.2
  obtain ⟨staged,ending,view⟩ := run.normalized.idle free
  obtain ⟨bytes,storage⟩ := batch.fresh.2.2 _ _ _ _ view
  refine ⟨free,ready,d,handler,batch,batch.fresh.1,bytes,?_⟩
  have empty : staged = .empty ∧ ending = false := by
    simp [State.canSubmit,State.more,free,live] at ready
    unfold State.Storage at view
    rw [← view.2.2.1,← view.2.2.2]
    exact ⟨ByteArray.size_eq_zero_iff.mp (eq_of_beq ready.1.2.1.2),ready.1.1⟩
  rw [empty.1,empty.2] at storage
  exact storage

/-- Invert a successful acknowledgment of this exact pending pair. -/
theorem written (pending : s.write? = some (bytes,offset))
    (ok : step s (.written count) = .ok out) :
    count ≤ bytes.size - offset ∧ Written s bytes offset count out := by
  obtain ⟨_,_,_,same,le,w⟩ := (written_iff count).mp ok
  cases pending.symm.trans same
  exact ⟨le,w⟩

/-- Zero means no progress. Repeating the acknowledgment cannot skip
the first byte or mark a pending operation as partially sent. -/
theorem zero (open_ : s.closed = false) (pending : s.write? = some (bytes,offset)) :
    step s (.written 0) = .ok {state := s} := by
  obtain ⟨result,ok⟩ := written_exists open_ pending (Nat.zero_le _)
  exact ok.trans (congrArg Except.ok ((written pending ok).2.zero pending))

/-- A short acknowledgment retains every byte and advances the original cursor.
Completion releases only the buffer, retaining staged bytes and EOF. -/
theorem progress (pending : s.write? = some (bytes,offset))
    (ok : step s (.written count) = .ok out) :
    Quiet s out ∧ offset + count ≤ bytes.size ∧
    out.state.write? = (if offset + count < bytes.size then some (bytes,offset+count) else none) ∧
    ∀ staged ending, s.Storage bytes offset staged ending →
      (if offset + count < bytes.size then out.state.Storage bytes (offset+count) staged ending
       else out.state.Storage .empty 0 staged ending) := by
  obtain ⟨le,w⟩ := written pending ok
  obtain ⟨lt,_,_,view⟩ := State.pending pending
  refine ⟨w.quiet,by omega,?_,?_⟩
  · split
    · rename_i short
      rw [(w.short view short).write,ite_eq_left short]
    · have done : offset + count = bytes.size := by omega
      rw [(w.complete view done).write]
      rfl
  · intro staged ending h
    split
    · exact w.short h (by assumption)
    · exact w.complete h (by omega)

/-- An excess acknowledgment cannot discard a buffer or start a new one. -/
theorem excess (pending : s.write? = some (bytes,offset))
    (over : bytes.size - offset < count) : step s (.written count) ≠ .ok out :=
  fun ok => Nat.not_le_of_lt over (written pending ok).1

/-- No successful step under write pressure runs service code or replaces
the current batch. Reads and EOF retain the original offset. -/
theorem pending_step (pending : s.write? = some (bytes,offset))
    (ok : step s i = .ok out) :
    Quiet s out ∧
      ((∃ n, i = .written n ∧ offset + n ≤ bytes.size ∧
          out.state.write? = if offset + n < bytes.size then some (bytes,offset+n) else none) ∨
        (out.state.write? = some (bytes,offset) ∧
          ((∃ chunk, i = .read chunk ∧ Stage s chunk out) ∨ (i = .eof ∧ EndRead s out)))) := by
  cases i with
  | written n =>
    obtain ⟨quiet,le,view,_⟩ := progress pending ok
    exact ⟨quiet,.inl ⟨n,rfl,le,view⟩⟩
  | read chunk =>
    have stage := ((read_iff chunk).mp ok).2.2.2
    rw [ite_eq_left (by simp [pending])] at stage
    exact ⟨stage.keeps.1,.inr ⟨stage.keeps.2.1.trans pending,.inl ⟨chunk,rfl,stage⟩⟩⟩
  | eof =>
    have eof := (eof_iff.mp ok).2.2
    exact ⟨eof.keeps.1,.inr ⟨eof.keeps.2.1.trans pending,.inr ⟨rfl,eof⟩⟩⟩
  | pump =>
    have more := (pump_iff.mp ok).2.1
    simp [State.more,pending] at more
  | application value =>
    obtain ⟨_,installed⟩ := s.configured
    have ready := ((application_iff installed value).mp ok).2.1
    simp [State.canSubmit,pending] at ready

/-- The source of bytes installed on an idle connection. A pump uses
exactly the staged data, while a direct read uses exactly its new chunk. -/
def Source (cfg : Config σ α μ) (s : State σ α μ lim) (i : Input α)
    (out : Output σ α μ lim) : Prop :=
  (∃ value d, i = .application value ∧ cfg.application s.model value = .ok d ∧
    Batch s d .empty (.ok out)) ∨
  ∃ chunk, Feed s chunk (.ok out) ∧ (i = .read chunk ∨ (i = .pump ∧ s.Staged chunk))

/-- No residue from an old write can turn newly installed traffic into
a partial send. All installation paths start at byte zero. -/
theorem Reachable.fresh_write (run : Reachable cfg uid s) (free : s.write? = none)
    (ok : step s i = .ok out) (writing : out.state.write? = some (bytes,offset)) :
    offset = 0 ∧ Source cfg s i out := by
  have zeroOffset {batch : ByteArray} {ending : Bool}
      (storage : out.state.Storage batch 0 .empty ending) : offset = 0 := by
    rw [storage.write] at writing
    split at writing <;> cases writing
    rfl
  cases i with
  | written n =>
    obtain ⟨_,_,_,pending,_⟩ := (written_iff n).mp ok
    rw [free] at pending
    contradiction
  | eof =>
    rw [(eof_iff.mp ok).2.2.keeps.2.1,free] at writing
    contradiction
  | application value =>
    obtain ⟨_,_,d,handler,batch,_,_,storage⟩ := run.application ok
    exact ⟨zeroOffset storage,.inl ⟨value,d,rfl,handler,batch⟩⟩
  | read chunk =>
    have feed := ((read_iff chunk).mp ok).2.2.2
    rw [ite_eq_right (by simp [free])] at feed
    obtain ⟨_,_,storage⟩ := feed.fresh run.normalized free
    exact ⟨zeroOffset storage,.inr ⟨chunk,feed,.inl rfl⟩⟩
  | pump =>
    obtain ⟨_,_,chunk,staged,feed⟩ := pump_iff.mp ok
    obtain ⟨_,_,storage⟩ := feed.fresh run.normalized free
    exact ⟨zeroOffset storage,.inr ⟨chunk,feed,.inr ⟨rfl,staged⟩⟩⟩

/-- Inverting a nonzero cursor recovers the preceding write of the same
whole buffer and the exact acknowledgment. Zero progress also covers a
staged read or EOF. The service model cannot have changed on that edge. -/
theorem Reachable.partial_write (run : Reachable cfg uid s)
    (ok : step s i = .ok out) (writing : out.state.write? = some (bytes,offset))
    (partial_ : 0 < offset) :
    Quiet s out ∧ ∃ prior, s.write? = some (bytes,prior) ∧
      (offset = prior ∨ ∃ n, i = .written n ∧ 0 < n ∧ prior + n = offset) := by
  cases h : s.write? with
  | none =>
    have zeroOffset := (run.fresh_write h ok writing).1
    omega
  | some pair =>
    obtain ⟨batch,prior⟩ := pair
    obtain ⟨quiet,change⟩ := pending_step h ok
    refine ⟨quiet,prior,?_⟩
    rcases change with ⟨n,rfl,_,view⟩ | ⟨same,_⟩
    · rw [view] at writing
      split at writing <;> try contradiction
      cases writing
      by_cases zeroCount : n = 0
      · exact ⟨rfl,.inl (by omega)⟩
      · exact ⟨rfl,.inr ⟨n,rfl,by omega,rfl⟩⟩
    · cases writing.symm.trans same
      exact ⟨rfl,.inl rfl⟩

end LeanGtk.DBus.Pump.History
