import LeanGtk.Spec.Privacy.DropCapabilities
import LeanGtk.Proofs.Correctness.X11Windows

/-! # File-drop denial along actual X11 runs (Plan.md §4.11 C-0, review/PLAN.md §1b) -/

namespace LeanGtk.Proofs
open X11 X11.Multi

private theorem packet (lim : Limits) (caps : Wire.Request.Caps) (op : Wire.WindowRequest)
    {bytes : ByteArray} (ok : op.encode lim caps = .ok bytes)
    (kind : op.opcode = 4 ∨ op.opcode = 19 ∨ op.opcode = 25 ∨ op.opcode = 43) :
    Spec.MaintenancePacket bytes := by
  unfold Spec.MaintenancePacket
  rw [(x11_windows_wire lim caps op bytes ok).2.1]
  rcases kind with h | h | h | h <;> rw [h] <;> decide

/-- Inspect the submitted operation after identifier allocation and the
scheduler's possible substitution of a synchronization request. -/
theorem xdnd_maintenance_packet : Spec.xdnd_maintenance_packet := by
  intro lim c next sent source
  rcases source with ⟨op,auth,w,ok,_,rfl,kind⟩ | ⟨w,st,ok,_,rfl,found,negative⟩
  · obtain ⟨_,issue,_⟩ := c.issue_ok _ _ _ _ ok
    obtain ⟨_,_,encoded,current⟩ := Resources.issue_ok _ _ _ _ _ _ _ _ issue
    cases sync : w.out.sent.entry.sync with
    | true =>
      rw [ite_eq_left sync] at current
      rw [current.2.2] at encoded
      exact packet lim c.caps .getInputFocus encoded (.inr (.inr (.inr rfl)))
    | false =>
      obtain ⟨actual,actualEq,opcode⟩ := Resources.issue_window_opcode issue sync
      rw [actualEq] at encoded
      apply packet lim c.caps actual encoded
      rw [opcode]
      rcases kind with rfl | ⟨_,rfl⟩ | ⟨_,_,rfl⟩
      · exact .inr (.inr (.inr rfl))
      · exact .inl rfl
      · exact .inr (.inl rfl)
  · obtain ⟨_,_,_,st',found',_,_,_,bytes⟩ := c.issueXdnd_ok _ _ ok
    have eq := Option.some.inj (found.symm.trans found')
    subst st'
    split at bytes
    · exact packet lim c.caps .getInputFocus bytes.2 (.inr (.inr (.inr rfl)))
    · have message : ∃ op : Wire.WindowRequest,
          st.action.operation st.address c.choice.screen.root = .window op ∧ op.opcode = 25 := by
        rcases negative with neg | neg <;> rw [neg] <;> exact ⟨_,rfl,rfl⟩
      obtain ⟨op,hop,code⟩ := message
      rw [hop] at bytes
      exact packet lim c.caps op bytes.2 (.inr (.inr (.inl code)))

/-- Incoming messages cannot turn a passive receiver into a requestor. -/
theorem passive_drop_receive : Spec.passive_drop_receive := by
  intro lim s c msg t next quiet received
  obtain ⟨off,win,req,idle⟩ := XdndWire.State.passive_receive quiet received
  exact ⟨off,win,req,idle,XdndWire.State.passive_receive_maintenance quiet received⟩

private theorem denied {σ μ ε ρ : Type} {lim : Limits} {b : Batch σ μ ε ρ lim}
    {r : ForInStep (Batch σ μ ε ρ lim)} (off : DropGuard.Blocked b r) : Spec.DropDenied b r := by
  refine ⟨off,?_,?_⟩
  · intro drive rt next o d before after queued
    rw [(off.2.1 drive).1,before] at after
    cases after
    obtain ⟨_,f,msg,found,_,retry⟩ := Windows.Machine.fileDrop_queued _ _ _ _ queued
    have busy : rt.busy = true := by simp [Windows.Machine.busy,retry]
    simp [Windows.Machine.fileTargets,busy,guard] at found
    cases found
  · intro writing
    obtain ⟨wire,present,w,ok,allowed,append⟩ := off.2.2 writing
    exact ⟨wire,present,w,ok,allowed,xdnd_maintenance_packet _ _ _ _ allowed,append⟩

/-- The installed callbacks fix the policy independently of the active
window set. Apply the same local result even before a later turn error. -/
theorem restricted_drop_denied : Spec.restricted_drop_denied := by
  intro σ μ ε ρ lim cfg p config name data mode now s out missing start
  have base := multi_callbacks_fixed (.restricted start)
  refine ⟨base.wire,base.runtime,base.reports,?_⟩
  intro initial reports final switches run
  have first : Callbacks (some cfg) p mode initial := by
    rcases switches with rfl | ⟨paced,latched,rfl⟩
    · exact base.callbacks
    · exact (base.switches false paced latched).callbacks
  have active := first.turns run
  refine ⟨active.fixed,?_⟩
  intro i
  constructor
  · intro b pre
    have fixed := (active.before pre).fixed
    exact ⟨fun kind _ present conflict => DropGuard.refused fixed missing kind present conflict,
      fun _ call => denied (DropGuard.iteration_blocked fixed missing call)⟩
  · intro t next ok
    refine ⟨step_trace ok,?_⟩
    intro xs trace e mem
    obtain ⟨_,_,got,_,iterations,_⟩ := trace
    have fixed := (active.before (iterations.before (.start got) mem)).fixed
    exact denied (DropGuard.iteration_blocked fixed missing (iterations.member mem).1)

end LeanGtk.Proofs
