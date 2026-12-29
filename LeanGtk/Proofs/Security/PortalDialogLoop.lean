import LeanGtk.Spec.Security.PortalDialogLoop
import LeanGtk.Proofs.Security.PortalDialog

/-! # Provenance and number of the answers to a portal dialog (Plan.md §4.11 C-1 and C-3)

The case analysis of the service stands in `Backend/Portal/Dispatch.lean`, beside its private functions. -/

namespace LeanGtk.Proofs
open Portal Portal.Dispatch DBus

/-- What an accepted payload for a dialog says about its job. -/
private theorem dialog_prepared {μ ε : Type} {lim : Limits} {a : Activation.State} {j : Job μ ε}
    {r : Commands.Prepared} {req : FileChooser.Request}
    (ok : Commands.prepare lim a j.peer j.receipt = .ok r) (payload : r.payload = .dialog req) :
    ∃ token, j.receipt.command = .openDialog token req.dialog ∧
      j.receipt.request = .privileged token (.openDialog req.dialog) ∧ a.accepts lim token = true ∧
      FileChooser.prepare lim j.peer.owner j.peer.caller j.peer.handleToken req.dialog j.peer.parent
        j.peer.version = .ok req := by
  obtain ⟨request,checked,matched⟩ := Commands.prepare_ok _ _ _ _ _ ok
  obtain ⟨command,accepted⟩ := Cmd.execute_checked _ _ _ _ _ checked
  unfold Commands.Prepared.Matches at matched
  rw [payload] at matched
  split at matched <;> try contradiction
  rename_i d req' op same
  cases same
  cases (FileChooser.prepare_ok matched).1
  rw [op] at command request
  exact ⟨r.token,command,request,accepted,matched⟩

/-- The one place that sends the call (C-1). -/
theorem portal_dialog_sent : Spec.portal_dialog_sent := by
  intro σ μ ε lim s d tag c sent chooses
  refine ⟨fun input ok => ?_,fun event ok => (s.receive_dialogs event d ok).2.1 tag c sent chooses⟩
  obtain ⟨windows,now,rfl,j,w,r,req,_,hw,hr,payload,rfl,commands,job,pending,_⟩ :=
    (s.application_fair input d ok).2.1 tag c sent chooses
  obtain ⟨token,command,request,accepted,prepared⟩ := dialog_prepared hr payload
  refine ⟨windows,now,j,w,token,req.dialog,req,rfl,job,hw,command,request,accepted,prepared,rfl,
    by rw [commands]; rfl,pending,fun later time first => ?_⟩
  obtain ⟨k,v,q,hk,hv,hq,_⟩ := d.model.rechecked later time first
  cases job.symm.trans hk
  obtain ⟨decision,checked,_⟩ := Commands.prepare_ok _ _ _ _ _ hq
  have accepted := (Cmd.execute_checked _ _ _ _ _ checked).2
  obtain ⟨same,_⟩ := LeanGtk.Commands.Request.privileged.inj (request.symm.trans decision)
  exact ⟨v,hv,same ▸ accepted⟩

/-- The hook of the loop is `firstByte`, and it is asked about the windows of the settled display (C-1). -/
theorem portal_dialog_permit : Spec.portal_dialog_permit := by
  intro σ μ ε ρ address complete s b x out t hs hooks pending ok
  simp only [Driver.Loop.State.permit,hs,Option.any_some,hooks,Bool.or_eq_true,Bool.not_eq_true'] at ok
  rcases ok with ok | ok
  · exact absurd (pending.symm.trans ok) (by simp)
  · obtain ⟨windows,here,first⟩ := (Option.any_eq_true _ _).mp ok
    -- The function that takes the snapshot is private to the loop. This is its definition.
    replace here : (do
      guard (!x.closing && !out.more)
      let rt ← x.runtime
      guard (!rt.busy)
      return rt.state) = some windows := here
    simp only [guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Bool.and_eq_true,Bool.not_eq_true'] at here
    obtain ⟨_,settled,rt,runtime,_,rested,same⟩ := here
    split at settled <;> cases settled
    split at rested <;> cases rested
    cases same
    rename_i settled rested
    exact ⟨settled.1,settled.2,rt,runtime,rested,first⟩

/-- Follow the grant back to the command (C-1, C-3). -/
theorem portal_dialog_origin : Spec.portal_dialog_origin := by
  intro σ μ ε lim s d owner g mem
  refine ⟨fun input ok => (s.application_fair input d ok).2.2 owner g mem,fun event ok => ?_⟩
  obtain ⟨j,req,serial,reply,response,p,rfl,⟨τ,windows,now,w,r,hw,hr,payload⟩,confirmed,answered,here⟩ :=
    (s.receive_dialogs event d ok).2.2 owner g mem
  obtain ⟨token,command,request,accepted,prepared⟩ := dialog_prepared hr payload
  obtain ⟨same,m,_,_,signal,_,handle,_,member,_,_,_,valid,allowed,_⟩ :=
    portal_dialog_grant _ _ _ _ _ _ _ _ _ _ _ _ _ _ prepared confirmed answered
  rw [← same] at command request prepared allowed
  exact ⟨τ,windows,now,w,j,token,req,serial,reply,response,p,m,rfl,hw,command,request,accepted,prepared,
    confirmed,answered,signal,handle,member,here,valid,allowed⟩

/-- The service keeps the balance in every step (C-3). -/
theorem portal_dialog_once : Spec.portal_dialog_once := by
  intro σ μ ε lim s d
  exact ⟨fun windows now source token parent ok => (s.application_fair _ d ok).1,
    fun windows now ok => (s.application_fair _ d ok).1,
    fun event ok => (s.receive_dialogs event d ok).1,s.disconnected_dialogs,s.disconnected_failed⟩

/-- The answer is delivered in the step that receives it (C-3). -/
theorem portal_dialog_answered : Spec.portal_dialog_answered :=
  fun _ _ _ s w sender m outcome shown answered => s.receive_answer w sender m outcome shown answered

/-- The confirmed dialog leaves the connection free (C-3). -/
theorem portal_dialog_unhurried : Spec.portal_dialog_unhurried :=
  fun _ _ _ s event d ok before after => s.shown_free event d ok before after

/-- Every dialog that waits is among the last notices (C-3). -/
theorem portal_dialog_lost : Spec.portal_dialog_lost := by
  intro σ μ ε ρ address complete s b e grant hs hooks disconnect room
  have few : (b.disconnect b.pump.model).size ≤ 2 := by
    rw [disconnect]
    exact Nat.le_trans Array.size_filterMap_le b.pump.model.disconnected_size
  obtain ⟨gone,notices⟩ := s.failed_notices b e hs (by omega)
  refine ⟨by rw [gone]; rfl,fun owner dialog waits => ?_⟩
  rcases waits with waits | ⟨item,mem,waits⟩
  · obtain ⟨reason,mem⟩ := b.pump.model.disconnected_failed owner dialog waits
    refine ⟨reason,fun msg hm => ?_⟩
    rw [notices,disconnect,Driver.Loop.portals_disconnected]
    refine List.mem_append_right _ (Array.mem_toList_iff.mpr (Array.mem_append_left _ ?_))
    exact Array.mem_filterMap.mpr ⟨_,mem,by rw [hm]; rfl⟩
  · obtain ⟨reason,answer⟩ := Driver.Loop.portals_unserved (σ := σ) address complete item owner dialog waits
    refine ⟨reason,fun msg hm => ?_⟩
    rw [notices]
    refine List.mem_append_right _ (Array.mem_toList_iff.mpr (Array.mem_append_right _ ?_))
    refine Array.mem_filterMap.mpr ⟨item,mem,?_⟩
    rw [hooks,answer,hm]
    rfl

end LeanGtk.Proofs
