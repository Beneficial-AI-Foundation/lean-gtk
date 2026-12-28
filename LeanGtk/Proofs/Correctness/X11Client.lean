import LeanGtk.Spec.Correctness.X11Client
import LeanGtk.Proofs.Correctness.X11Resources
import LeanGtk.Proofs.Correctness.X11Sequence
import LeanGtk.Proofs.Stability.X11Decode
import LeanGtk.Proofs.Stability.X11EventDecode

/-! # X11 client invariants (Plan.md §4.10 B-3, B-4, B-5) -/

namespace LeanGtk.Proofs
open Bytes X11 X11.Client

/-- Recover both the actual resource transition and the sequence enqueue. -/
theorem x11_client_write : Spec.x11_client_write := by
  intro lim s op auth tag w ok
  obtain ⟨openBefore,issued,queue,table,info,openAfter⟩ := s.issue_ok _ _ _ _ ok
  obtain ⟨enqueue,serial,encoded,safe⟩ := Resources.issue_ok _ _ _ _ _ _ _ _ issued
  obtain ⟨_,pending,_,_,bound,lock,_⟩ := Sequence.State.issue_ok enqueue
  have trace := (x11_resources _ _ _ _ _ _ _ _ _ issued).2.2.1
  rw [queue,table]
  refine ⟨openBefore,info,openAfter,serial,w.out.sent.state.bound,bound,pending,lock,
    trace,encoded,?_⟩
  unfold Write.retry
  split at safe
  · rename_i sync
    rw [ite_eq_left sync]
    exact ⟨safe.2.1,safe.1,safe.2.2⟩
  · rename_i normal
    rw [ite_eq_right normal]
    exact safe

private theorem route_ne_response {lim : Limits} (s : State lim) (e : Wire.ServerEvent)
    (d : Sequence.Delivery) : s.route e ≠ .response d := by
  intro h
  unfold State.route at h
  split at h
  · split at h <;> cases h
  · revert h
    unfold State.routeCore
    repeat' split
    all_goals simp

private theorem response_size {lim : Limits} {r next : Reader} (d : Sequence.Delivery)
    (h : d.Valid lim r next) :
    ∃ size, r.Step size next ∧ 32 ≤ size ∧ size ≤ lim.displayReply := by
  unfold Sequence.Delivery.Valid at h
  split at h
  · obtain ⟨k,_,read⟩ := h
    obtain ⟨step,lo,hi,_⟩ := x11_reply _ k _ _ _ read
    exact ⟨_,step,lo,hi⟩
  · obtain ⟨step,hi,_⟩ := x11_error _ _ _ _ h.2.2
    exact ⟨32,step,by decide,hi⟩

/-- Resolve the bounded stream read through its actual decoder. -/
theorem x11_client_read : Spec.x11_client_read := by
  intro lim s r p ok
  obtain ⟨live,read⟩ := s.receive_ok _ _ ok
  refine ⟨live,?_⟩
  cases p with
  | need n => exact Wire.Packet.inspect_ok read
  | ready t msg next =>
    rcases read with ⟨d,decoded,rfl,seq,ids,closed⟩ | ⟨e,decoded,route,seq,ids⟩
    · obtain ⟨matched,valid,_,unique⟩ := x11_sequence_response _ _ _ _ _ decoded
      refine ⟨response_size d valid,?_,?_⟩
      · rw [ids]
        exact .acknowledge _ (.start _)
      · dsimp only
        unfold Spec.X11Matched
        rw [seq]
        exact ⟨matched,valid,ids,closed,unique⟩
    · obtain ⟨step,lo,hi,_⟩ := x11_event _ _ _ _ decoded
      refine ⟨⟨_,step,lo,hi⟩,by rw [ids]; exact .start _,?_⟩
      cases msg with
      | response d => exact False.elim (route_ne_response s e d route.symm)
      | _ => exact ⟨seq,ids,e,decoded,route⟩

/-- Events are delivered only to current generation handles. -/
theorem x11_client_event : Spec.x11_client_event := by
  intro lim s t r next h n e ok
  obtain ⟨_,_,_,_,ids,ev,read,route⟩ := x11_client_read lim s r _ ok
  obtain ⟨rfl,lo,hi,seq,id,live,kind,birth⟩ := s.route_window _ _ _ _ route.symm
  rw [ids]
  exact ⟨read,id,lo,hi,seq,live,kind,birth⟩

/-- The peer path touches no local lifetime and uses the ordinary serial queue. -/
theorem x11_selection_write : Spec.x11_selection_write := by
  intro lim s tag w ok
  obtain ⟨live,ids,queue,step,plan,outside,authority,issued,action⟩ :=
    s.issueSelection_ok _ _ ok
  obtain ⟨serial,pending,_,_,bound,lock,_⟩ := Sequence.State.issue_ok issued
  rw [queue]
  exact ⟨live,ids,serial,w.sent.state.bound,bound,pending,lock,step,plan,outside,authority,action⟩

/-- The peer path accepts no caller-specified packet fields or target. -/
theorem x11_xdnd_write : Spec.x11_xdnd_write := by
  intro lim s tag w ok
  obtain ⟨live,ids,queue,step,plan,outside,authority,issued,action⟩ :=
    s.issueXdnd_ok _ _ ok
  obtain ⟨serial,pending,_,_,bound,lock,_⟩ := Sequence.State.issue_ok issued
  rw [queue]
  exact ⟨live,ids,serial,w.sent.state.bound,bound,pending,lock,step,plan,outside,authority,action⟩

private theorem follows {lim : Limits} {s t : State lim} (h : Spec.X11History s t) :
    s.ids.Follows t.ids := by
  induction h with
  | start => exact (Ids.State.Trace.start _).follows
  | send _ ok ih =>
    obtain ⟨_,_,_,_,_,_,_,_,trace,_⟩ := x11_client_write _ _ _ _ _ _ ok
    exact ih.trans trace.follows
  | read _ ok ih =>
    obtain ⟨_,_,trace,_⟩ := x11_client_read _ _ _ _ ok
    exact ih.trans trace.follows
  | selection _ ok ih =>
    rw [(x11_selection_write _ _ _ _ ok).2.1]
    exact ih
  | xdnd _ ok ih =>
    rw [(x11_xdnd_write _ _ _ _ ok).2.1]
    exact ih
  | driveXdnd _ ok ih =>
    rw [State.driveXdnd_ids _ _ _ _ _ _ ok]
    exact ih
  | cancelXdnd _ ih => exact ih
  | answer _ ok ih =>
    rw [State.answerSelection_ids _ _ _ _ ok]
    exact ih
  | cancel _ ih => exact ih

/-- Compose the committed request and acknowledgment transitions. -/
theorem x11_client_lifetime : Spec.x11_client_lifetime := by
  intro lim s t op auth tag w hist ok normal
  have f := follows hist
  have issued := (t.issue_ok _ _ _ _ ok).2.1
  obtain ⟨_,_,_,_,act⟩ := x11_resources _ _ _ _ _ _ _ _ _ issued
  unfold Write.retry at normal
  simp only [normal,Bool.false_eq_true,↓reduceIte] at act
  obtain ⟨checked,_,d,_,_,effect⟩ := act
  constructor
  · intro h dead mem
    exact (f.dead h dead).2 (checked.2.1 h mem)
  · intro id n h held waiting created
    obtain ⟨_,r,hr,eq,_⟩ := f.held id n held waiting
    unfold Write.created at created
    unfold Spec.X11Effect at effect
    split at effect
    · rw [effect.1] at created
      contradiction
    · obtain ⟨x,_,hx,_,xid,_,_,_,fresh,_⟩ := effect
      rw [hx] at created
      cases created
      intro same
      exact fresh (List.mem_map.mpr ⟨r,hr,eq.trans (same.symm.trans xid)⟩)
    · rw [effect.1] at created
      contradiction

/-- The four conditions are those of `stranger?`. -/
theorem x11_peer_error_survives : Spec.x11_peer_error_survives := by
  intro lim s u r next d err peer read bad named foreign apart
  have found := (s.stranger_iff d peer).2 ⟨⟨err,bad⟩,named,foreign,apart⟩
  refine ⟨{u with
    closed := false, peers := s.peers.leave peer d.response.gone, xdnd := s.xdnd.leave peer},
    by simp only [State.receivePeers,read,found,bind,Except.bind,pure,Except.pure],
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro code
  have gone : d.response.gone = true := by simp [Sequence.Response.gone,bad,code]
  simp only [gone]
  exact s.peers.leave_watching peer

/-- Read off the two cases of the receiver. -/
theorem x11_peer_error_only : Spec.x11_peer_error_only := by
  intro lim s t r next msg ok
  obtain ⟨u,m,read,⟨rfl,rfl,_⟩ | ⟨d,peer,rfl,found,rfl,rfl⟩⟩ := s.receivePeers_ok _ _ _ _ ok
  · exact ⟨_,_,read,.inl ⟨rfl,rfl⟩⟩
  · obtain ⟨⟨err,bad⟩,named,foreign,_⟩ := (s.stranger_iff d peer).1 found
    refine ⟨_,_,read,.inr ⟨d,err,peer,rfl,rfl,bad,named,SelectionPeer.disjoint foreign,?_,rfl,rfl⟩⟩
    simp only [SelectionPeer.foreign,Bool.and_eq_true,Bool.not_eq_true'] at foreign
    have none := foreign.2
    simp only [Array.any_eq_false] at none ⊢
    intro x mem root
    exact none x mem (by simp [root])

/-- Each peer action is one of the four recorded requests, or names nothing foreign. -/
theorem x11_peer_subject : Spec.x11_peer_subject := by
  constructor
  · intro lim s tag w ok
    obtain ⟨_,_,_,step,plan,_,_,issued,_⟩ := s.issueSelection_ok _ _ ok
    have entry := (Sequence.State.issue_ok issued).2.2.2.2.2.2.1
    rw [entry]
    split
    · exact .inl ⟨rfl,rfl⟩
    · cases step.action <;>
        first
        | exact .inr ⟨step,plan,rfl⟩
        | exact .inl ⟨rfl,rfl⟩
  · intro lim s tag w ok
    obtain ⟨_,_,_,step,plan,_,_,issued,_⟩ := s.issueXdnd_ok _ _ ok
    have entry := (Sequence.State.issue_ok issued).2.2.2.2.2.2.1
    rw [entry]
    split
    · exact .inl ⟨rfl,.inl rfl⟩
    · cases step.action <;>
        first
        | exact .inr ⟨step,plan,rfl⟩
        | exact .inl ⟨rfl,.inr rfl⟩

end LeanGtk.Proofs
