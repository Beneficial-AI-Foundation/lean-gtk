import LeanGtk.Spec.Stability.MacTransferReaders

/-! # The readers of the macOS transfers (Plan.md §4.8 C-1, §4.10 B-1, B-6; docs/readers-mac.md)

The work is in the modules of the readers, because their fields are private there.
-/

namespace LeanGtk.Proofs
open Mac

/-- Reader and slot, each compared with the record. -/
theorem mac_pasteboard_bounded : Spec.mac_pasteboard_bounded := by
  intro μ ε lim
  refine ⟨Transfer.decode_iff lim,Transfer.Reply.record_size,fun s waiting c r packet h => ?_⟩
  obtain ⟨send,serial,busy⟩ := Pasteboard.State.dispatch_submit h
  obtain ⟨room,next,checked⟩ := Transfer.submit_checked send
  exact ⟨⟨next,room,serial,busy,checked⟩,fun b _ result => Pasteboard.State.receive_iff h b result,
    fun b _ => Pasteboard.State.receive_old h b,fun outcome plain => Pasteboard.State.receive_exists h outcome plain⟩

/-- Each kind has its own comparison with the record. -/
theorem mac_service_records : Spec.mac_service_records := by
  intro lim b
  refine ⟨Service.decode_menu_iff lim b,Service.decode_appearance_iff lim b,fun on => ⟨fun h => ?_,?_⟩,
    ⟨fun h => ?_,?_⟩,fun _ h => (Service.decode_size h).1,fun _ _ h => Service.decode_kinds h,
    fun _ _ _ _ _ _ => Service.menuRecord_inj⟩
  · exact ⟨(Service.decode_fullScreen h).1,(Service.decode_size h).2⟩
  · rintro ⟨rfl,room⟩
    exact Service.decode_fullScreenRecord lim on room
  · exact ⟨(Service.decode_about h).1,(Service.decode_size h).2⟩
  · rintro ⟨rfl,room⟩
    exact Service.decode_aboutRecord lim room

/-- The request is known from its record, so the facts about the tree apply to it. -/
theorem mac_ax_request_checked : Spec.mac_ax_request_checked := by
  intro lim
  refine ⟨Ax.Request.decode_iff lim,fun b q => Ax.Request.encode_iff lim q b,
    fun q => ⟨q.record_size,q.record_tag⟩,fun σ μ s rt q fits => ?_⟩
  have read := (Ax.Request.decode_iff lim _ q).2 ⟨rfl,fits⟩
  obtain ⟨new,gone,old⟩ := s.late_missing rt q.record q read
  refine ⟨fun d h => ?_,new,gone,old,s.late_same rt q fits⟩
  obtain ⟨q1,_,_,_,_,read1,low,_⟩ := s.late_some rt q.record d h
  obtain ⟨q2,owner,read2,rest⟩ := s.late_owner rt q.record d h
  cases Except.ok.inj (read.symm.trans read1)
  cases Except.ok.inj (read.symm.trans read2)
  exact ⟨low,owner,rest⟩

end LeanGtk.Proofs
