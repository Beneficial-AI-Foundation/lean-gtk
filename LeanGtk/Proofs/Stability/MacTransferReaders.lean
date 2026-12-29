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

/-- One turn, its effect, its budget and when it is made. -/
theorem mac_pasteboard_caller : Spec.mac_pasteboard_caller := by
  intro σ μ ε ρ τ ω lim driver s
  exact ⟨fun _ _ _ _ _ _ _ now enabled plan plain => Loop.Dispatch.pasteboard_perform now enabled plan plain,
    s.settled_effect,fun _ reply plain same fits => Loop.Dispatch.reply_fits_budget plain reply same fits,
    fun _ _ _ _ _ _ _ turn on open_ read alive sent => turn.asks on open_ read alive sent⟩

/-- The wait keeps the record and the next turn delivers it. -/
theorem mac_record_delivered : Spec.mac_record_delivered := by
  intro σ μ ε ρ τ lim s b record
  exact ⟨fun t sample ms resume h running live text => s.plan_record t sample ms resume record h running live text,
    fun _ _ ready staged => ready.delivers staged⟩

/-- Each kind of record has its own step. -/
theorem mac_service_caller : Spec.mac_service_caller := by
  intro σ μ ε ρ lim s b ready other
  refine ⟨fun e read => Backend.step_malformed s b e ready other read,
    fun a read => Backend.step_appearance s b a ready other read,
    fun read room => Backend.step_about s b ready room other read,
    fun revision tag cause read none_ => Backend.step_menu_unsolicited s b revision tag cause ready none_ other read,
    fun on read => ?_⟩
  obtain ⟨rfl,_⟩ := Service.decode_fullScreen read
  exact Backend.step_fullScreen s on ready (Service.decode_size read).2

/-- The service is looked at before the bytes. -/
theorem mac_ax_unsolicited : Spec.mac_ax_unsolicited :=
  fun _ _ _ _ _ s b ready off action => Backend.step_action_unsolicited s b ready off action

/-- The turn is over when the host returns, and the deadline was checked at its sample. -/
theorem mac_transfer_time : Spec.mac_transfer_time := by
  intro σ μ ε ρ τ ω lim p config mode services driver s w u sample run now
  exact ⟨fun _ _ _ _ _ _ host enabled plan plain => Loop.Dispatch.pasteboard_time host run now enabled plan plain,
    fun _ _ _ _ _ _ turn open_ read req denied => Loop.Dispatch.refused_time now turn open_ read req denied,run.free⟩

/-- The charges of the counted reader and of the slot. -/
theorem mac_pasteboard_work : Spec.mac_pasteboard_work := fun _ b =>
  ⟨⟨Transfer.decodeW_result ..,Transfer.decodeW_cost ..⟩,fun _ s => ⟨s.receiveW_result b,s.receiveW_cost b⟩⟩

/-- The charges of the counted reader. -/
theorem mac_service_work : Spec.mac_service_work := fun lim b =>
  ⟨Service.decodeW_result lim b,Service.decodeW_cost lim b⟩

/-- The charges of the counted reader. -/
theorem mac_ax_request_work : Spec.mac_ax_request_work := fun lim b =>
  ⟨Ax.Request.decodeW_result lim b,Ax.Request.decodeW_cost lim b⟩

end LeanGtk.Proofs
