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

end LeanGtk.Proofs
