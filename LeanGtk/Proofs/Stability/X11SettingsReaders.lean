import LeanGtk.Spec.Stability.X11SettingsReaders

/-! # Exact RandR reply and XSETTINGS property consumption (Plan.md §4.10 B-1, review/PLAN.md §8a) -/

namespace LeanGtk.Proofs
open X11.RandR

/-- Apply the packet window and body count laws to both entry points. -/
theorem randr_reply_consumed : Spec.randr_reply_consumed :=
  fun _ _ _ => ⟨fun _ _ _ h => read_consumed h, fun _ _ h => decode_consumed h⟩

/-- Use the production decoder's record induction and final cursor check. -/
theorem xsettings_property_consumed : Spec.xsettings_property_consumed :=
  fun _ _ _ h => X11.XSettings.decode_complete h

/-- The three count and timestamp words and twelve padding bytes precede the first monitor. -/
theorem randr_monitor_fields : Spec.randr_monitor_fields := by
  intro lim r snap s ok
  obtain ⟨fields,_⟩ := replyBody_fields ok
  simp only [BodyFields] at fields
  obtain ⟨_,_,_,d,_,_,time,n,total,pad,_,_,_,_,_,rows,distinct⟩ := fields
  open X11.Wire Bytes.Reader in
    exact ⟨d,chain (chain (chain (u32le_step time) (u32le_step n))
      (u32le_step total)) (skip_step pad),rows,distinct⟩

/-- Compare the sequence-selected production decoder with the stream reader. -/
theorem randr_wire_agreement : Spec.randr_wire_agreement :=
  fun _ _ _ _ frame tag => wire_iff frame tag

/-- Propagate framing outcomes through the actual client and session wrappers. -/
theorem randr_stream_framing : Spec.randr_stream_framing :=
  fun _ s _ => ⟨fun _ err => framing_error s err,fun _ live short => need s live short,
    fun room => ⟨X11.Wire.Packet.inspect_short room,
      fun _ full words => X11.Wire.Packet.inspect_reply room full words⟩⟩

/-- Use the absolute serial from the FIFO, including earlier void requests. -/
theorem randr_session_reply : Spec.randr_session_reply :=
  fun _ s _ _ _ _ _ frame tag waiting =>
    ⟨caller s frame tag waiting,malformed s frame tag waiting⟩

/-- Both pacing choices reach the same checked decoder. -/
theorem randr_backend_reply : Spec.randr_backend_reply :=
  fun _ _ _ _ _ m s _ =>
    ⟨pointed_rejected m,fun _ live short => pointed_need m s live short,
      fun _ _ _ _ frame tag waiting => pointed m s frame tag waiting⟩

end LeanGtk.Proofs
