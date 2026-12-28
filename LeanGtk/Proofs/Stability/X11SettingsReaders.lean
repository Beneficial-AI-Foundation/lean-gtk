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

end LeanGtk.Proofs
