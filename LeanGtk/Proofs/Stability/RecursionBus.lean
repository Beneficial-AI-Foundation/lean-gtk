import LeanGtk.Spec.Stability.RecursionBus

/-! # Proofs of the bounds on bus messages (Plan.md §4.1 S-4, S-6, review/PLAN.md §7c) -/

namespace LeanGtk.Proofs
open DBus.Wire

/-- `Signature.scan_size`, and the fields of a signature. -/
theorem bus_signature_levels : Spec.bus_signature_levels := by
  refine ⟨fun data h => ?_,fun _ _ => Signature.scan_size,fun data s h => ?_⟩
  · unfold Signature.parse
    simp [h]
  · have same := Signature.bytes_parse h
    exact ⟨same,same ▸ s.size_bytes,s.bounded⟩

/-- The reader counts each value before it reads it: `Value.decode_nodes`, `Value.decodeFields_nodes`. -/
theorem bus_values_bounded : Spec.bus_values_bounded := by
  refine fun lim e vs b => ⟨fun sig h => ?_,fun h => ?_⟩
  · have ok := h.elim id Value.decode_encode
    exact ⟨Value.decode_nodes ok,(Value.consumed ok).2.2.1⟩
  · have ok := h.elim id Value.fields_roundtrip
    exact ⟨Value.decodeFields_nodes ok,(Value.consumed ok).2.2.1⟩

/-- `Message.scan_progress` gives both exact decoders. -/
theorem bus_message_bounded : Spec.bus_message_bounded := by
  intro lim fds start next b m h
  obtain ⟨f,_,_,_,_,_,_,_,_,_,_,fields,_,sig,_,body,_⟩ := Message.scan_progress h
  have a := (bus_values_bounded lim f.endian m.fields f.fields).2 (.inl fields)
  have b := (bus_values_bounded lim f.endian m.body f.body).1 sig (.inl body)
  exact ⟨by omega,a.2,b.2⟩

end LeanGtk.Proofs
