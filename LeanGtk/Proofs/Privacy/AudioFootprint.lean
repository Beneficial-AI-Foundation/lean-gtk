import LeanGtk.Spec.Privacy.AudioFootprint

/-! # Proofs of the sound client's closed footprint (Plan.md §4.15 M-9) -/

namespace LeanGtk.Proofs
open Pulse.Wire

/-- The payload of an encoded request decodes to the request's values. -/
private theorem payload_values {lim : Limits} {tag : UInt32} {r : Request} {b : ByteArray}
    (ok : r.encode lim tag = .ok b) :
    ∃ payload : ByteArray, Frame.decode lim b = .ok (.control payload) ∧
      Value.decodeAll lim payload = .ok (r.values tag) := by
  obtain ⟨-, he, hf⟩ := Request.encode_eq_ok.mp ok
  exact ⟨_, Frame.decode_encode hf, Value.decodeAll_encodeAll he⟩

/-- Cases on the closed type; restates `Request.encode_head`. -/
private theorem command_bytes {lim : Limits} {tag : UInt32} {r : Request} {b : ByteArray}
    (ok : r.encode lim tag = .ok b) :
    b.extract 20 25 = Spec.Parts.smallWord (Spec.Parts.commandNumber r) := by
  rw [(Request.encode_head ok).1]
  clear ok
  cases r <;> simp only [Request.command, Spec.Parts.commandNumber] <;> decide +kernel

/-- Restates `Request.encode_head` and `Frame.decode_encode`, by cases on the closed type. -/
theorem pulse_closed_commands : Spec.pulse_closed_commands := by
  refine ⟨?_, fun _ _ _ _ ok => command_bytes ok⟩
  intro lim p b ok
  cases p with
  | control tag r =>
    obtain ⟨payload, h, -⟩ := payload_values ok
    refine .inl ⟨payload, h, _, ?_, command_bytes ok⟩
    clear ok
    cases r <;> simp [Spec.Parts.commandNumber]
  | audio c d =>
    exact .inr ⟨c, d, rfl, (Request.Packet.encode_ok_iff.mp ⟨b, ok⟩).1, Frame.decode_encode ok⟩

/-- The fixed fields are constants of the encoder; restates `Value.decodeAll_encodeAll`. -/
theorem pulse_create_plain_playback : Spec.pulse_create_plain_playback := by
  intro lim tag s b ok
  obtain ⟨payload, h, hv⟩ := payload_values ok
  refine ⟨payload, h, hv.trans ?_⟩
  obtain ⟨⟨rate, channels, format⟩, name, ⟨target, capacity, prebuffer, minRequest⟩, sync,
    corked⟩ := s
  cases channels <;> cases format <;> cases capacity <;> cases prebuffer <;>
    cases minRequest <;> rfl

/-- Cases on the closed type; restates `Value.decodeAll_encodeAll`. -/
theorem pulse_requests_say_no_more : Spec.pulse_requests_say_no_more := by
  intro lim tag r b ok
  obtain ⟨payload, h, hv⟩ := payload_values ok
  refine ⟨payload, h, ?_⟩
  cases r <;> first | exact trivial | exact hv

end LeanGtk.Proofs
