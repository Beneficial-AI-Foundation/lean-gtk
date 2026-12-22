import LeanGtk.Spec.Stability.PulseCodec

/-! # Round trips and lengths of sound-server requests (Plan.md §4.15 M-6; §4.10 B-2) -/

namespace LeanGtk.Proofs
open Pulse.Wire

/-- The model decoder reads each field the encoder wrote; restates `Packet.decode_encode`,
`Packet.decodeAt_encode` and `Packet.encode_inj`. -/
theorem pulse_request_roundtrip : Spec.pulse_request_roundtrip := fun _ _ _ ok =>
  ⟨Request.Packet.decode_encode ok, Request.Packet.decodeAt_encode ok,
    fun _ hq => Request.Packet.encode_inj hq ok⟩

/-- Validity is by definition; restates `Request.encode_ok_iff`, `Request.payloadSize_bounds`
and `Packet.encode_ok_iff`. -/
theorem pulse_request_accepts : Spec.pulse_request_accepts := by
  refine ⟨fun lim tag r => ⟨Request.encode_ok_iff, Request.payloadSize_bounds⟩, ?_,
    fun _ c => ⟨c.size_eq, trivial⟩, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩,
    fun _ c d => Request.Packet.encode_ok_iff (p := .audio c d)⟩
  intro tag r ht hv
  have h : r.payloadSize ≤ 353 := (Request.payloadSize_bounds hv).2
  refine Request.encode_ok_iff.mpr ⟨ht, hv, ?_⟩
  show r.payloadSize ≤ 65536
  omega

/-- An encoded frame is its descriptor and its payload, and the descriptor reads back. -/
private theorem descriptor_read {lim : Limits} {f : Frame} {b : ByteArray}
    (ok : Frame.encode lim f = .ok b) :
    Frame.readDescriptor b = .ok f.descriptor ∧ b.size = 20 + f.descriptor.length.toNat ∧
      f.descriptor.length.toNat = f.payload.size ∧ b.extract 20 b.size = f.payload := by
  obtain ⟨hv, eq, sz⟩ := Frame.encoded ok
  have len := Frame.descriptor_length hv
  refine ⟨?_, by omega, len, ?_⟩
  · have := Frame.read_fixed f.descriptor ByteArray.empty f.payload
    rwa [ByteArray.empty_append, ByteArray.size_empty, ← eq] at this
  · have hd := Frame.fixed_size f.descriptor
    rw [sz, eq]
    exact ByteArray.extract_append_eq_right hd.symm (by rw [hd])

/-- Restates `Frame.encoded`, `Frame.descriptor_length` and `Frame.read_fixed` for the frames
of requests. -/
theorem pulse_request_length : Spec.pulse_request_length := by
  constructor
  · intro lim tag r b ok
    obtain ⟨h1, h2, h3, -⟩ := descriptor_read (Request.encode_eq_ok.mp ok).2.2
    refine ⟨_, h1, h2, h3.trans ?_⟩
    show (Value.layoutAll (r.values tag)).size = _
    rw [Value.layoutAll_size, Request.wireSize_values]
  · intro lim c data b ok
    obtain ⟨h1, h2, h3, h4⟩ := descriptor_read (Request.Packet.encode_frame ok)
    exact ⟨_, h1, h2, h3, h4⟩

end LeanGtk.Proofs
