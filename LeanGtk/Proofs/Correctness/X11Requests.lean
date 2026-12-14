import LeanGtk.Spec.Correctness.X11Requests

/-! # X11 framing proofs (Plan.md §4.10 B-2) -/

namespace LeanGtk.Proofs

open X11.Wire

/-- Both header forms round-trip their entire aligned bodies. -/
theorem x11_request_roundtrip : Spec.x11_request_roundtrip := decodeRequest_encode

/-- Verify counts and actual byte offsets, including the zero suffix. -/
theorem x11_request_fields : Spec.x11_request_fields := Request.payload_wire

/-- Typed operation decoders can recover the final field using its schema length. -/
theorem x11_request_payload : Spec.x11_request_payload := decodeRequest_payload

end LeanGtk.Proofs
