import LeanGtk.Spec.Correctness.X11Graphics

/-! # X11 graphics operation proofs (Plan.md §4.10 B-2) -/

namespace LeanGtk.Proofs

open X11.Wire

/-- Decode the actual frame, then invert each field in protocol order. -/
theorem x11_graphics_roundtrip : Spec.x11_graphics_roundtrip :=
  GraphicsRequest.decode_encode

/-- Combine the opcode table with the negotiated length and padding law. -/
theorem x11_graphics_wire : Spec.x11_graphics_wire := by
  intro lim caps op b h
  obtain ⟨hv,hw⟩ := GraphicsRequest.wire _ _ _ _ h
  refine ⟨hv,?_,hw⟩
  obtain ⟨_,_,ho,_⟩ := hw
  exact ho.trans (congrArg some op.opcode_eq)

/-- The exact transfer payload is the suffix after the negotiated header and
fixed PutImage fields. It needs no extra padding at 32 bits per pixel. -/
theorem x11_put_image : Spec.x11_put_image := by
  intro lim caps format drawable gc w h x y left depth pixels b enc
  have hv := (GraphicsRequest.wire _ _ _ _ enc).1
  simp only [GraphicsRequest.encode,hv,↓reduceIte,Fields.encode_eq] at enc
  simp only [GraphicsRequest.valid,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,hd⟩,_⟩,_⟩,sz⟩ := hv
  refine ⟨rfl,rfl,hd,sz,?_⟩
  obtain ⟨l,plan,rfl,_⟩ := Request.encoded _ _ _ _ enc
  have fits := (Request.plan_ok _ _ _ _ _ plan).2.1
  refine ⟨l,Request.read_header _ _ _ _ caps fits,?_⟩
  let op := GraphicsRequest.putImage 2 drawable gc w h x y 0 depth pixels
  have fixed : op.fields.fixed.size = 20 := by
    simp only [op, GraphicsRequest.fields, ByteArray.size_append]
    rfl
  have pad := Fields.aligned pixels (by rw [sz,Nat.mul_assoc,Nat.mul_mod_right])
  change ((Request.header 72 2 l).bytes ++ (op.fields.fixed ++ Request.pad pixels)).size = _ ∧
    ((Request.header 72 2 l).bytes ++ (op.fields.fixed ++ Request.pad pixels)).extract _ _ = _
  rw [pad, ← ByteArray.append_assoc]
  constructor
  · simp only [ByteArray.size_append,Request.header_size,fixed]
  · apply ByteArray.extract_append_eq_right
    · rw [ByteArray.size_append,Request.header_size,fixed]
    · simp only [op, GraphicsRequest.fields, Fields.packet, pad, ByteArray.size_append,
        Nat.add_assoc]

end LeanGtk.Proofs
