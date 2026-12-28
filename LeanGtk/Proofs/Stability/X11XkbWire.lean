import LeanGtk.Spec.Stability.X11XkbWire

/-! # Proofs about the messages of XKB (Plan.md §4.10 B-1, B-2) -/

namespace LeanGtk.Proofs
open Bytes X11 X11.Wire X11.Xkb

/-- Encoded requests are exact and decodable. -/
theorem x11_xkb_requests : Spec.x11_xkb_requests := by
  intro lim caps e op b h
  obtain ⟨l,head,major,minor,_,fits,size,limit,_⟩ :=
    Request.payload_wire _ _ _ _ _ _ (Operation.encode_ok h).2.2
  exact ⟨major,minor,limit,⟨l,head,fits,size⟩,Operation.decode_encode h⟩

/-- The two requests in use, byte for byte. -/
theorem x11_xkb_request_bytes : Spec.x11_xkb_request_bytes := by
  intro lim caps e valid room caps4
  have op : e.opcode ≠ 0 := by
    intro h
    simp [Extension.valid,h] at valid
  have p4 : pad4 4 = 0 := by decide
  have p12 : pad4 12 = 0 := by decide
  constructor
  · have s : (Operation.useExtension).body.bytes.size = 4 := rfl
    have hp : Request.plan lim caps e.opcode 4 = .ok (.standard 2) := by
      simp only [Request.plan,op,↓reduceIte]
      rw [ite_eq_right (by decide),ite_eq_left (by omega),ite_eq_left (by omega)]
      rfl
    simp only [Operation.encode,valid,Operation.valid,Bool.and_self,↓reduceIte,
      Request.encodePayload,s,p4,Nat.add_zero,hp,bind,Except.bind,pure,Except.pure,Request.pad]
    rfl
  · have s : (Operation.selectEvents).body.bytes.size = 12 := rfl
    have v : (Operation.selectEvents).valid = true := by decide
    have hp : Request.plan lim caps e.opcode 12 = .ok (.standard 4) := by
      simp only [Request.plan,op,↓reduceIte]
      rw [ite_eq_right (by decide),ite_eq_left (by omega),ite_eq_left (by omega)]
      rfl
    simp only [Operation.encode,valid,v,Bool.and_self,↓reduceIte,
      Request.encodePayload,s,p12,Nat.add_zero,hp,bind,Except.bind,pure,Except.pure,Request.pad]
    rfl

/-- Replies are bounded, local, exact and recovered. -/
theorem x11_xkb_reply : Spec.x11_xkb_reply :=
  ⟨fun _ _ _ _ h => readVersion_progress h,readVersion_local,
    fun _ _ _ _ h => readVersion_sound h,readVersion_reply⟩

/-- The answer for the two parts of the first byte. -/
theorem x11_xkb_event_parts : Spec.x11_xkb_event_parts := notice_iff

/-- A byte below 128 is its own event code. -/
private theorem code_iff (t c : UInt8) (h : c < 128) :
    (decide (t ≥ 128) = false ∧ t &&& 0x7f = c) ↔ t = c := by
  have mask : (t &&& 0x7f).toNat = t.toNat % 128 := by
    rw [UInt8.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod t.toNat 7
  have h : c.toNat < 128 := h
  rw [decide_eq_false_iff_not,← UInt8.toNat_inj,← UInt8.toNat_inj,mask]
  show ¬ (128 ≤ t.toNat) ∧ _ ↔ _
  omega

/-- Exactly the real events of the two kinds. -/
theorem x11_xkb_events : Spec.x11_xkb_events := by
  intro e b n
  unfold decodeNotice
  split
  · rename_i size
    have h0 : b[0]? = some b[0] := getElem?_pos b 0 (by omega)
    have h1 : b[1]? = some b[1] := getElem?_pos b 1 (by omega)
    rw [notice_iff,h0,h1,Option.some.injEq,Option.some.injEq]
    constructor
    · rintro ⟨valid,sent,code,kind⟩
      have low : e.firstEvent < 128 := by
        simp only [Extension.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
        have h : e.firstEvent.toNat ≤ 127 := valid.2
        show e.firstEvent.toNat < 128
        omega
      exact ⟨valid,size,(code_iff _ _ low).mp ⟨sent,code⟩,low,kind⟩
    · rintro ⟨valid,_,tag,low,kind⟩
      obtain ⟨sent,code⟩ := (code_iff _ _ low).mpr tag
      exact ⟨valid,sent,code,kind⟩
  · rename_i size
    simp only [reduceCtorEq,size,false_and,and_false]

end LeanGtk.Proofs
