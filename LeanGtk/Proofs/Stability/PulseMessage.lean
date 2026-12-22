import LeanGtk.Spec.Stability.PulseMessage

/-!
# Bounds, meaning and round trips of sound-server messages (Plan.md §4.15 M-6, M-7 (d))
-/

namespace LeanGtk.Proofs
open Pulse.Wire

/-- Restates `ServerMessage.decode_size`, `ServerMessage.decode_error` and
`decodeReply_error`; a reply is also a message (`decodeReply_message`). -/
theorem pulse_message_bounded : Spec.pulse_message_bounded := by
  refine ⟨fun _ _ _ h => ServerMessage.decode_size h, fun _ _ _ _ h => ?_, fun lim b big => ?_,
    fun lim b e fit h => ?_, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  · obtain ⟨tag, h⟩ := decodeReply_message h
    exact ServerMessage.decode_size h
  · refine ⟨?_, fun s => ?_⟩
    · cases h : ServerMessage.decode lim b with
      | ok m => exact absurd (ServerMessage.decode_size h).2 (by omega)
      | error e =>
        rcases ServerMessage.decode_error h with ⟨-, rfl⟩ | ⟨h, -⟩
        · rfl
        · omega
    · cases h : decodeReply lim s b with
      | ok r =>
        obtain ⟨tag, h⟩ := decodeReply_message h
        exact absurd (ServerMessage.decode_size h).2 (by omega)
      | error e =>
        rcases decodeReply_error h with ⟨-, rfl⟩ | ⟨h, -⟩
        · rfl
        · omega
  · have h : Message.ErrorOf lim b e := by
      rcases h with h | ⟨s, h⟩
      · exact ServerMessage.decode_error h
      · exact decodeReply_error h
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · exact h

private theorem both {p : Prop} {b : ByteArray} {lim : Limits} {n : Nat}
    {f : UInt32 → List Value} :
    (∃ vs, Value.decodePrefix lim b n = .ok vs ∧ p ∧ ∃ tag, vs = f tag) ↔
      p ∧ ∃ tag, Value.decodePrefix lim b n = .ok (f tag) := by
  constructor
  · rintro ⟨_, h, hp, tag, rfl⟩
    exact ⟨hp, tag, h⟩
  · rintro ⟨hp, tag, h⟩
    exact ⟨_, h, hp, tag, rfl⟩

private theorem only {b : ByteArray} {lim : Limits} {n : Nat} {ws : List Value} :
    (∃ vs, Value.decodePrefix lim b n = .ok vs ∧ vs = ws) ↔
      Value.decodePrefix lim b n = .ok ws :=
  ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h => ⟨_, h, rfl⟩⟩

private theorem nameless {b : ByteArray} {lim : Limits} {n : Nat} {code : UInt32} :
    (∃ vs, Value.decodePrefix lim b n = .ok vs ∧ ∃ tag rest, vs = .u32 code :: .u32 tag :: rest ∧
      ∀ c, rest = [.u32 c] → c = Frame.controlChannel) ↔
    ∃ tag rest, Value.decodePrefix lim b n = .ok (.u32 code :: .u32 tag :: rest) ∧
      ∀ c, rest = [.u32 c] → c = 0xFFFFFFFF :=
  ⟨by rintro ⟨_, h, tag, rest, rfl, hr⟩; exact ⟨tag, rest, h, hr⟩,
    fun ⟨tag, rest, h, hr⟩ => ⟨_, h, tag, rest, rfl, hr⟩⟩

/-- Restates `ServerMessage.decode_iff`, one message at a time. -/
theorem pulse_message_meaning : Spec.pulse_message_meaning := by
  intro lim b
  refine ⟨fun _ => ServerMessage.decode_iff.trans only,
    fun _ _ => ServerMessage.decode_iff.trans only,
    fun _ _ => ServerMessage.decode_iff.trans both, fun _ => ServerMessage.decode_iff.trans both,
    fun _ => ServerMessage.decode_iff.trans both, fun _ _ => ServerMessage.decode_iff.trans both,
    fun _ => ServerMessage.decode_iff.trans both, fun _ => ServerMessage.decode_iff.trans both,
    ServerMessage.decode_iff.trans nameless, fun _ => ServerMessage.decode_iff.trans both,
    ServerMessage.decode_iff.trans nameless,
    fun _ => ServerMessage.decode_iff.trans (both.trans ?_)⟩
  rw [ServerCommand.ofCode_eq_none]
  exact Iff.rfl

/-- The round trip of `ServerMessage.other`: `ServerMessage.decode_encode`. -/
theorem pulse_message_unknown_skipped : Spec.pulse_message_unknown_skipped := by
  intro lim command tag rest h fit
  have hv : (ServerMessage.other command).Valid := ServerCommand.ofCode_eq_none.mpr h
  refine ServerMessage.decode_encode (tag := tag) (extra := [])
    (ServerMessage.encode_ok.mpr ⟨hv, Value.encodeAll_valid ⟨by simp [ServerMessage.values,
      Value.Valid], rfl⟩ ?_⟩) rest fit (fun hn => by rcases hn with hn | hn <;> cases hn)
  rw [ByteArray.size_append, Value.layoutAll_size] at fit
  exact Nat.le_trans (Nat.le_add_right ..) fit

/-- Restates `decodeReply_iff`, one shape at a time, and `decodeReply_message`. -/
theorem pulse_reply_meaning : Spec.pulse_reply_meaning := by
  intro lim b
  refine ⟨fun v => decodeReply_iff.trans ⟨?_, ?_⟩, fun i => decodeReply_iff.trans ⟨?_, ?_⟩,
    fun c => decodeReply_iff.trans ⟨?_, ?_⟩, fun p => decodeReply_iff.trans ⟨?_, ?_⟩,
    decodeReply_iff.trans ⟨?_, ?_⟩,
    fun s r h => ⟨(decodeReply_iff.mp h).1, decodeReply_message h⟩⟩
  · rintro ⟨-, tag, _, ⟨h, word, rfl, hw⟩, hp⟩
    exact ⟨h, tag, word, hw, hp⟩
  · rintro ⟨h, tag, word, hw, hp⟩
    exact ⟨rfl, tag, _, ⟨h, word, rfl, hw⟩, hp⟩
  · rintro ⟨-, tag, _, rfl, hp⟩
    exact ⟨tag, hp⟩
  · rintro ⟨tag, hp⟩
    exact ⟨rfl, tag, _, rfl, hp⟩
  · rintro ⟨-, tag, _, ⟨⟨h1, ⟨h2, h3, h4, h5⟩, h6, h7, h8, h9, h10⟩, rfl⟩, hp⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, tag, hp⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, tag, hp⟩
    exact ⟨rfl, tag, _, ⟨⟨h1, ⟨h2, h3, h4, h5⟩, h6, h7, h8, h9, h10⟩, rfl⟩, hp⟩
  · rintro ⟨-, tag, _, ⟨v1, v2, v3, v4, rfl⟩, hp⟩
    exact ⟨tag, v1, v2, v3, v4, hp⟩
  · rintro ⟨tag, v1, v2, v3, v4, hp⟩
    exact ⟨rfl, tag, _, ⟨v1, v2, v3, v4, rfl⟩, hp⟩
  · rintro ⟨-, tag, _, rfl, hp⟩
    exact ⟨tag, hp⟩
  · rintro ⟨tag, hp⟩
    exact ⟨rfl, tag, _, rfl, hp⟩

private theorem invalid_iff (m : ServerMessage) : ¬ m.Valid ↔
    (∃ n, m = .request 0xFFFFFFFF n) ∨ m = .overflow 0xFFFFFFFF ∨ m = .killed 0xFFFFFFFF ∨
    (∃ on, m = .suspended 0xFFFFFFFF on) ∨ m = .moved 0xFFFFFFFF ∨
    m = .underflow (some 0xFFFFFFFF) ∨ m = .started (some 0xFFFFFFFF) ∨
    ∃ command ∈ ([0, 2, 61, 62, 63, 64, 76, 78, 86] : List UInt32), m = .other command := by
  cases m
  case other n =>
    unfold ServerMessage.Valid
    dsimp only
    rw [ServerCommand.ofCode_eq_none, Decidable.not_not]
    simp
  case underflow c => cases c <;> simp [ServerMessage.Valid, Frame.controlChannel]
  case started c => cases c <;> simp [ServerMessage.Valid, Frame.controlChannel]
  all_goals simp [ServerMessage.Valid, Frame.controlChannel]

/-- Restates `ServerMessage.encode_valid`, `ServerMessage.decode_encode` and
`ServerMessage.decode_valid`. -/
theorem pulse_message_roundtrip : Spec.pulse_message_roundtrip :=
  ⟨fun _ _ tag hv room => ServerMessage.encode_valid hv tag room,
    fun _ _ _ _ _ rest ok fit named => ServerMessage.decode_encode ok rest fit named,
    fun _ _ _ h => ServerMessage.decode_valid h, invalid_iff⟩

/-- Restates `Reply.encode_valid`, `decodeReply_encode` and `decodeReply_valid`. -/
theorem pulse_reply_roundtrip : Spec.pulse_reply_roundtrip :=
  ⟨fun _ _ tag hv room => Reply.encode_valid hv tag room,
    fun _ _ _ _ _ rest ok fit => decodeReply_encode ok rest fit,
    fun _ _ _ _ h => decodeReply_valid h,
    fun _ => and_congr_right fun _ => Nat.lt_succ_iff, fun _ => trivial, fun _ => trivial,
    trivial, fun _ => Iff.rfl⟩

/-- Restates `ServerMessage.ofFrame_scan`. -/
theorem pulse_message_in_stream : Spec.pulse_message_in_stream :=
  fun _ _ _ _ _ before after okm okf => ServerMessage.ofFrame_scan okm okf before after

end LeanGtk.Proofs
