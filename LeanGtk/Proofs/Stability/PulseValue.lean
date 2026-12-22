import LeanGtk.Spec.Stability.PulseValue

/-!
# Bounds and round trips for sound-server tagged values (Plan.md §4.15 M-6; §4.10 B-1, B-2)
-/

namespace LeanGtk.Proofs
open Pulse.Wire Bytes

/-- Every read goes through the checked cursor, and the count of the sequence loop is the
number of bytes; restates `Value.read_ok`, `Value.read_bounds`, `Value.decodeAt_ok`,
`Value.decodeAt_tag`, `Value.decodePrefix_ok`, `Value.decodeAll_ok` and
`Value.decode_oversized`. -/
theorem pulse_value_progress : Spec.pulse_value_progress := by
  refine ⟨?_, ?_, ?_, ?_, ?_, Value.wireSize_pos, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, rfl, Value.wireSize_props_cons, rfl, Value.wireSizeAll_cons⟩
  · intro r r' v h
    obtain ⟨hs, hv⟩ := Value.read_ok h
    obtain ⟨h1, h2⟩ := Value.read_bounds h
    exact ⟨hs.bytes, hs.stop, hs.source, hs.pos, h1, h2, hv⟩
  · intro lim b start next v h
    obtain ⟨h1, h2, h3, h4, h5⟩ := Value.decodeAt_ok h
    refine ⟨h1, h2, h3, h4, h5, v.kind.tag, ?_, Value.decodeAt_tag h⟩
    cases v.kind <;> decide
  · intro lim b n vs h
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := Value.decodePrefix_ok h
    exact ⟨h1, h2, h3, h4, h5⟩
  · intro lim b vs h
    exact Value.decodeAll_ok h
  · intro lim b big
    exact ⟨fun start => (Value.decode_oversized big start 0).1,
      fun n => (Value.decode_oversized big 0 n).2, (Value.decode_oversized big 0 b.size).2⟩

/-- The writer is the reference layout, and the reader follows the writer step by step;
restates `Value.encode_eq_ok`, `Value.encodeAll_eq_ok`, `Value.decodeAt_encode`,
`Value.decodeAll_encodeAll` and `Value.decodePrefix_encodeAll`. -/
theorem pulse_value_roundtrip : Spec.pulse_value_roundtrip := by
  refine ⟨fun lim v => ⟨⟨fun hv => ⟨_, Value.encode_valid hv.1 hv.2⟩, ?_⟩, fun b ok => ?_⟩,
    fun lim vs => ⟨⟨fun hv => ⟨_, Value.encodeAll_valid hv.1 hv.2⟩, ?_⟩, fun b ok => ?_⟩⟩
  · rintro ⟨b, ok⟩
    obtain ⟨h1, h2, -⟩ := Value.encode_eq_ok.mp ok
    exact ⟨h1, h2⟩
  · have hb := (Value.encode_eq_ok.mp ok).2.2
    exact ⟨hb, by rw [hb, Value.layout_size], Value.decodeAt_encode ok,
      Value.decodeAll_encode ok⟩
  · rintro ⟨b, ok⟩
    obtain ⟨h1, h2, -⟩ := Value.encodeAll_eq_ok.mp ok
    exact ⟨h1, h2⟩
  · have hb := (Value.encodeAll_eq_ok.mp ok).2.2
    exact ⟨hb, by rw [hb, Value.layoutAll_size], Value.decodeAll_encodeAll ok,
      fun suf n fit hn => Value.decodePrefix_encodeAll ok suf fit hn⟩

/-- Validity is by definition; the placement rule is `Value.placed_iff`; a count or length
within its field's range is not truncated (`Value.length_exact`, `Value.count_exact`). -/
theorem pulse_value_wellformed : Spec.pulse_value_wellformed := by
  refine ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial,
    fun _ _ => trivial, trivial, fun _ => trivial, fun _ => trivial, fun _ => Iff.rfl,
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro vs
    unfold Value.ValidAll
    rw [Value.placed_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun a es v b e => (Value.isString_eq_false_iff v).mp (h2 a es v b e)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun a es v b e => (Value.isString_eq_false_iff v).mpr (h2 a es v b e)⟩
  · intro d hv
    exact ⟨rfl, Value.length_exact hv⟩
  · intro p hv
    exact ⟨rfl, Value.count_exact hv⟩
  · intro xs hv
    refine ⟨rfl, Value.count_exact hv, ?_⟩
    rw [Value.layout_size]
    simp only [Value.wireSize]
    omega
  · intro es hv
    exact ⟨rfl, fun e he => ⟨rfl, Value.length_exact (hv e he).2⟩⟩

/-- Every typed reader is `Fields.next` with a kind test; restates `Fields.next_eq_ok`,
`Fields.next_error` and `Fields.parse_encodeAll`. -/
theorem pulse_value_fields : Spec.pulse_value_fields := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ _ _ _ _ h => Fields.next_error h,
    fun _ _ _ _ suf _ x ok fit hn => Fields.parse_encodeAll ok suf fit hn x⟩
  all_goals
    intros
    refine Fields.next_eq_ok.trans ⟨?_, ?_⟩
    · rintro ⟨v, rfl, h⟩
      cases v <;> simp_all
    · rintro rfl
      exact ⟨_, rfl, rfl⟩

end LeanGtk.Proofs
