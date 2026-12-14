import LeanGtk.Backend.DBus.Wire.Value

/-! # D-Bus value safety and recovery (Plan.md §4.10 B-1, B-2) -/

namespace LeanGtk.Spec
open DBus.Wire

/-- PRIMARY SPEC
B-1. Each successful D-Bus argument read advances inside its original
window by a positive bounded byte count. Exact body and header reads
consume every supplied byte within the payload, node and depth budgets. -/
def dbus_value_progress : Prop :=
  ∀ (lim : Limits) (e : Endian),
    (∀ t r v s, Value.read lim e t r = .ok (v,s) →
      Value.within 64 v = true ∧
      ∃ n, 0 < n ∧ n ≤ lim.displayReply ∧ r.pos+n ≤ r.stop ∧ r.Step n s) ∧
    (∀ sig b vs, Value.decode lim e sig b = .ok vs → Value.Consumed lim e (some sig) b vs) ∧
    (∀ b vs, Value.decodeFields lim e b = .ok vs → Value.Consumed lim e none b vs)

/-- PRIMARY SPEC
B-2. Every encoded D-Bus body or header field sequence decodes exactly
in the requested byte order, with the same argument types, dictionary
order, variant tags and scalar bit patterns. -/
def dbus_value_roundtrip : Prop :=
  ∀ (lim : Limits) (e : Endian) vs b,
    (∀ sig, Value.encode lim e sig vs = .ok b → Value.decode lim e sig b = .ok vs) ∧
    (Value.encodeFields lim e vs = .ok b → Value.decodeFields lim e b = .ok vs)

end LeanGtk.Spec
