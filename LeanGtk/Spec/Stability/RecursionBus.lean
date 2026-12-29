import LeanGtk.Backend.DBus.Wire.Message

/-! # Levels and values of bus messages (Plan.md §4.1 S-4, S-6, §4.10 B-1, review/PLAN.md §7c, 7c.rec.bus)

A message on a bus is written by another program. Its values can have values inside them, and the functions that
read, check, compare and write them use stack for each level. The statements here bound the levels and the number of
all values. `Tests/Core/Recursion.lean` lists the functions. -/

namespace LeanGtk.Spec
open DBus.Wire

/-- PRIMARY SPEC
S-4, B-1. A signature of more than 255 bytes is refused before it is read. The types that a shorter one spells have
together at most one code for each byte, also where the signature is refused later for its nesting. Each level of a
type has a code of its own, so nothing that walks these types goes deeper than 255 levels. An accepted signature
has at most 32 arrays and 32 records inside each other. -/
def bus_signature_levels : Prop :=
  (∀ data, 255 < data.size → Signature.parse data = .error (.invalidArgument "D-Bus signature length")) ∧
  (∀ data types, Signature.scan data = some types → (typeCodes types).length ≤ data.size) ∧
  ∀ data s, Signature.parse data = .ok s →
    s.bytes = data ∧ data.size ≤ 255 ∧ s.types.all (fun t => t.bounded 32 32 64) = true

/-- PRIMARY SPEC
S-4, S-6, B-1. In every accepted body and in all accepted header fields, the values have at most 64 levels, and all
values together, also those inside arrays, dictionaries and variants, are at most `Limits.nodes`. An array of empty
arrays or records nested without data cannot get around this, because each of them counts. The same holds for what
the encoder accepts, so also for the comparison that it makes at the end. -/
def bus_values_bounded : Prop :=
  ∀ (lim : Limits) (e : Endian) (vs : List Value) (b : ByteArray),
    (∀ sig, Value.decode lim e sig b = .ok vs ∨ Value.encode lim e sig vs = .ok b →
      Value.nodesAll vs ≤ lim.nodes ∧ vs.all (Value.within 64) = true) ∧
    (Value.decodeFields lim e b = .ok vs ∨ Value.encodeFields lim e vs = .ok b →
      Value.nodesAll vs ≤ lim.nodes ∧ vs.all (Value.within 63) = true)

/-- PRIMARY SPEC
S-4, S-6. Every message that is taken from the stream of a bus, at any place, has header fields and a body
within the same bounds. So the checks of the descriptors and of the fields, and everything that an application or
a service does later with the message, walk at most 64 levels and twice `Limits.nodes` values. -/
def bus_message_bounded : Prop :=
  ∀ (lim : Limits) (fds start next : Nat) (b : ByteArray) (m : Message),
    Message.scan lim b start fds = .ok (.done m next) →
      Value.nodesAll m.fields + Value.nodesAll m.body ≤ 2 * lim.nodes ∧
      m.fields.all (Value.within 63) = true ∧ m.body.all (Value.within 64) = true

end LeanGtk.Spec
