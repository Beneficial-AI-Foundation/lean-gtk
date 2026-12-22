import LeanGtk.Backend.DBus.Wire.Signature

/-! # D-Bus signature field guarantees (Plan.md §4.10 B-1/B-2) -/

namespace LeanGtk.Spec
open DBus.Wire Bytes

/-- PRIMARY SPEC
B-1. Every decoded D-Bus signature advances the same bounded cursor
by its exact wire footprint of two through 257 bytes. All its types
satisfy the static container-depth limits. -/
def dbus_signature_read : Prop :=
  ∀ r next s, Signature.read r = .ok (s,next) →
    r.Step s.encode.size next ∧ 2 ≤ s.encode.size ∧ s.encode.size ≤ 257 ∧
    next.remaining < r.remaining ∧ s.types.all (fun t => t.bounded) = true

/-- PRIMARY SPEC
B-2. Every checked D-Bus signature, including the empty one, decodes
to its original types at any byte offset followed by any suffix.
The reader stops exactly at the beginning of that suffix. -/
def dbus_signature_encode : Prop :=
  ∀ (s : Signature) (pre post : ByteArray) (src : String),
    Signature.read (Reader.ofBytesAt (pre ++ s.encode ++ post) pre.size src) =
      .ok (s,Reader.ofBytesAt (pre ++ s.encode ++ post) (pre ++ s.encode).size src)

/-- PRIMARY SPEC
B-2. The spelling without length and NUL is canonical in both directions.
All complete types have one of the four D-Bus alignment requirements. -/
def dbus_signature_canonical : Prop :=
  (∀ s : Signature, Signature.parse s.bytes = .ok s) ∧
  (∀ data s, Signature.parse data = .ok s → s.bytes = data) ∧
  (∀ t : Ty, t.alignment ∈ [1,2,4,8])

end LeanGtk.Spec
