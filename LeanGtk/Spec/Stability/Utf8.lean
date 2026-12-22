import LeanGtk.Text.Unicode.Utf8

/-!
# UTF-8 validation and repair (Plan.md §4.4, T-1)

The decoder is a total fold. The prefix grammar in `Utf8.Malformed` describes UTF-8
lead and continuation intervals independently of the decoder state and accumulator.
-/

namespace LeanGtk.Spec

open Utf8

/-- PRIMARY SPEC
T-1. Every Lean string survives encoding followed by decoding. Validation accepts
exactly the byte sequences that are unchanged by decoding and re-encoding. -/
def utf8_preservation : Prop :=
  (∀ s, decode (encode s) = s) ∧ (∀ b, validate b = true ↔ encode (decode b) = b)

/-- PRIMARY SPEC
T-1. After any valid prefix, a maximal malformed subpart has precisely the effect
of one U+FFFD. This covers invalid leads, truncated sequences at end of input and
rejected continuations, leaving the rejecting byte to be decoded again. -/
def utf8_replacement : Prop :=
  ∀ s p rest, Malformed p rest →
    decode (encode s ++ (p ++ rest).toByteArray) =
      decode (encode (s.push '�') ++ rest.toByteArray)

/-- SECONDARY SPEC
T-1. The repaired UTF-8 representation uses at most three bytes per input byte.
A successful paragraph decode respects the byte limit before and after repair. -/
def utf8_bounds : Prop :=
  (∀ b, (decode b).utf8ByteSize ≤ 3 * b.size) ∧
  (∀ lim b s, decodeParagraph lim b = .ok s →
    b.size ≤ lim.paragraphBytes ∧ s.utf8ByteSize ≤ lim.paragraphBytes ∧ s = decode b)

end LeanGtk.Spec
