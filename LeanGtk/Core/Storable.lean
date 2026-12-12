import LeanGtk.Core.Value

/-!
# Storable types

Plan.md §5.3 (local state of any `Storable` type, saved and restored through the typed universe
`Value`), task 1.9.

`class Storable α` gives an encoder `α → Value`, a total decoder `Value → Option α` and the
round-trip law `decode (encode x) = some x` as a field of the class, so every instance,
including the derived ones of `LeanGtk.Core.StorableDerive`, carries its proof. The decoder
accepts any `Value` and returns `none` for one that no `encode` produces.

Encodings: `Unit` ↦ `unit`; `Bool`, `Int`, `String`, `ByteArray` ↦ their own constructor;
`Nat` ↦ a non-negative `int`; `List α` and `Array α` ↦ `list`; `Option α` ↦ the variants
`none` (payload `unit`) and `some`; `α × β` ↦ a two-element `list`. Structures are records
(fields looked up by name, `Storable.decodeField`), enumerations are variants with payload
`unit` (see the deriving handler).
-/

namespace LeanGtk

/-- Types whose values can be stored as a `Value` and read back unchanged. -/
class Storable (α : Type) where
  /-- The value stored for `x`. -/
  encode : α → Value
  /-- Reads a stored value back; `none` when it is not the encoding of any `x`. -/
  decode : Value → Option α
  /-- Reading back what was stored gives the original. -/
  decode_encode : ∀ x, decode (encode x) = some x

namespace Storable

attribute [simp] decode_encode

/-- Decodes the field `name` of a record's field list (the first field with that name). -/
def decodeField {α : Type} [Storable α] (fields : List (String × Value)) (name : String) :
    Option α :=
  (Value.field? fields name).bind decode

/-- Decodes every element of a list, failing if any element fails. -/
def decodeList {α : Type} [Storable α] (vs : List Value) : Option (List α) :=
  vs.mapM decode

/-- `decodeList` inverts `List.map encode`. -/
theorem decodeList_map_encode {α : Type} [Storable α] (xs : List α) :
    decodeList (xs.map encode) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold decodeList at ih ⊢
    simp [List.mapM_cons, ih]

end Storable

open Storable

instance : Storable Unit where
  encode _ := .unit
  decode
    | .unit => some ()
    | _ => none
  decode_encode _ := rfl

instance : Storable Bool where
  encode b := .bool b
  decode
    | .bool b => some b
    | _ => none
  decode_encode _ := rfl

instance : Storable Int where
  encode i := .int i
  decode
    | .int i => some i
    | _ => none
  decode_encode _ := rfl

instance : Storable Nat where
  encode n := .int n
  decode
    | .int i => if 0 ≤ i then some i.toNat else none
    | _ => none
  decode_encode n := by simp

instance : Storable String where
  encode s := .string s
  decode
    | .string s => some s
    | _ => none
  decode_encode _ := rfl

instance : Storable ByteArray where
  encode b := .bytes b
  decode
    | .bytes b => some b
    | _ => none
  decode_encode _ := rfl

instance {α : Type} [Storable α] : Storable (List α) where
  encode xs := .list (xs.map encode)
  decode
    | .list vs => decodeList vs
    | _ => none
  decode_encode xs := decodeList_map_encode xs

instance {α : Type} [Storable α] : Storable (Array α) where
  encode xs := .list (xs.toList.map encode)
  decode
    | .list vs => (decodeList vs).map List.toArray
    | _ => none
  decode_encode xs := by simp [decodeList_map_encode]

instance {α : Type} [Storable α] : Storable (Option α) where
  encode
    | none => .variant "none" .unit
    | some x => .variant "some" (encode x)
  decode
    | .variant "none" .unit => some none
    | .variant "some" v => (decode v).map some
    | _ => none
  decode_encode
    | none => rfl
    | some x => by simp

instance {α β : Type} [Storable α] [Storable β] : Storable (α × β) where
  encode p := .list [encode p.1, encode p.2]
  decode
    | .list [a, b] => do
      let a ← decode a
      let b ← decode b
      pure (a, b)
    | _ => none
  decode_encode p := by simp

end LeanGtk
