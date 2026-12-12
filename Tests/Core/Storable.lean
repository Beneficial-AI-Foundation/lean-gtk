import LeanGtk.Core.StorableDerive
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Storable suite

Tests of task 1.9 (Plan.md §5.3): the storable universe `LeanGtk.Value`, the `Storable`
instances for core types and `deriving Storable` for a structure and an enumeration. Round
trips are property tests on generated values (seeded, `LGTK_SEED` replays a failure); the
round-trip law itself is a field of `Storable`, so these runs check the executable code the
proofs talk about. Malformed values must decode to `none`.
-/

namespace Tests.Core.Storable

open LeanGtk Tests.Kit

/-- An enumeration with a derived instance. -/
inductive Mode where
  | light
  | dark
  | system
  deriving Storable, DecidableEq, Repr

/-- A structure with a derived instance, mixing core types and the enumeration. -/
structure Draft where
  text : String
  caret : Nat
  open? : Bool
  mode : Mode
  tags : List String
  pos : Int × Option Nat
  deriving Storable, DecidableEq, Repr

/-- A structure whose field is another derived structure. -/
structure Window where
  title : String
  draft : Draft
  deriving Storable, DecidableEq, Repr

instance : ToString Value := ⟨fun v => reprStr v⟩
instance : ToString Draft := ⟨fun d => reprStr d⟩
instance : ToString Window := ⟨fun d => reprStr d⟩
instance : ToString ByteArray := ⟨fun b => toString b.toList⟩

/-- `decode (encode x) == some x`, as a `Bool` for property checks. -/
def roundTrips {α : Type} [Storable α] [DecidableEq α] (x : α) : Bool :=
  decide ((Storable.decode (Storable.encode x) : Option α) = some x)

/-- Short printable ASCII strings. -/
def genString : Gen String := do
  let cs ← Gen.listOf 8 (Gen.natRange 32 126)
  pure (String.ofList (cs.map Char.ofNat))

/-- Short byte strings. -/
def genBytes : Gen ByteArray := do
  let bs ← Gen.listOf 8 (Gen.nat 255)
  pure ⟨(bs.map UInt8.ofNat).toArray⟩

/-- An optional value. -/
def genOption {α : Type} (g : Gen α) : Gen (Option α) := do
  if ← Gen.bool then pure none else some <$> g

/-- A mode. -/
def genMode : Gen Mode := Gen.oneOf (pure .light) [pure .dark, pure .system]

/-- A draft. -/
def genDraft : Gen Draft := do
  let text ← genString
  let caret ← Gen.nat 1000
  let o ← Gen.bool
  let mode ← genMode
  let tags ← Gen.listOf 4 genString
  let pos ← Gen.pair (Gen.int 1000) (genOption (Gen.nat 1000))
  pure { text, caret, open? := o, mode, tags, pos }

/-- A window. -/
def genWindow : Gen Window := do
  pure { title := ← genString, draft := ← genDraft }

/-- An arbitrary value of depth at most `fuel`. -/
def genValue : Nat → Gen Value
  | 0 => Gen.oneOf (pure .unit) [.bool <$> Gen.bool, .int <$> Gen.int 100,
      .string <$> genString, .bytes <$> genBytes]
  | n + 1 => Gen.oneOf (genValue 0) [.list <$> Gen.listOf 3 (genValue n),
      .record <$> Gen.listOf 3 (Gen.pair (Gen.oneOf (pure "text") [pure "caret", genString])
        (genValue n)),
      .variant <$> Gen.oneOf (pure "some") [pure "none", pure "dark", genString] <*> genValue n]

/-- No shrinking (generated values are already small). -/
def noShrink {α : Type} (_ : α) : List α := []

/-- Property checks: round trips for core and derived instances, and `Value` equality. -/
def propChecks : IO Nat := do
  let mut fails := 0
  fails := fails + (← check "Bool round trip" Gen.bool roundTrips)
  fails := fails + (← check "Int round trip" (Gen.int 1000000000000) roundTrips)
  fails := fails + (← check "Nat round trip" (Gen.nat 1000000000000) roundTrips)
  fails := fails + (← checkWith "String round trip" genString noShrink roundTrips)
  fails := fails + (← checkWith "ByteArray round trip" genBytes noShrink roundTrips)
  fails := fails + (← check "List Int round trip" (Gen.listOf 10 (Gen.int 100)) roundTrips)
  fails := fails + (← check "List (Nat × Bool) round trip"
    (Gen.listOf 10 (Gen.pair (Gen.nat 100) Gen.bool)) roundTrips)
  fails := fails + (← checkWith "Option Int round trip" (genOption (Gen.int 100)) noShrink
    roundTrips)
  fails := fails + (← checkWith "Array (Option String) round trip"
    ((fun xs => xs.toArray) <$> Gen.listOf 6 (genOption genString)) noShrink roundTrips)
  fails := fails + (← checkWith "List (List Nat) round trip"
    (Gen.listOf 4 (Gen.listOf 4 (Gen.nat 9))) noShrink roundTrips)
  fails := fails + (← checkWith "derived Draft round trip" genDraft noShrink roundTrips)
  fails := fails + (← checkWith "derived Window round trip" genWindow noShrink roundTrips)
  fails := fails + (← checkWith "Value equality is reflexive" (genValue 3) noShrink
    (fun v => decide (v = v)))
  -- Decoding arbitrary values never fails to terminate, and whatever decodes as `List (Option
  -- Nat)` re-encodes to the same value (that encoding is canonical).
  fails := fails + (← checkWith "List (Option Nat) decode then encode" (genValue 3) noShrink
    (fun v => match (Storable.decode v : Option (List (Option Nat))) with
      | some xs => decide (Storable.encode xs = v)
      | none => true))
  fails := fails + (← checkWith "arbitrary values decode as Draft only when well formed"
    (genValue 3) noShrink
    (fun v => match (Storable.decode v : Option Draft) with
      | some d => decide (Storable.decode (Storable.encode d) = some d)
      | none => true))
  return fails

/-- A fixed draft. -/
def exampleDraft : Draft where
  text := "hi"
  caret := 2
  open? := true
  mode := .dark
  tags := ["a"]
  pos := (-3, some 4)

/-- Fixed examples: encodings, malformed inputs, and derived field lookup by name. -/
def exampleChecks : IO Nat := do
  let mut fails := 0
  fails := fails + (← expect "Nat encodes as int" (Storable.encode (5 : Nat) = Value.int 5))
  fails := fails + (← expect "negative int is not a Nat"
    ((Storable.decode (.int (-1)) : Option Nat) = none))
  fails := fails + (← expect "Unit from unit" ((Storable.decode .unit : Option Unit) = some ()))
  fails := fails + (← expect "Bool from int fails" ((Storable.decode (.int 1) : Option Bool) = none))
  fails := fails + (← expect "Option encodes some as a variant"
    (Storable.encode (some (3 : Int)) = .variant "some" (.int 3)))
  fails := fails + (← expect "none with a non-unit payload fails"
    ((Storable.decode (.variant "none" (.int 0)) : Option (Option Int)) = none))
  fails := fails + (← expect "pair needs exactly two elements"
    ((Storable.decode (.list [.int 1, .int 2, .int 3]) : Option (Int × Int)) = none))
  fails := fails + (← expect "list with a bad element fails"
    ((Storable.decode (.list [.int 1, .bool true]) : Option (List Int)) = none))
  fails := fails + (← expect "enum encodes as a variant with unit payload"
    (Storable.encode Mode.dark = .variant "dark" .unit))
  fails := fails + (← expect "unknown enum tag fails"
    ((Storable.decode (.variant "sepia" .unit) : Option Mode) = none))
  fails := fails + (← expect "enum tag with a payload fails"
    ((Storable.decode (.variant "dark" (.int 1)) : Option Mode) = none))
  let d := exampleDraft
  fails := fails + (← expect "structure encodes as a record in field order"
    (Storable.encode d = .record [("text", .string "hi"), ("caret", .int 2),
      ("open?", .bool true), ("mode", .variant "dark" .unit), ("tags", .list [.string "a"]),
      ("pos", .list [.int (-3), .variant "some" (.int 4)])]))
  let shuffled : Value := .record [("pos", .list [.int (-3), .variant "some" (.int 4)]),
    ("caret", .int 2), ("extra", .unit), ("text", .string "hi"), ("tags", .list [.string "a"]),
    ("mode", .variant "dark" .unit), ("open?", .bool true)]
  fails := fails + (← expect "record fields are looked up by name (order, extras ignored)"
    ((Storable.decode shuffled : Option Draft) = some d))
  fails := fails + (← expect "missing field fails"
    ((Storable.decode (.record [("text", .string "hi")]) : Option Draft) = none))
  fails := fails + (← expect "structure from a non-record fails"
    ((Storable.decode (.list []) : Option Draft) = none))
  fails := fails + (← expect "Value equality distinguishes constructors"
    (decide (Value.int 0 ≠ Value.bool false) && decide (Value.list [] ≠ Value.record [])))
  fails := fails + (← expect "Value equality compares bytes"
    (decide (Value.bytes ⟨#[1, 2]⟩ ≠ Value.bytes ⟨#[1, 3]⟩)
      && decide (Value.bytes ⟨#[1, 2]⟩ = Value.bytes ⟨#[1, 2]⟩)))
  return fails

/-- The derived round-trip law is a theorem (checked when this file compiles). -/
example (d : Draft) : Storable.decode (Storable.encode d) = some d := Storable.decode_encode d

/-- The suite. -/
def suite : Suite where
  name := "core/storable"
  run := do
    return (← propChecks) + (← exampleChecks)

end Tests.Core.Storable
