/-!
# The storable universe

Plan.md §5.3 (local state "needs `Storable` (derivable): the store holds a typed universe of
values, so no unsafe cast is needed, and local state can be saved and restored"), task 1.9.

`LeanGtk.Value` is that universe: unit, booleans, integers, strings, byte strings, lists,
records (named fields, in order) and variants (a tag and a payload). It is a plain inductive
type, so values can be compared (`DecidableEq`, written by hand because the deriving handler
does not support nested inductives) and printed (`Repr`, written by hand and structurally: the derived one is compiled as a `partial`
function, which the environment scan rejects); nothing here performs any effect.
-/

namespace LeanGtk

/-- A value of the storable universe. Records keep their fields in order; a record may carry
any field names (the decoders of `Storable` look fields up by name). -/
inductive Value where
  /-- The single value of `Unit`. -/
  | unit
  /-- A boolean. -/
  | bool (b : Bool)
  /-- An integer (natural numbers are stored as non-negative integers). -/
  | int (i : Int)
  /-- A string. -/
  | string (s : String)
  /-- A byte string. -/
  | bytes (b : ByteArray)
  /-- A list of values. -/
  | list (xs : List Value)
  /-- A record: named fields in order. -/
  | record (fields : List (String × Value))
  /-- A variant: a constructor tag and its payload. -/
  | variant (tag : String) (payload : Value)
  deriving Inhabited

namespace Value

/-- The constructor name of a value, for messages and tests. -/
def kind : Value → String
  | unit => "unit"
  | bool _ => "bool"
  | int _ => "int"
  | string _ => "string"
  | bytes _ => "bytes"
  | list _ => "list"
  | record _ => "record"
  | variant _ _ => "variant"

/-- The position of a value's constructor in the declaration (0 to 7); used to rule out
equality between different constructors in `decEq`. -/
def tag : Value → Nat
  | unit => 0
  | bool _ => 1
  | int _ => 2
  | string _ => 3
  | bytes _ => 4
  | list _ => 5
  | record _ => 6
  | variant _ _ => 7

mutual

/-- Decides equality of two values. -/
def decEq (a b : Value) : Decidable (a = b) :=
  if ht : a.tag = b.tag then
    match a, b, ht with
    | unit, unit, _ => isTrue rfl
    | bool x, bool y, _ =>
      if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
    | int x, int y, _ =>
      if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
    | string x, string y, _ =>
      if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
    | bytes x, bytes y, _ =>
      if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
    | list xs, list ys, _ =>
      match decEqList xs ys with
      | isTrue h => isTrue (h ▸ rfl)
      | isFalse h => isFalse (fun e => by cases e; exact h rfl)
    | record xs, record ys, _ =>
      match decEqFields xs ys with
      | isTrue h => isTrue (h ▸ rfl)
      | isFalse h => isFalse (fun e => by cases e; exact h rfl)
    | variant s x, variant t y, _ =>
      if hs : s = t then
        match decEq x y with
        | isTrue h => isTrue (hs ▸ h ▸ rfl)
        | isFalse h => isFalse (fun e => by cases e; exact h rfl)
      else isFalse (fun e => by cases e; exact hs rfl)
  else isFalse (fun e => ht (e ▸ rfl))

/-- Decides equality of two lists of values. -/
def decEqList : (xs ys : List Value) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun e => by cases e)
  | _ :: _, [] => isFalse (fun e => by cases e)
  | x :: xs, y :: ys =>
    match decEq x y, decEqList xs ys with
    | isTrue h1, isTrue h2 => isTrue (h1 ▸ h2 ▸ rfl)
    | isFalse h, _ => isFalse (fun e => by cases e; exact h rfl)
    | _, isFalse h => isFalse (fun e => by cases e; exact h rfl)

/-- Decides equality of two lists of record fields. -/
def decEqFields : (xs ys : List (String × Value)) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun e => by cases e)
  | _ :: _, [] => isFalse (fun e => by cases e)
  | (s, x) :: xs, (t, y) :: ys =>
    if hs : s = t then
      match decEq x y, decEqFields xs ys with
      | isTrue h1, isTrue h2 => isTrue (hs ▸ h1 ▸ h2 ▸ rfl)
      | isFalse h, _ => isFalse (fun e => by cases e; exact h rfl)
      | _, isFalse h => isFalse (fun e => by cases e; exact h rfl)
    else isFalse (fun e => by cases e; exact hs rfl)

end

instance : DecidableEq Value := decEq

mutual

/-- Renders a value as Lean-like source text (structural, so the instance is not `partial`). -/
def toText : Value → String
  | unit => "Value.unit"
  | bool b => s!"(Value.bool {b})"
  | int i => s!"(Value.int {i})"
  | string t => s!"(Value.string {t.quote})"
  | bytes b => s!"(Value.bytes {b.data.toList})"
  | list xs => s!"(Value.list [{listText xs}])"
  | record fs => s!"(Value.record [{fieldsText fs}])"
  | variant t p => s!"(Value.variant {t.quote} {toText p})"

/-- Renders a list of values, comma-separated. -/
def listText : List Value → String
  | [] => ""
  | [x] => toText x
  | x :: xs => toText x ++ ", " ++ listText xs

/-- Renders a list of record fields as `(name, value)` pairs, comma-separated. -/
def fieldsText : List (String × Value) → String
  | [] => ""
  | [(n, x)] => s!"({n.quote}, {toText x})"
  | (n, x) :: fs => s!"({n.quote}, {toText x}), " ++ fieldsText fs

end

instance : Repr Value := ⟨fun v _ => toText v⟩

/-- The value of the field `name` in a record's field list: the first field with that name. -/
def field? (fields : List (String × Value)) (name : String) : Option Value :=
  fields.lookup name

end Value

end LeanGtk
