import LeanGtk.App.Cmd
import Std.Data.HashMap.Lemmas

/-! # Explicit settings commands (Plan.md §3.3, §4.11 C-2, §5.7)

Use Request and Response as the effect and reply types of a Program, or
wrap them in application-specific sums. Only the host chooses a backing
store, authorizes scopes and handles persistence. It must validate external
data before constructing a Value. Route replies through the original
EffectId. Memory is a pure reference interpreter for tests and previews.
-/

namespace LeanGtk.Storage

/-- A logical name in a host-approved scope. Neither string is a path. -/
structure Address where
  /-- Names a group of settings. The host decides which scopes a program may use. -/
  scope : String
  /-- Names one setting in the scope. -/
  name : String
  deriving Repr, DecidableEq, Hashable

/-- One type and schema version per setting. Bump the version when changing
the encoding, including when another type shares the same Value encoding. -/
structure Key (α : Type) where
  /-- Where the setting is stored. -/
  address : Address
  /-- Version of the encoding. A stored value with another version is reported as unsupported. -/
  version : Nat := 1
  deriving Repr, DecidableEq

/-- The host persists the schema version alongside the storable payload. -/
structure Stored where
  /-- `Key.version` at the time of writing. -/
  version : Nat
  /-- The encoded setting. -/
  value : Value
  deriving Repr, DecidableEq

/-- The complete settings protocol, with no operation on ambient state. -/
inductive Request where
  /-- Read a setting. -/
  | read (address : Address)
  /-- Store a setting, replacing the old value. -/
  | write (address : Address) (item : Stored)
  /-- Delete a setting. In `Memory` a missing one is not an error. -/
  | remove (address : Address)
  deriving Repr, DecidableEq

/-- Missing values, host errors and successful mutations are distinct. -/
inductive Response where
  /-- The stored item, or `none` if there is none. -/
  | read (address : Address) (result : Result (Option Stored))
  /-- Whether the value was stored. -/
  | write (address : Address) (result : Result Unit)
  /-- Whether the setting was removed. -/
  | remove (address : Address) (result : Result Unit)

variable {α μ : Type}

/-- Pack a typed value for a write, including writes inside larger effect types. -/
def Key.encode [Storable α] (key : Key α) (x : α) : Stored :=
  ⟨key.version,Storable.encode x⟩

/-- Ask the host for a setting. Only a successful missing result means absence. -/
def Key.read (key : Key α) : Cmd μ Request := .app (.read key.address)

/-- Ask the host to persist one value. -/
def Key.write [Storable α] (key : Key α) (x : α) : Cmd μ Request :=
  .app (.write key.address (key.encode x))

/-- Ask the host to remove a setting, including one with an obsolete schema. -/
def Key.remove (key : Key α) : Cmd μ Request := .app (.remove key.address)

/-- Decode a read reply for this key. Preserve host errors, reject unrelated
responses and require the expected schema before accepting the payload. -/
def Key.decode [Storable α] (key : Key α) (reply : Response) : Result (Option α) := do
  let .read address result := reply | throw (.protocol "storage" "expected a read reply")
  if address != key.address then throw (.protocol "storage" "wrong setting")
  let some stored ← result | return none
  if stored.version != key.version then throw (.unsupported "setting schema")
  let some x := Storable.decode (α := α) stored.value
    | throw (.invalidArgument "invalid setting payload")
  return some x

/-- Dispatch forwards the exact versioned value without interpreting it. -/
theorem Key.dispatch_write [Storable α] (key : Key α) (x : α) (lim : Limits)
    (s : Activation.State) :
    Cmd.execute lim s (key.write x : Cmd μ Request) =
      .ok (.app (.write key.address (key.encode x))) := rfl

/-- An immutable reference host. Retain the returned state across invocations. -/
structure Memory where
  /-- The stored items. -/
  entries : Std.HashMap Address Stored := ∅

namespace Memory

/-- Interpret one explicit request. Reading leaves the store unchanged.
Removing a missing key succeeds and does not create a replacement. -/
def run (m : Memory) : Request → Memory × Response
  | .read k => (m,.read k (.ok m.entries[k]?))
  | .write k item => (⟨m.entries.insert k item⟩,.write k (.ok ()))
  | .remove k => (⟨m.entries.erase k⟩,.remove k (.ok ()))

/-- Observe a typed key through a read response from the reference host. -/
def read [Storable α] (m : Memory) (key : Key α) : Result (Option α) :=
  key.decode (m.run (.read key.address)).2

/-- A write followed by a read of the same typed key recovers the exact value. -/
theorem read_write [Storable α] (m : Memory) (key : Key α) (x : α) :
    (m.run (.write key.address (key.encode x))).1.read key = .ok (some x) := by
  simp [read,run,Key.encode,Key.decode,bind,Except.bind,pure,Except.pure]

/-- Removing a key restores absence, regardless of its previous contents. -/
theorem read_remove [Storable α] (m : Memory) (key : Key α) :
    (m.run (.remove key.address)).1.read key = .ok none := by
  simp [read,run,Key.decode,bind,Except.bind,pure,Except.pure]

/-- Mutating a different address leaves every observable read result intact,
including absence and decoding errors. -/
theorem isolated [Storable α] (m : Memory) (key : Key α) (other : Address)
    (h : other ≠ key.address) (item : Stored) :
    (m.run (.write other item)).1.read key = m.read key ∧
    (m.run (.remove other)).1.read key = m.read key := by
  simp [read,run,Std.HashMap.getElem?_insert,Std.HashMap.getElem?_erase,h]

end Memory
end LeanGtk.Storage
