import LeanGtk.Core.Intern

/-! # Canonical symbols for strings, atoms and styles (Plan.md §8.4 P-2) -/

namespace LeanGtk.Spec
open Intern

/-- PRIMARY SPEC
Within one table, retrieving by value finds exactly its representative.
Boolean symbol equality agrees with equality of the represented values,
even when distinct keys have the same hash (P-2). -/
def intern_equality : Prop :=
  ∀ {α : Type} [BEq α] [Hashable α] (t : Table α) (a b : Symbol t) (x : α),
    (t.lookup x = some a ↔ a.value = x) ∧ ((a == b) = true ↔ a.value = b.value)

/-- PRIMARY SPEC
Interning returns the exact input. A hit leaves the table unchanged.
A miss adds one final slot. Every existing symbol keeps its meaning (P-2). -/
def intern_step : Prop :=
  ∀ {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (t : Table α) (x : α),
    let r := t.intern x
    r.symbol.value = x ∧ r.hit = (t.lookup x).isSome ∧
      (r.hit = true → r.next = t) ∧
      (r.hit = false → r.next.values = t.values.push x ∧ r.symbol.slot = t.values.size) ∧
      ∀ a : Symbol t, (r.keep a).value = a.value

/-- PRIMARY SPEC
Packing an array preserves every occurrence in order and retains at most
one slot per input position in the shared table (P-2). -/
def intern_pack : Prop :=
  ∀ {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (xs : Array α),
    (pack xs).decode = xs ∧ (pack xs).table.values.size ≤ xs.size

end LeanGtk.Spec
