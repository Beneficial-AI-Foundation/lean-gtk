import Std.Data.HashMap.Lemmas

/-! # Snapshot-local interning (Plan.md §8.4 P-2) -/

namespace LeanGtk.Intern

/-- A dense insertion-ordered array, indexed by a hash table. Both structures
share the stored values. Only insertion order determines slot numbers. Scope
the pool to the lifetime of its already bounded source data. -/
structure Table (α : Type) [BEq α] [Hashable α] where
  private mk ::
  values : Array α
  index : Std.HashMap α Nat
  coherent : ∀ (x : α) (i : Nat), index[x]? = some i ↔ values[i]? = some x

variable {α : Type} [BEq α] [Hashable α]

/-- A slot belongs to a particular pool snapshot, even if another pool
has the same size. Comparison requires no inspection of pooled values. -/
structure Symbol (t : Table α) where
  slot : Nat
  bound : slot < t.values.size
  deriving Repr

instance {t : Table α} : BEq (Symbol t) := ⟨fun a b => a.slot == b.slot⟩

instance {t : Table α} : LawfulBEq (Symbol t) where
  eq_of_beq := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ h
    have : a = b := eq_of_beq (show (a == b) = true from h)
    subst b
    rfl
  rfl := by intro a; exact beq_self_eq_true a.slot

/-- Read the shared representative, with no out-of-range case. -/
def Symbol.value {t : Table α} (s : Symbol t) : α := t.values[s.slot]'s.bound

/-- New empty table, independent of other pools. -/
def Table.empty (α : Type) [BEq α] [Hashable α] : Table α :=
  ⟨#[],∅,by simp⟩

/-- Look up an existing symbol by value. A collision still compares keys. -/
def Table.lookup (t : Table α) (x : α) : Option (Symbol t) :=
  match h : t.index[x]? with
  | none => none
  | some i =>
    some ⟨i,(Array.getElem?_eq_some_iff.mp ((t.coherent x i).mp h)).choose⟩

/-- An insertion result preserves every existing slot. -/
structure Step (t : Table α) where
  next : Table α
  symbol : Symbol next
  stable : ∀ (i : Nat), i < t.values.size → next.values[i]? = t.values[i]?

/-- Retag an older symbol for this extension in constant time. -/
def Step.keep {t : Table α} (r : Step t) (s : Symbol t) : Symbol r.next :=
  ⟨s.slot,by
    have h := (r.stable s.slot s.bound).trans (Array.getElem?_eq_getElem s.bound)
    exact (Array.getElem?_eq_some_iff.mp h).choose⟩

/-- Did the operation find a previous slot? -/
def Step.hit {t : Table α} (r : Step t) : Bool := decide (r.symbol.slot < t.values.size)

variable [LawfulBEq α]

private theorem extend (t : Table α) (x : α) (fresh : t.index[x]? = none) :
    ∀ (y : α) (i : Nat), (t.index.insert x t.values.size)[y]? = some i ↔
      (t.values.push x)[i]? = some y := by
  intro y i
  simp only [Std.HashMap.getElem?_insert,beq_iff_eq,Array.getElem?_push]
  by_cases e : x = y
  · subst y
    have no : t.values[i]? ≠ some x := by simp [Ne,← t.coherent,fresh]
    by_cases h : i = t.values.size
    · simp [h]
    · simp [h,Ne.symm h,no]
  · by_cases h : i = t.values.size
    · subst i
      simp [e,t.coherent]
    · simp [h,e,t.coherent]

/-- Return the canonical symbol, appending the value only on a miss.
Carry earlier symbols to the result with Step.keep. -/
def Table.intern (t : Table α) (x : α) : Step t :=
  match h : t.index[x]? with
  | some i =>
    ⟨t,⟨i,(Array.getElem?_eq_some_iff.mp ((t.coherent x i).mp h)).choose⟩,fun _ _ => rfl⟩
  | none =>
    let next : Table α := ⟨t.values.push x,t.index.insert x t.values.size,extend t x h⟩
    ⟨next,⟨t.values.size,by simp [next]⟩,fun i hi => by
      simp [next,Array.getElem?_push,Nat.ne_of_lt hi]⟩

/-- A sequence of references into a single pool, one slot per occurrence. -/
structure Batch (α : Type) [BEq α] [Hashable α] where
  table : Table α
  slots : Array Nat
  valid : ∀ i ∈ slots, i < table.values.size

/-- Append one occurrence without revisiting earlier references. -/
def Batch.push (b : Batch α) (x : α) : Batch α :=
  let r := b.table.intern x
  ⟨r.next,b.slots.push r.symbol.slot,by
    intro i hi
    rcases Array.mem_push.mp hi with old | rfl
    · exact (r.keep ⟨i,b.valid i old⟩).bound
    · exact r.symbol.bound⟩

/-- Intern an array in one left-to-right pass. The hash table is never enumerated. -/
def pack (xs : Array α) : Batch α :=
  xs.foldl Batch.push ⟨.empty α,#[],by simp⟩

/-- Read a typed symbol by input position. -/
def Batch.symbol (b : Batch α) (i : Fin b.slots.size) : Symbol b.table :=
  ⟨b.slots[i],b.valid _ (Array.getElem_mem i.isLt)⟩

/-- Expand the slot sequence back to values in source order. -/
def Batch.decode (b : Batch α) : Array α :=
  b.slots.pmap (fun i h => b.table.values[i]'h) b.valid

end LeanGtk.Intern
