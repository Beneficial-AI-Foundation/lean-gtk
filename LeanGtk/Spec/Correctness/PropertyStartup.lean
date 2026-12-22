import LeanGtk.Text.Fast.Grapheme

/-! # Deferred Unicode property tables (Plan.md §4.4 T-2, T-4, T-8, §8.4 P-1, P-3) -/

namespace LeanGtk.Spec
open Unicode

/-- PRIMARY SPEC
A forced ASCII index contains exactly 128 slots. Each delayed entry
agrees with the reference property at its scalar (P-3, T-2, T-4, T-8). -/
def property_startup_slots : Prop :=
  ∀ {α : Type} (f : Nat → α),
    (AsciiCache.create f).get.size = 128 ∧
    ∀ cp (h : cp < (AsciiCache.create f).get.size),
      (AsciiCache.create f).get[cp].get = f cp

/-- PRIMARY SPEC
Reading the delayed cache or falling back outside ASCII preserves the
reference function for every input index (P-1, P-3). -/
def property_startup_read : Prop :=
  ∀ {α : Type} (f : Nat → α),
    f = AsciiCache.read f (AsciiCache.create f) (AsciiCache.size f)

end LeanGtk.Spec
