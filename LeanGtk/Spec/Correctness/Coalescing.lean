import LeanGtk.Event.Fast.Coalesce

/-! # Pointer motion coalescing (Plan.md §4.6 H-3, H-8, H-9, §8.4) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Only neighboring genuine hover samples in the same context may merge.
The output is a subsequence retaining every press, release, key and other
barrier in order, with no increase in queue size (H-9, S-7). -/
def coalescing_order : Prop :=
  ∀ mode s xs, let ys := Coalesce.run mode s xs
    Coalesce.Trace s xs ys ∧ ys.Sublist xs ∧ ys.length ≤ xs.length ∧
    ys.filter Coalesce.barrier = xs.filter Coalesce.barrier

/-- PRIMARY SPEC
From any starting position, the pointer agrees both at the end of
the stream and immediately before every non-hover event. The physical
coordinate retained for repairs and all other stream state agree (H-9). -/
def coalescing_position : Prop :=
  ∀ mode s xs p, let ys := Coalesce.run mode s xs
    ys.foldl Coalesce.track p = xs.foldl Coalesce.track p ∧
    Coalesce.checkpoints p ys = Coalesce.checkpoints p xs ∧
    ys.foldl Validator.State.advance s = xs.foldl Validator.State.advance s

/-- PRIMARY SPEC
For every raw stream, the selected delivery remains valid with the
original validator exit state and all necessary repairs (H-3, H-9). -/
def coalescing_valid : Prop :=
  ∀ mode lim s raw, let b := Coalesce.batch mode lim s raw
    Validator.Valid lim s b.events b.state ∧ b.state = (Validator.run lim s raw).state

/-- PRIMARY SPEC
The mode for secure dwell and sample-sensitive observers delivers the
complete validated sequence, including intermediate moves (H-8, H-9). -/
def coalescing_exact : Prop :=
  ∀ lim s raw, Coalesce.batch .everySample lim s raw = Validator.run lim s raw

end LeanGtk.Spec
