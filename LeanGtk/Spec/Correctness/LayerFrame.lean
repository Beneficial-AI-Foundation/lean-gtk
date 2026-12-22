import LeanGtk.App.Fast.LayerFrame

/-! # Layer presentation contracts (Plan.md §8.4 R-4, R-6, P-1, P-3) -/

namespace LeanGtk.Spec
open Presentation

/-- PRIMARY SPEC
For any previous layer cache and certified fallback, projecting away
the next cache recovers the entire reference output or error, including
damage and all transfer bytes (P-1, P-3, R-4, R-6). -/
def layer_frame_present : Prop :=
  ∀ {σ μ ε : Type} {lim : Limits} {fallback : Presenter σ μ ε lim},
    @present σ μ ε lim = fallback → ∀ old t prev f,
      (layerPresent fallback old t prev f).map Prod.fst = present t prev f

/-- PRIMARY SPEC
A successful presentation retains at most one canvas of RGBA pixels,
even when the previous cache was larger (P-3). -/
def layer_frame_bound : Prop :=
  ∀ {σ μ ε : Type} {lim : Limits} (fallback : Presenter σ μ ε lim) old t prev f pair,
    layerPresent fallback old t prev f = .ok pair → Layers.bytes pair.2 ≤ 4*t.w*t.h

/-- PRIMARY SPEC
An unsuccessful layer attempt passes the same inputs to the fallback.
Successful delegation clears stale layer slots (P-1, P-3). -/
def layer_frame_fallback : Prop :=
  ∀ {σ μ ε : Type} {lim : Limits} (fallback : Presenter σ μ ε lim)
      old t prev (f : Snapshot.Frame σ μ ε lim),
    layerRaster? lim old t f.displayList = none →
      layerPresent fallback old t prev f = (fallback t prev f).map (fun out => (out,[]))

end LeanGtk.Spec
