import LeanGtk.Widgets.TileCache

/-! # Page tile resource guarantees (Plan.md §4.1 S-7, §1.4 R-PDF-2) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
S-7, R-PDF-2. The sum of all resident page tile pixel buffer sizes stays
within the chosen byte budget. Both the resident tile count and the number
of outstanding render requests stay within the event queue limit. -/
def tile_cache_bounds : Prop :=
  ∀ (lim : Limits) (budget : Nat) (s : TileCache.State lim budget),
    (s.entries.map fun e => e.image.bytes.size).sum ≤ budget ∧
    s.entries.length ≤ lim.eventQueue ∧ s.pending.length ≤ lim.eventQueue

/-- PRIMARY SPEC
S-7, R-PDF-2. A response from another generation or without an exact
outstanding request cannot change the cache or consume pending work. -/
def tile_cache_stale : Prop :=
  ∀ (lim : Limits) (budget : Nat) (s : TileCache.State lim budget)
    (r : TileCache.Request) (image : Image),
    r.generation ≠ s.generation ∨ r ∉ s.pending → s.receive r image = .ok s

end LeanGtk.Spec
