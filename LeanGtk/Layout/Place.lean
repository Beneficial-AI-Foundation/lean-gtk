import LeanGtk.Core.Geom

/-! # Anchored in-window placement (Plan.md §4.6 H-1, R-PDF-6)

Try the requested side, flip when the opposite side has more room and the
preferred one does not fit, then slide into the window. Shrink only when a
dimension exceeds the entire window. Window and anchor use the same coordinates.
-/
namespace LeanGtk.Placement

/-- Horizontal sides follow the reading direction. -/
inductive Side where
  | above | below | leading | trailing
  deriving Repr, DecidableEq

-- An oversized layer can straddle the anchor. Never make it smaller merely
-- because the anchor is close to the center of a small window.
private def choose (lo hi first last extent gap : Len) (after : Bool) : Len :=
  let beforeRoom := first - gap - lo
  let afterRoom := hi - last - gap
  let forward := if after then extent ≤ afterRoom || beforeRoom ≤ afterRoom
    else extent > beforeRoom && beforeRoom < afterRoom
  if forward then last + gap else first - gap - extent

private def limit (lo hi extent : Len) := max 0 (min extent (hi - lo))

private def clamp (lo hi extent x : Len) := max lo (min (hi - extent) x)

/-- Fit an anchored layer to a possibly offset window. Negative gaps act as
zero. A negative extent or an inverted window axis gives zero on that axis. -/
def place (window anchor : Rect) (size : Size) (side : Side := .below)
    (gap : Len := 4) (rtl : Bool := false) : Rect :=
  let w := limit window.x0 window.x1 size.w
  let h := limit window.y0 window.y1 size.h
  let vertical := side == .below || side == .above
  let x := if vertical then (if rtl then anchor.x1 - w else anchor.x0)
    else choose window.x0 window.x1 anchor.x0 anchor.x1 w (max 0 gap) ((side == .trailing) != rtl)
  let y := if vertical then
      choose window.y0 window.y1 anchor.y0 anchor.y1 h (max 0 gap) (side == .below)
    else anchor.y0
  .ofOriginSize ⟨clamp window.x0 window.x1 w x,clamp window.y0 window.y1 h y⟩ ⟨w,h⟩

private theorem axis (lo hi size pos x : Len)
    (a : clamp lo hi (limit lo hi size) pos ≤ x)
    (b : x < clamp lo hi (limit lo hi size) pos + limit lo hi size) :
    lo ≤ x ∧ x < hi := by
  unfold clamp limit at *
  have hz : Coord.key (0 : Len) = 0 := rfl
  coord_omega Len

/-- Every point of the returned half-open rectangle lies in the window. -/
theorem place_inside (window anchor : Rect) (size : Size) (side : Side) (gap : Len)
    (rtl : Bool) : place window anchor size side gap rtl ⊆ window := by
  intro p h
  simp only [place,GRect.ofOriginSize,GRect.contains] at h
  exact ⟨(axis _ _ _ _ _ h.1 h.2.1).1,(axis _ _ _ _ _ h.1 h.2.1).2,
    axis _ _ _ _ _ h.2.2.1 h.2.2.2⟩

/-- The layer keeps its requested size exactly on all axes that fit. -/
theorem place_size (window anchor : Rect) (size : Size) (side : Side) (gap : Len)
    (rtl : Bool) : (place window anchor size side gap rtl).size =
      ⟨max 0 (min size.w window.width),max 0 (min size.h window.height)⟩ := by
  simp only [place,GRect.size,GRect.width,GRect.height,GRect.ofOriginSize,limit,GSize.mk.injEq]
  constructor <;> coord_omega Len

end LeanGtk.Placement
