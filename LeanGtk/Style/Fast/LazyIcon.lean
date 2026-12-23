import LeanGtk.Style.Symbols
import LeanGtk.Graphics.DisplayList

/-!
# Deferred Lucide geometry (Plan.md §5.5, §8.4 P-3)

Use one sheet for icons sharing a device frame. Allocate the index only
on first use and transform only requested paths. Frame and symbol determine
all geometry, while the current ink is supplied separately for each draw.
-/

namespace LeanGtk.LazyIcon

/-- A transformed centerline and stroke, or no drawing for an empty frame. -/
abbrev Geometry := Option (Path × StrokeStyle)

/-- Prepare the 24-unit symbol for the given snapped frame. -/
def prepare (symbol : Symbol) (frame : IRect) : Geometry :=
  let side := min (frame.x1 - frame.x0) (frame.y1 - frame.y0)
  if side ≤ 0 then none else
    let k := (side : Rat) / 24
    let dx := ((frame.x0 + frame.x1 - side : Int) : Rat) / 2
    let dy := ((frame.y0 + frame.y1 - side : Int) : Rat) / 2
    let path := symbol.path.transform ⟨k,0,0,k,dx,dy⟩
    some (path,{ width := 2 * k, cap := .round, join := .round })

private theorem indexed (symbol : Symbol) : Symbol.all[symbol.ctorIdx]? = some symbol := by
  cases symbol <;> rfl

/-- A single-frame cache indexed by the complete set of generated symbols. -/
structure Sheet (frame : IRect) where
  slots : Thunk (Array (Thunk Geometry))
  valid : ∀ s : Symbol, slots.get[s.ctorIdx]? = some ⟨fun _ => prepare s frame⟩

/-- Creating a sheet does not traverse the symbols or their paths. -/
def create (frame : IRect) : Sheet frame where
  slots := ⟨fun _ => Symbol.all.map fun s => ⟨fun _ => prepare s frame⟩⟩
  valid := by
    intro s
    simp [Thunk.get,indexed]

variable {frame : IRect}

/-- Force a single geometry slot. The indexed lookup always succeeds. -/
def Sheet.lookup (sheet : Sheet frame) (symbol : Symbol) : Geometry :=
  sheet.slots.get[symbol.ctorIdx]?.bind Thunk.get

/-- Every geometry lookup returns the corresponding fresh transform. -/
theorem Sheet.lookup_eq (sheet : Sheet frame) (symbol : Symbol) :
    sheet.lookup symbol = prepare symbol frame := by
  rw [lookup,sheet.valid]
  rfl

/-- Supply the current foreground without invalidating cached geometry. -/
def Sheet.draw (sheet : Sheet frame) (symbol : Symbol) (ink : Rgba) : DisplayList :=
  match sheet.lookup symbol with
  | none => .container []
  | some (path,style) => .stroke path style (.solid ink)

end LeanGtk.LazyIcon
