import LeanGtk.Graphics.Fast.RowBlocks
import LeanGtk.App.Fast.Surface

/-! # Reuse an exact previous 3× front (Plan.md §4.12 P-1, P-3, §8.4 R-NES-8)

The current display list must pass the 3× blit checks before inspecting
the old source. Only exact source-row matches reuse previous pixels.
The ordinary presentation policy still computes damage and transfers.
Compiler selectors stay inactive until the paired trial.
-/

namespace LeanGtk.Presentation

attribute [local csimp] LeanGtk.Image.Fast.scaleNearestReuse_eq_blocks

variable {σ μ ε : Type} {lim : Limits}

/-- Scale from an independently certified previous front when available.
An unrecognized previous display list uses the standard triple expander. -/
def scaleFrom (lim : Limits) (old : Front) (img : Image) : Result Image :=
  match source? lim old with
  | some src => Image.Fast.scaleNearestReuse src.val old.surface src.property img
  | none => Image.Fast.scaleNearestTriple lim 3 img

/-- Previous content affects only the work needed to obtain the result. -/
theorem scaleFrom_eq (lim : Limits) (old : Front) (img : Image) :
    scaleFrom lim old img = Image.scaleNearest lim 3 img := by
  unfold scaleFrom
  split
  · exact Image.Fast.scaleNearestReuse_eq ..
  · rw [← Image.Fast.scaleNearest_eq_triple,Image.Fast.scaleNearest_eq]

/-- Try row reuse for equal-width targets, including partial overlap after
a height change. All other shapes take the existing surface dispatch. -/
def reuseChoice : RasterChoice σ μ ε lim := fun t previous frame =>
  match previous with
  | some old =>
    if old.target.w == t.w then
      match blit3With? lim (scaleFrom lim old) (scaleFrom_eq lim old) t frame.displayList with
      | some s => some s
      | none => surfaceChoice t previous frame
    else surfaceChoice t previous frame
  | none => surfaceChoice t previous frame

/-- Candidate presentation using the same side checks, damage and upload policy. -/
def reusePresent (t : Target) (previous : Option Front) (f : Snapshot.Frame σ μ ε lim) :
    Result (Output σ μ ε lim) :=
  presentWith reuseChoice t previous f

/-- Equality with the current presentation policy for every result and error. -/
theorem surfacePresent_eq_reusePresent : @surfacePresent = @reusePresent := by
  funext σ μ ε lim
  exact (presentWith_eq surfaceChoice).symm.trans (presentWith_eq reuseChoice)

/-- Inactive selector for the Runtime call site of the reference presenter. -/
theorem present_eq_reusePresent : @present = @reusePresent :=
  present_eq_surfacePresent.trans surfacePresent_eq_reusePresent

end LeanGtk.Presentation
