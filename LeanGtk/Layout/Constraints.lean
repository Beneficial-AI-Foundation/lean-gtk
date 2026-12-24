import LeanGtk.Core.Geom
import LeanGtk.Core.Error

/-!
# Layout constraints in logical pixels (Plan.md §4.5 L-1, §5.4)

A minimum is finite and nonnegative. A maximum is finite or absent. The four proof
fields keep invalid intervals out of the layout protocol, including for user layouts.
-/

namespace LeanGtk

/-- A finite upper bound or an unrestricted axis, with no numeric sentinel. -/
inductive MaxLen where
  /-- At most this length, which is itself allowed. -/
  | finite (value : Len)
  /-- No upper bound. -/
  | infinity
  deriving DecidableEq, Repr, Inhabited

namespace MaxLen

/-- Whether a logical length is below this upper bound, inclusively. -/
def admits (hi : MaxLen) (x : Len) : Prop :=
  match hi with
  | .finite v => x ≤ v
  | .infinity => True

instance (hi : MaxLen) (x : Len) : Decidable (hi.admits x) := by
  cases hi <;> unfold admits <;> infer_instance

/-- A smaller length remains within any upper bound. -/
theorem admits_mono {hi : MaxLen} {x y : Len} (hx : x ≤ y) (hy : hi.admits y) :
    hi.admits x := by
  cases hi <;> simp only [admits] at * <;> coord_omega Len

/-- Limit a length to the supplied maximum, leaving an unbounded axis alone. -/
def cap (hi : MaxLen) (x : Len) : Len :=
  match hi with
  | .finite v => min v x
  | .infinity => x

/-- Clamp to the closed interval starting at the supplied minimum. -/
def clamp (hi : MaxLen) (lo x : Len) : Len := hi.cap (max lo x)

/-- A clamped length obeys both bounds of a consistent interval. -/
theorem clamp_fits (hi : MaxLen) (lo x : Len) (ok : hi.admits lo) :
    lo ≤ hi.clamp lo x ∧ hi.admits (hi.clamp lo x) := by
  cases hi <;> simp only [clamp, cap, admits, and_true] at * <;> coord_omega Len

/-- A legal proposal is unchanged. -/
theorem clamp_eq {hi : MaxLen} {lo x : Len} (a : lo ≤ x) (b : hi.admits x) :
    hi.clamp lo x = x := by
  cases hi <;> simp only [clamp, cap, admits] at * <;> coord_omega Len

/-- Increasing a proposal never decreases the constrained length. -/
theorem clamp_mono (hi : MaxLen) (lo : Len) {x y : Len} (h : x ≤ y) :
    hi.clamp lo x ≤ hi.clamp lo y := by
  cases hi <;> simp only [clamp, cap] <;> coord_omega Len

end MaxLen

/-- A parent's layout proposal. The maximum on either axis may be unbounded. -/
structure Constraints where
  /-- Smallest width. Never negative. -/
  minW : Len
  /-- Smallest height. Never negative. -/
  minH : Len
  /-- Largest width. Never below `minW`. -/
  maxW : MaxLen
  /-- Largest height. Never below `minH`. -/
  maxH : MaxLen
  wNonneg : 0 ≤ minW
  hNonneg : 0 ≤ minH
  wValid : maxW.admits minW
  hValid : maxH.admits minH
  deriving DecidableEq, Repr

namespace Constraints

/-- Natural-size layout with no upper bounds. -/
def unbounded : Constraints :=
  ⟨0, 0, .infinity, .infinity, by decide, by decide, trivial, trivial⟩

instance : Inhabited Constraints := ⟨unbounded⟩

/-- Validate intervals supplied dynamically, reporting negative or inverted proposals. -/
def checked (minW minH : Len) (maxW maxH : MaxLen) : Result Constraints :=
  if h : 0 ≤ minW ∧ 0 ≤ minH ∧ maxW.admits minW ∧ maxH.admits minH then
    .ok ⟨minW, minH, maxW, maxH, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  else .error (.invalidArgument "negative or inverted layout constraints")

/-- Fix both axes to a nonnegative size, treating a negative dimension as zero. -/
def tight (s : Size) : Constraints :=
  let w := max 0 s.w
  let h := max 0 s.h
  ⟨w, h, .finite w, .finite h, by unfold w; coord_omega Len, by unfold h; coord_omega Len,
    by unfold MaxLen.admits; coord_omega Len, by unfold MaxLen.admits; coord_omega Len⟩

/-- Keep the maxima and remove the minimum size requirement. -/
def loosen (c : Constraints) : Constraints :=
  ⟨0, 0, c.maxW, c.maxH, by decide, by decide, MaxLen.admits_mono c.wNonneg c.wValid,
    MaxLen.admits_mono c.hNonneg c.hValid⟩

/-- A finite space in which a child may shrink to zero. -/
def loose (s : Size) : Constraints := (tight s).loosen

/-- Whether a size satisfies both axes of the proposal (L-1). -/
def Fits (c : Constraints) (s : Size) : Prop :=
  c.minW ≤ s.w ∧ c.maxW.admits s.w ∧ c.minH ≤ s.h ∧ c.maxH.admits s.h

instance (c : Constraints) (s : Size) : Decidable (c.Fits s) := by
  unfold Fits; infer_instance

/-- Project a proposed size onto the valid interval for each axis. -/
def constrain (c : Constraints) (s : Size) : Size :=
  ⟨c.maxW.clamp c.minW s.w, c.maxH.clamp c.minH s.h⟩

/-- Every constrained proposal satisfies both minima and both maxima (L-1). -/
theorem constrain_fits (c : Constraints) (s : Size) : c.Fits (c.constrain s) := by
  obtain ⟨wl,wh⟩ := MaxLen.clamp_fits _ _ s.w c.wValid
  obtain ⟨hl,hh⟩ := MaxLen.clamp_fits _ _ s.h c.hValid
  exact ⟨wl,wh,hl,hh⟩

/-- Every fitting size has nonnegative dimensions. -/
theorem Fits.nonneg {c : Constraints} {s : Size} (h : c.Fits s) : 0 ≤ s.w ∧ 0 ≤ s.h := by
  have hw := c.wNonneg
  have hh := c.hNonneg
  unfold Fits at h
  coord_omega Len

/-- Constraining a valid proposal is the identity. -/
theorem constrain_eq {c : Constraints} {s : Size} (h : c.Fits s) : c.constrain s = s := by
  rw [constrain, MaxLen.clamp_eq h.1 h.2.1, MaxLen.clamp_eq h.2.2.1 h.2.2.2]

/-- A second pass through the same constraints leaves the size unchanged. -/
@[simp] theorem constrain_idem (c : Constraints) (s : Size) :
    c.constrain (c.constrain s) = c.constrain s := constrain_eq (constrain_fits _ _)

/-- Projection onto a tight proposal ignores the preferred size. -/
@[simp] theorem constrain_tight (s preferred : Size) :
    (tight s).constrain preferred = ⟨max 0 s.w, max 0 s.h⟩ := by
  simp only [tight, constrain, MaxLen.clamp, MaxLen.cap, GSize.mk.injEq]
  coord_omega Len

/-- Projection is componentwise monotone. -/
theorem constrain_mono (c : Constraints) {s t : Size} (hw : s.w ≤ t.w) (hh : s.h ≤ t.h) :
    (c.constrain s).w ≤ (c.constrain t).w ∧ (c.constrain s).h ≤ (c.constrain t).h :=
  ⟨MaxLen.clamp_mono _ _ hw, MaxLen.clamp_mono _ _ hh⟩

end Constraints
end LeanGtk
