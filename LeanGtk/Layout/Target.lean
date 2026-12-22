import LeanGtk.Layout.Frame
import LeanGtk.Layout.Lawful

/-!
# Minimum interactive target (Plan.md §4.5 L-9)

The outer frame is the interactive area. Its visual child may be smaller. The
ordinary layout protocol always honors the parent. Use `Target.place` for a
fallible placement or `Target.check` to audit an already measured target.
-/

namespace LeanGtk

/-- Each axis of a minimum target is 24 logical pixels. -/
def Target.minimum : Len := 24

/-- Wrap a visual child in a target-sized frame. Keep its original alignment
relative to the leading edge, including under right-to-left layout. -/
def LayoutNode.minimumTarget (child : LayoutNode) (alignment : Alignment := .center) :
    LayoutNode :=
  child.frame (minWidth := Target.minimum) (minHeight := Target.minimum) (alignment := alignment)

namespace Target

/-- Both parent maxima allow a minimum target. -/
def Admits (c : Constraints) : Prop := c.maxW.admits minimum ∧ c.maxH.admits minimum

instance (c : Constraints) : Decidable (Admits c) := by unfold Admits; infer_instance

/-- The outer logical box supplies the required hit area. -/
def Meets (s : Size) : Prop := minimum ≤ s.w ∧ minimum ≤ s.h

instance (s : Size) : Decidable (Meets s) := by unfold Meets; infer_instance

/-- The parent has no solution meeting both size laws. -/
def incompatible : Error := .invalidArgument "parent cannot fit a 24 × 24 logical pixel target"

/-- An externally supplied measurement does not fit the original proposal. -/
def outside : Error := .invalidArgument "target size violates parent constraints"

/-- An externally supplied hit box undershoots the minimum on at least one axis. -/
def undersized : Error := .invalidArgument "target smaller than 24 × 24 logical pixels"

private def checkBox (c : Constraints) (b : Box) : Result Unit :=
  if c.Fits b.size then
    if Meets b.size then .ok () else .error undersized
  else .error outside

/-- Validate an existing target without rerunning layout. -/
def check (c : Constraints) (b : Box) : Result Unit :=
  if Admits c then checkBox c b else .error incompatible

/-- Reject an incompatible proposal before measuring. Retain the complete original
layout result on success, including child positions and overflow diagnostics. -/
def place (child : LayoutNode) (e : LayoutEnv) (c : Constraints)
    (alignment : Alignment := .center) : Result LayoutPass :=
  if Admits c then
    let pass := layoutPass (child.minimumTarget alignment) e c
    match checkBox c pass.box with
    | .ok () => .ok pass
    | .error err => .error err
  else .error incompatible

/-- A fitting, compliant size witnesses compatibility of both maxima. -/
theorem admits_of_fits {c : Constraints} {s : Size} (fit : c.Fits s) (ok : Meets s) :
    Admits c :=
  ⟨MaxLen.admits_mono ok.1 fit.2.1,MaxLen.admits_mono ok.2 fit.2.2.2⟩

/-- A target that passes the audit meets both independent requirements. -/
theorem check_iff (c : Constraints) (b : Box) :
    check c b = .ok () ↔ c.Fits b.size ∧ Meets b.size := by
  unfold check checkBox
  split
  · split <;> simp_all
  · next h =>
      exact ⟨by intro he; contradiction, fun ⟨hf,hm⟩ => (h (admits_of_fits hf hm)).elim⟩

private def policy (alignment : Alignment) (rtl : Bool) : Frame :=
  {minWidth := minimum,minHeight := minimum,alignment,rtl}

private theorem limits_meet (a : Alignment) (rtl : Bool) (c : Constraints) (h : Admits c)
    (s : Size) : Meets (((policy a rtl).limits c).constrain s) := by
  have hx := (((policy a rtl).limits c).constrain_fits s).1
  have hy := (((policy a rtl).limits c).constrain_fits s).2.2.1
  change c.maxW.clamp c.minW minimum ≤ _ at hx
  change c.maxH.clamp c.minH minimum ≤ _ at hy
  have aux (hi : MaxLen) (lo : Len) (hh : hi.admits minimum) :
      minimum ≤ hi.clamp lo minimum := by
    cases hi <;> simp only [MaxLen.admits,MaxLen.clamp,MaxLen.cap] at * <;> coord_omega Len
  have hw := aux c.maxW c.minW h.1
  have hh := aux c.maxH c.minH h.2
  unfold Meets
  coord_omega Len

private theorem finish_meets (a : Alignment) (rtl : Bool) (c : Constraints) (h : Admits c)
    (xs : Array Intrinsics) (bs : Array Box) :
    Meets (((Layout.layout (policy a rtl) xs c).finish bs).size) := by
  let v := (bs[0]?.getD ({ size := ⟨0,0⟩ } : Box)).size
  let inner := ((policy a rtl).limits c).constrain v
  change Meets (c.constrain (c.constrain inner))
  rw [Constraints.constrain_idem]
  have hi : c.Fits inner := by
    have hf := ((policy a rtl).limits c).constrain_fits v
    have hw := MaxLen.clamp_fits _ _ minimum c.wValid
    have hh := MaxLen.clamp_fits _ _ minimum c.hValid
    change c.maxW.clamp c.minW minimum ≤ inner.w ∧ c.maxW.admits inner.w ∧
      c.maxH.clamp c.minH minimum ≤ inner.h ∧ c.maxH.admits inner.h at hf
    exact ⟨Int.le_trans hw.1 hf.1,hf.2.1,Int.le_trans hh.1 hf.2.2.1,hf.2.2.2⟩
  rw [Constraints.constrain_eq hi]
  exact limits_meet a rtl c h v

/-- The actual driver returns a target-sized outer frame whenever the parent permits it. -/
theorem layout_meets (child : LayoutNode) (e : LayoutEnv) (c : Constraints)
    (a : Alignment) (h : Admits c) :
    Meets (layout (child.minimumTarget a) e c).size := by
  unfold layout layoutPass LayoutNode.minimumTarget LayoutNode.frame LayoutNode.dynamic
  rw [LayoutNode.prepare]
  exact finish_meets a e.rtl c h _ _

/-- Successful admission implies successful placement of the exact measured tree. -/
theorem place_admitted (child : LayoutNode) (e : LayoutEnv) (c : Constraints)
    (a : Alignment) (h : Admits c) :
    place child e c a = .ok (layoutPass (child.minimumTarget a) e c) := by
  have hf : c.Fits (layout (child.minimumTarget a) e c).size := by
    cases layout_valid (child.minimumTarget a) e c with
    | intro fit _ _ _ => exact fit
  have hm := layout_meets child e c a h
  unfold layout at hf hm
  simp [place,h,checkBox,hf,hm]

/-- Ancestor stacks can reserve an adequate target before measuring a child. -/
theorem intrinsic_meets (child : LayoutNode) (e : LayoutEnv) (a : Alignment) :
    let summary := (child.minimumTarget a).intrinsic e
    Meets summary.minimum ∧ Meets summary.natural := by
  unfold LayoutNode.intrinsic LayoutNode.minimumTarget LayoutNode.frame LayoutNode.dynamic
  rw [LayoutNode.prepare]
  have h : Admits .unbounded := ⟨trivial,trivial⟩
  let x := child.intrinsic e
  exact ⟨limits_meet a e.rtl _ h x.minimum,limits_meet a e.rtl _ h x.natural⟩

/-- Distinguish an impossible parent from a measurement that violates an
otherwise feasible proposal or falls below the target minimum. -/
theorem check_errors (c : Constraints) (b : Box) :
    (¬Admits c → check c b = .error incompatible) ∧
    (Admits c → ¬c.Fits b.size → check c b = .error outside) ∧
    (Admits c → c.Fits b.size → ¬Meets b.size → check c b = .error undersized) := by
  simp only [check,checkBox]
  exact ⟨fun h => by simp [h], fun h hf => by simp [h,hf], fun h hf hm => by simp [h,hf,hm]⟩

end Target
end LeanGtk
