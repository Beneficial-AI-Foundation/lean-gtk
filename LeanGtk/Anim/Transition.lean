import LeanGtk.Anim.Transaction
import LeanGtk.Core.Affine
import LeanGtk.Core.Scale

/-! # Insertion and removal effects (Plan.md §4.8 A-8, §5.2, §5.6)

Use one pose for a whole subtree. Coordinates are absolute logical pixels.
Scale about the resting frame's centre, then translate by multiples of the
original width and height. Keep the affine map exact until the logical
layout or device-paint boundary. Opacity belongs to the group root only.
-/

namespace LeanGtk

/-- A finite transition. Positive horizontal distances point toward the
trailing edge. Insertion and removal may travel toward different edges. -/
structure Transition where
  private mk ::
  /-- Where the view comes from, in widths of the view. Positive is the trailing side. -/
  enterX : Int := 0
  /-- Where the view goes to when it is removed, in widths of the view. -/
  exitX : Int := 0
  /-- Vertical distance for both, in heights of the view. Positive is below. -/
  y : Int := 0
  /-- Scale at the far end, about the middle of the view. 1 keeps the size. -/
  factor : Rat := 1
  /-- Whether the view also fades in and out. -/
  fade : Bool := false
  deriving DecidableEq, Repr

namespace Transition
open Anim

/-- A transition's direction of playback. -/
inductive Phase where
  /-- The view appears. -/
  | insertion
  /-- The view disappears. -/
  | removal
  deriving DecidableEq, Repr

/-- Horizontal sides are semantic, independent of the current locale. -/
inductive Edge where
  /-- The side where lines start. -/
  | leading
  /-- The side where lines end. -/
  | trailing
  /-- The upper edge. -/
  | top
  /-- The lower edge. -/
  | bottom
  deriving DecidableEq, Repr

/-- Keep the resting appearance. -/
def identity : Transition := {}

/-- Fade the group between its resting opacity and clear. -/
def opacity : Transition := {fade := true}

/-- Enter and leave at the same edge, one whole extent away. -/
def move (edge : Edge := .leading) : Transition :=
  match edge with
  | .leading => {enterX := -1,exitX := -1}
  | .trailing => {enterX := 1,exitX := 1}
  | .top => {y := -1}
  | .bottom => {y := 1}

/-- Insert from leading and remove toward trailing. -/
def slide : Transition := {enterX := -1,exitX := 1}

/-- Centre scale at the inactive endpoint. Negative factors collapse to
zero. Values above one start or finish larger than the resting frame. -/
def scale (factor : Rat := 0) : Transition := {factor := max 0 factor}

/-- Compose simultaneous effects. Displacements add, scales multiply and
two opacity transitions still fade the group only once. -/
def combined (a b : Transition) : Transition :=
  { enterX := a.enterX + b.enterX, exitX := a.exitX + b.exitX, y := a.y + b.y
    factor := a.factor * b.factor, fade := a.fade || b.fade }

/-- One presentation sample. Replace the group opacity with this byte.
The map applies once to the whole subtree, including text and icons. -/
structure Pose where
  /-- Map from the resting place to the current one, in logical pixels. -/
  transform : Aff
  /-- Opacity of the whole group: 0 is invisible, 255 opaque. -/
  opacity : UInt8
  deriving DecidableEq, Repr

/-- Use on an absolute device-space display list. Conjugating by uniform
device scaling leaves the linear part unchanged. Skip painting when the
scale collapses to zero, since that map is singular. -/
def Pose.deviceMap (s : Pose) (device : Scale) : Aff :=
  {s.transform with e := device.factor * s.transform.e, f := device.factor * s.transform.f}

/-- Map a logical point and round it once to the Len grid. -/
def Pose.point (s : Pose) (p : Point) : Point :=
  let q := s.transform.apply (.ofLen p.x p.y)
  ⟨.ofRat q.x,.ofRat q.y⟩

/-- Transform two corners, including those of descendant clip rectangles. -/
def Pose.rect (s : Pose) (r : Rect) : Rect :=
  let a := s.point r.origin
  let b := s.point ⟨r.x1,r.y1⟩
  ⟨a.x,a.y,b.x,b.y⟩

/-- Transform a descendant's geometry without applying group opacity again. -/
def Pose.descendant (s : Pose) (a : Attributes) : Attributes :=
  {a with frame := s.rect a.frame, textOrigin := s.point a.textOrigin}

/-- Present the root of the transitioning group. -/
def Pose.root (s : Pose) (a : Attributes) : Attributes :=
  {s.descendant a with opacity := s.opacity}

/-- Fraction of the way from resting to inactive. Spring overshoot and
undershoot clamp to the endpoints before either geometry or opacity changes. -/
def away (phase : Phase) (progress : Int) : Progress :=
  let t := saturate progress
  match phase with
  | .insertion => .ofUnits (65536 - t.units)
  | .removal => t

/-- One affine map and alpha at signed 1/65536 progress. The unrounded
centre is shared by the frame, text origin and all descendant visuals. -/
def pose (t : Transition) (phase : Phase) (a : Attributes) (progress : Int)
    (rtl : Bool := false) : Pose :=
  let u := away phase progress
  if u.units == 0 then ⟨.id,a.opacity⟩ else
  let r := a.frame
  let x := if phase == .insertion then t.enterX else t.exitX
  let dx := (if rtl then -x else x) * r.width
  let dy := t.y * r.height
  let p : Rat := (u.units : Rat) / 65536
  let k := 1 + (t.factor - 1) * p
  let shift := fun (lo hi d : Len) => (lo.toRat + hi.toRat) * (1-k) / 2 + d.toRat * p
  ⟨⟨k,0,0,k,shift r.x0 r.x1 dx,shift r.y0 r.y1 dy⟩,
    if t.fade then Animatable.interpolate a.opacity 0 u else a.opacity⟩

/-- Sample the root geometry and opacity without changing either colour. -/
def sample (t : Transition) (phase : Phase) (a : Attributes) (progress : Int)
    (rtl : Bool := false) : Attributes :=
  (t.pose phase a progress rtl).root a

/-- Project endpoints onto the same channels used by matched transactions.
For paint-time scaling use pose at the shared progress to preserve the
unrounded transform between endpoints. -/
def transaction (t : Transition) (phase : Phase) (a : Attributes)
    (request : Option Animation) (reduceMotion : Bool) (rtl : Bool := false) : Transaction :=
  ⟨t.sample phase a 0 rtl,t.sample phase a 65536 rtl,request,reduceMotion⟩

private theorem rest (a : Attributes) :
    Pose.root ⟨.id,a.opacity⟩ a = a := by
  simp [Pose.root,Pose.descendant,Pose.rect,Pose.point,Aff.apply_id,Pt.ofLen,
    Len.ofRat_toRat,GRect.origin]

/-- Insertions end at the exact supplied attributes even after overshoot. -/
theorem inserted (t : Transition) (a : Attributes) (rtl : Bool) {p : Int}
    (h : 65536 ≤ p) : t.sample .insertion a p rtl = a := by
  simp [sample,pose,away,saturate_end h,Progress.ofUnits,Progress.one,rest]

/-- Removals start at rest even for negative progress. -/
theorem removing (t : Transition) (a : Attributes) (rtl : Bool) {p : Int}
    (h : p ≤ 0) : t.sample .removal a p rtl = a := by
  simp [sample,pose,away,saturate_start h,Progress.zero,rest]

/-- Undershoot and overshoot cannot move the pose beyond its endpoints. -/
theorem pose_clamp (t : Transition) (phase : Phase) (a : Attributes) (p : Int) (rtl : Bool) :
    t.pose phase a p rtl = t.pose phase a (saturate p).units rtl := by
  cases phase <;> simp [pose,away]

/-- Even with composed fades or overshooting springs, group alpha never
exceeds the declared resting alpha. -/
theorem opacity_le (t : Transition) (phase : Phase) (a : Attributes) (p : Int) (rtl : Bool) :
    (t.sample phase a p rtl).opacity.toNat ≤ a.opacity.toNat := by
  simp only [sample,Pose.root,pose]
  split
  · exact Nat.le_refl _
  · simp only
    split
    · have h := (Animatable.interpolate_bounds a.opacity 0 (away phase p)
        (fun b => b.toNat) (by simp [Animatable.components])).2
      simpa using h
    · exact Nat.le_refl _

end Transition
end LeanGtk
