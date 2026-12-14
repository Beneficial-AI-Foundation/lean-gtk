import LeanGtk.Anim.Curve
import LeanGtk.Core.Geom
import LeanGtk.Core.Color

/-! # Animatable values (Plan.md §4.8 A-1–A-3, §5.6, §6.3)

Signed spring positions and bounded curves use the same unit, 1/65536.
Geometry can overshoot and retains raw corners, even on empty rectangles.
Opacity and premultiplied RGBA saturate progress at the endpoints. Applying
one weight to all channels preserves channel ≤ alpha without a color-space
conversion. No component rounds before the final fixed-point division.
-/

namespace LeanGtk
open Anim

/-- Sample a signed position. Declare each scalar used to check the
non-overshooting interval. Use `interpolate` for a bounded easing curve. -/
class Animatable (α : Type) where
  sample : α → α → Int → α
  components : List (α → Int)

/-- A single scalar stays in its inclusive range, in either direction. -/
def Animatable.Between {α : Type} (f : α → Int) (a b x : α) : Prop :=
  min (f a) (f b) ≤ f x ∧ f x ≤ max (f a) (f b)

instance {α : Type} (f : α → Int) (a b x : α) : Decidable (Animatable.Between f a b x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Exact endpoints, stationary values even during spring overshoot, and
coordinate bounds throughout the normalized interval. -/
class LawfulAnimatable (α : Type) [Animatable α] : Prop where
  sample_zero (a b : α) : Animatable.sample a b 0 = a
  sample_one (a b : α) : Animatable.sample a b 65536 = b
  sample_self (a : α) (p : Int) : Animatable.sample a a p = a
  bounds (a b : α) (t : Progress) (f : α → Int) (hf : f ∈ Animatable.components) :
    Animatable.Between f a b (Animatable.sample a b t.units)

namespace Animatable
variable {α : Type}

/-- Interpolate with a normalized curve or time ratio. -/
def interpolate [Animatable α] (a b : α) (t : Progress) : α := sample a b t.units

/-- For an unchecked sampler, enforce the endpoints and preserve a stationary
source. Reject a candidate outside any declared interval as a whole so that
dependent components stay consistent. Exterior samples saturate. -/
@[instance_reducible] def clamped [DecidableEq α] (d : Animatable α) : Animatable α where
  components := d.components
  sample a b p :=
    if p ≤ 0 || a == b then a
    else if 65536 ≤ p then b
    else
      let x := d.sample a b p
      if d.components.all (fun f => decide (Between f a b x)) then x else a

/-- The wrapper discharges the laws without trusting the supplied sampler. -/
instance lawful_clamped [DecidableEq α] (d : Animatable α) :
    @LawfulAnimatable α d.clamped := by
  refine @LawfulAnimatable.mk α d.clamped ?_ ?_ ?_ ?_
  · intros; simp [sample]
  · intros; simp [sample]
  · intros; simp [sample]
  · intro a b t f hf
    change f ∈ d.components at hf
    simp only [sample]
    split
    · exact ⟨Int.min_le_left ..,Int.le_max_left ..⟩
    split
    · exact ⟨Int.min_le_right ..,Int.le_max_right ..⟩
    split
    · next h => exact of_decide_eq_true (List.all_eq_true.mp h f hf)
    · exact ⟨Int.min_le_left ..,Int.le_max_left ..⟩

section
variable [Animatable α] [LawfulAnimatable α]

/-- Exact first frame for every lawful value type. -/
@[simp] theorem interpolate_zero (a b : α) : interpolate a b .zero = a :=
  LawfulAnimatable.sample_zero a b

/-- Exact final frame for every lawful value type. -/
@[simp] theorem interpolate_one (a b : α) : interpolate a b .one = b :=
  LawfulAnimatable.sample_one a b

/-- Unchanged properties do not move. -/
@[simp] theorem interpolate_self (a : α) (t : Progress) : interpolate a a t = a :=
  LawfulAnimatable.sample_self a _

/-- A-1 for any declared component of a lawful instance. -/
theorem interpolate_bounds (a b : α) (t : Progress) (f : α → Int) (hf : f ∈ components) :
    Between f a b (interpolate a b t) := LawfulAnimatable.bounds a b t f hf

/-- Signed samples also obey the bounds whenever the spring is inside the interval. -/
theorem sample_bounds (a b : α) (p : Int) (lo : 0 ≤ p) (hi : p ≤ 65536)
    (f : α → Int) (hf : f ∈ components) : Between f a b (sample a b p) := by
  have h := interpolate_bounds a b ⟨p.toNat,by omega⟩ f hf
  simpa [interpolate,Int.toNat_of_nonneg lo] using h

/-- Wrapping a lawful instance preserves all of its bounded samples. -/
theorem clamped_interpolate [DecidableEq α] (a b : α) (t : Progress) :
    @interpolate α (clamped inferInstance) a b t = interpolate a b t := by
  have inside : components.all (fun f => decide (Between f a b (interpolate a b t))) = true :=
    List.all_eq_true.mpr fun f hf => decide_eq_true (interpolate_bounds a b t f hf)
  change (if (t.units : Int) ≤ 0 || a == b then a else
      if 65536 ≤ (t.units : Int) then b else
        if components.all (fun f => decide (Between f a b (interpolate a b t))) then
          interpolate a b t else a) = _
  rw [inside]
  simp only [ite_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  have ht := t.bound
  split
  · next h =>
      rcases h with h | rfl
      · have hz : t = .zero := by cases t; simp [Progress.zero] at *; omega
        simp [hz]
      · simp
  split
  · have he : t = .one := by cases t; simp [Progress.one] at *; omega
    simp [he]
  · rfl
end

end Animatable

namespace Anim

/-- Extend the signed lerp without clipping a spring's displacement. -/
def extrapolate (a b p : Int) : Int := a + ((b-a)*p + 32768) / 65536

/-- Agreement with the easing implementation, including negative ties. -/
@[simp] theorem extrapolate_progress (a b : Int) (t : Progress) :
    extrapolate a b t.units = lerp a b t := rfl

@[simp] private theorem extrapolate_zero (a b : Int) : extrapolate a b 0 = a :=
  lerp_zero a b

@[simp] private theorem extrapolate_one (a b : Int) : extrapolate a b 65536 = b :=
  lerp_one a b

@[simp] private theorem extrapolate_self (a p : Int) : extrapolate a a p = a := by
  simp [extrapolate]

/-- Progress for channels that cannot represent overshoot. -/
def saturate (p : Int) : Progress := .ofUnits p.toNat

/-- Bounded progress does not change under saturation. -/
@[simp] theorem saturate_progress (t : Progress) : saturate t.units = t := by
  simp [saturate,Progress.ofUnits,Nat.min_eq_left t.bound]

/-- Any spring undershoot selects the source color and opacity. -/
theorem saturate_start {p : Int} (h : p ≤ 0) : saturate p = .zero := by
  simp [saturate,Progress.ofUnits,Progress.zero,Int.toNat_eq_zero.mpr h]

/-- Any spring overshoot selects the target color and opacity. -/
theorem saturate_end {p : Int} (h : 65536 ≤ p) : saturate p = .one := by
  simp [saturate,Progress.ofUnits,Progress.one,Nat.min_eq_right (show 65536 ≤ p.toNat by omega)]

/-- Reading a byte after interpolation cannot wrap or underflow. -/
def channel (a b : UInt8) (t : Progress) : UInt8 :=
  (lerp a.toNat b.toNat t).toNat.toUInt8

/-- Exact signed value of the interpolated channel. -/
@[simp] theorem channel_value (a b : UInt8) (t : Progress) :
    ((channel a b t).toNat : Int) = lerp a.toNat b.toNat t := by
  have := lerp_bounds a.toNat b.toNat t
  have := a.toNat_lt
  have := b.toNat_lt
  simp only [channel,Nat.toUInt8,UInt8.toNat_ofNat']
  omega

private theorem weighted (a b : Int) (t : Progress) :
    lerp a b t = (a * (65536 - (t.units : Int)) + b * t.units + 32768) / 65536 := by
  rw [lerp,Int.sub_mul,Int.mul_sub]
  omega

/-- Interpolating both ends of an inequality with the same weight preserves it. -/
theorem lerp_mono {a b c d : Int} (ha : a ≤ c) (hb : b ≤ d) (t : Progress) :
    lerp a b t ≤ lerp c d t := by
  have := t.bound
  have := Int.mul_le_mul_of_nonneg_right ha (show 0 ≤ 65536 - (t.units : Int) by omega)
  have := Int.mul_le_mul_of_nonneg_right hb (show 0 ≤ (t.units : Int) by omega)
  rw [weighted,weighted]
  omega

private theorem channel_mono {a b c d : UInt8} (ha : a.toNat ≤ c.toNat)
    (hb : b.toNat ≤ d.toNat) (t : Progress) : (channel a b t).toNat ≤ (channel c d t).toNat := by
  rw [← Int.ofNat_le,channel_value,channel_value]
  exact lerp_mono (by omega) (by omega) t

/-- Interpolate stored premultiplied channels directly. -/
def color (a b : Rgba) (t : Progress) : Rgba :=
  ⟨channel a.r b.r t,channel a.g b.g t,channel a.b b.b t,channel a.a b.a t,
    channel_mono a.r_le b.r_le t,channel_mono a.g_le b.g_le t,channel_mono a.b_le b.b_le t⟩

end Anim

open Animatable

instance : Animatable Len where
  sample a b p := ⟨extrapolate a.units b.units p⟩
  components := [Len.units]

instance : LawfulAnimatable Len where
  sample_zero a b := by simp [sample]
  sample_one a b := by simp [sample]
  sample_self a p := by simp [sample]
  bounds a b t f hf := by
    simp [components] at hf
    subst f
    exact lerp_bounds a.units b.units t

instance : Animatable Point where
  sample a b p := ⟨sample a.x b.x p,sample a.y b.y p⟩
  components := [fun v => v.x.units,fun v => v.y.units]

instance : LawfulAnimatable Point where
  sample_zero a b := by simp [sample]
  sample_one a b := by simp [sample]
  sample_self a p := by simp [sample]
  bounds a b t f hf := by
    simp [components] at hf
    rcases hf with rfl | rfl <;> exact lerp_bounds _ _ t

instance : Animatable Size where
  sample a b p := ⟨sample a.w b.w p,sample a.h b.h p⟩
  components := [fun v => v.w.units,fun v => v.h.units]

instance : LawfulAnimatable Size where
  sample_zero a b := by simp [sample]
  sample_one a b := by simp [sample]
  sample_self a p := by simp [sample]
  bounds a b t f hf := by
    simp [components] at hf
    rcases hf with rfl | rfl <;> exact lerp_bounds _ _ t

instance : Animatable Rect where
  sample a b p :=
    ⟨sample a.x0 b.x0 p,sample a.y0 b.y0 p,sample a.x1 b.x1 p,sample a.y1 b.y1 p⟩
  components := [fun v => v.x0.units,fun v => v.y0.units,fun v => v.x1.units,fun v => v.y1.units]

instance : LawfulAnimatable Rect where
  sample_zero a b := by simp [sample]
  sample_one a b := by simp [sample]
  sample_self a p := by simp [sample]
  bounds a b t f hf := by
    simp [components] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> exact lerp_bounds _ _ t

/-- The byte representation used by node opacity and opacity groups. -/
instance : Animatable UInt8 where
  sample a b p := channel a b (saturate p)
  components := [fun c => c.toNat]

@[simp] private theorem channel_zero (a b : UInt8) : channel a b .zero = a := by
  apply UInt8.toNat_inj.mp
  have h := channel_value a b .zero
  rw [lerp_zero] at h
  omega

@[simp] private theorem channel_one (a b : UInt8) : channel a b .one = b := by
  apply UInt8.toNat_inj.mp
  have h := channel_value a b .one
  rw [lerp_one] at h
  omega

@[simp] private theorem channel_self (a : UInt8) (t : Progress) : channel a a t = a := by
  apply UInt8.toNat_inj.mp
  have h := channel_value a a t
  rw [lerp_self] at h
  omega

instance : LawfulAnimatable UInt8 where
  sample_zero a b := channel_zero a b
  sample_one a b := channel_one a b
  sample_self a p := channel_self a _
  bounds a b t f hf := by
    simp [components] at hf
    subst f
    simp only [Between,sample,saturate_progress,channel_value]
    exact lerp_bounds _ _ _

instance : Animatable Rgba where
  sample a b p := color a b (saturate p)
  components := [fun c => c.r.toNat,fun c => c.g.toNat,fun c => c.b.toNat,fun c => c.a.toNat]

instance : LawfulAnimatable Rgba where
  sample_zero a b := by
    change color a b .zero = a
    simp [color]
  sample_one a b := by
    change color a b .one = b
    simp [color]
  sample_self a p := by simp [sample,color]
  bounds a b t f hf := by
    simp [components] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      simp only [Between,sample,saturate_progress,color,channel_value] <;>
      exact lerp_bounds _ _ _

end LeanGtk
