import LeanGtk.Graphics.Bounds

/-!
# What a drawing leaves alone (Plan.md §4.3 R-2, §4.6 H-8)

`DisplayList.spares` says of a drawing that it paints nothing in an area. Every single command is looked at,
unlike `DisplayList.misses`, which takes one box around all of them. So two drawings on both sides of the area do not count as one that lies between them. A transform that moves
or stretches a drawing also moves its clips. The answer may be no without need, but never yes without ground.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.DisplayList

open Raster

/-- The device box around a local rectangle under a map that has an inverse. -/
def mapBox (t : Aff) (r : IRect) : IRect :=
  let lo (k : Rat) (a b : Int) : Rat := min (k * a) (k * b)
  let hi (k : Rat) (a b : Int) : Rat := max (k * a) (k * b)
  ⟨(lo t.a r.x0 r.x1 + lo t.c r.y0 r.y1 + t.e).floor,(lo t.b r.x0 r.x1 + lo t.d r.y0 r.y1 + t.f).floor,
   (hi t.a r.x0 r.x1 + hi t.c r.y0 r.y1 + t.e).ceil,(hi t.b r.x0 r.x1 + hi t.d r.y0 r.y1 + t.f).ceil⟩

/-- What a clip under this map leaves of a device area. -/
def narrow (t : Aff) (c : Clip) (r : IRect) : IRect :=
  if t = Aff.id then r ∩ c.bounds else if t.det = 0 then r else r ∩ mapBox t c.bounds

/-- A bound that is not known may lie anywhere. -/
def apart (r : IRect) : Option IRect → Bool
  | none => decide r.IsEmpty
  | some b => decide (r ∩ b).IsEmpty

mutual
/-- This drawing paints nothing in the device area `r`. -/
def spares (t : Aff) (r : IRect) (d : DisplayList) : Bool :=
  match d with
  | .clip c child => let rest := narrow t c r; decide rest.IsEmpty || spares t rest child
  | .transform m child => decide (m.det = 0) || spares (m * t) r child
  | .opacityGroup a child => a == 0 || spares t r child
  | .container cs => sparesAll t r cs
  | d => apart r (Bounds.atMap t d)
termination_by structural d

/-- None of these drawings paints anything in the area. -/
def sparesAll (t : Aff) (r : IRect) (cs : List DisplayList) : Bool :=
  match cs with
  | [] => true
  | d :: ds => spares t r d && sparesAll t r ds
termination_by structural cs
end

private theorem between {k q : Rat} {a b : Int} (low : (a : Rat) ≤ q) (high : q ≤ b) :
    min (k * a) (k * b) ≤ k * q ∧ k * q ≤ max (k * a) (k * b) := by
  rcases Rat.le_total (a := 0) (b := k) with pos | neg
  · have h₁ := Rat.mul_le_mul_of_nonneg_left low pos
    have h₂ := Rat.mul_le_mul_of_nonneg_left high pos
    grind
  · have pos : 0 ≤ -k := by grind
    have h₁ := Rat.mul_le_mul_of_nonneg_left low pos
    have h₂ := Rat.mul_le_mul_of_nonneg_left high pos
    grind

private theorem cell {q : Rat} {a b : Int} (low : a ≤ q.floor) (high : q.floor < b) : (a : Rat) ≤ q ∧ q ≤ b := by
  refine ⟨Rat.le_floor_iff.mp low,?_⟩
  have := Rat.lt_floor_add_one q
  have : ((q.floor + 1 : Int) : Rat) ≤ b := Rat.intCast_le_intCast.mpr high
  grind

private theorem edge {lo hi : Rat} {n : Int} (low : lo ≤ (n : Rat) + 1 / 2) (high : (n : Rat) + 1 / 2 ≤ hi) :
    lo.floor ≤ n ∧ n < hi.ceil := by
  constructor
  · have h := Rat.floor_le lo
    have : (lo.floor : Rat) < ((n + 1 : Int) : Rat) := by grind
    have := Rat.intCast_lt_intCast.mp this
    omega
  · have h : hi ≤ _ := Rat.le_ceil
    have : (n : Rat) < (hi.ceil : Rat) := by grind
    exact Rat.intCast_lt_intCast.mp this

/-- A pixel whose local place is in the rectangle is in the box. -/
theorem mapBox_sound (t : Aff) (det : t.det ≠ 0) (r : IRect) (p : Px)
    (h : r.contains ⟨(localPoint t p).x.floor,(localPoint t p).y.floor⟩) : (mapBox t r).contains ⟨p.1,p.2⟩ := by
  have back : t.apply (localPoint t p) = Gradient.pixelCentre p.1 p.2 := Aff.apply_inv_apply t det _
  generalize localPoint t p = q at h back
  simp only [Aff.apply,Gradient.pixelCentre,Pt.mk.injEq] at back
  simp only [GRect.contains] at h
  obtain ⟨x0,x1,y0,y1⟩ := h
  have x := cell x0 x1
  have y := cell y0 y1
  have a := between (k := t.a) x.1 x.2
  have b := between (k := t.b) x.1 x.2
  have c := between (k := t.c) y.1 y.2
  have d := between (k := t.d) y.1 y.2
  have h₁ := edge (n := p.1) (lo := min (t.a * r.x0) (t.a * r.x1) + min (t.c * r.y0) (t.c * r.y1) + t.e)
    (hi := max (t.a * r.x0) (t.a * r.x1) + max (t.c * r.y0) (t.c * r.y1) + t.e) (by grind) (by grind)
  have h₂ := edge (n := p.2) (lo := min (t.b * r.x0) (t.b * r.x1) + min (t.d * r.y0) (t.d * r.y1) + t.f)
    (hi := max (t.b * r.x0) (t.b * r.x1) + max (t.d * r.y0) (t.d * r.y1) + t.f) (by grind) (by grind)
  exact ⟨h₁.1,h₁.2,h₂.1,h₂.2⟩

private theorem centre (p : Px) : (localPoint Aff.id p).x.floor = p.1 ∧ (localPoint Aff.id p).y.floor = p.2 := by
  have same : localPoint Aff.id p = Gradient.pixelCentre p.1 p.2 := by
    have h := Aff.apply_inv_apply Aff.id (by change (Aff.translate 0 0).det ≠ 0; rw [Aff.det_translate]; decide) (Gradient.pixelCentre p.1 p.2)
    rwa [Aff.apply_id] at h
  rw [same]
  exact ⟨roundHalf_intCast _,roundHalf_intCast _⟩

private theorem narrow_sound (t : Aff) (c : Clip) (r : IRect) (p : Px) (k : UInt8) (inside : r.contains ⟨p.1,p.2⟩)
    (shown : clipByte t p k c ≠ 0) : (narrow t c r).contains ⟨p.1,p.2⟩ := by
  have here : c.bounds.contains ⟨(localPoint t p).x.floor,(localPoint t p).y.floor⟩ := by
    refine Decidable.byContradiction fun no => shown ?_
    rw [clipByte,Clip.cov_eq_zero_of_not_contains no]
    simp [Rgba.premulChan,div255]
  unfold narrow
  split
  · next eq =>
    subst eq
    rw [(centre p).1,(centre p).2] at here
    exact (GRect.contains_inter ..).mpr ⟨inside,here⟩
  · split
    · exact inside
    · next det => exact (GRect.contains_inter ..).mpr ⟨inside,mapBox_sound t det _ p here⟩

private theorem apart_sound {r : IRect} {b : Option IRect} {p : Px} (ok : apart r b = true) (inside : r.contains ⟨p.1,p.2⟩) :
    ¬Bounds.contains b p := by
  cases b with
  | none => exact absurd inside ((GRect.isEmpty_iff r).mp (of_decide_eq_true ok) _)
  | some b =>
    exact fun there => (GRect.isEmpty_iff (r ∩ b)).mp (of_decide_eq_true ok) _ ((GRect.contains_inter ..).mpr ⟨inside,there⟩)

private theorem clear_over (k : UInt8) (c : Rgba) : over₈ (Rgba.transparent.modulate k) c = c :=
  over₈_transparent _ _ (by simp [Rgba.modulate,Rgba.transparent,Rgba.premulChan,div255])

/-- A drawing that spares an area leaves its pixels alone, under every map and every clip around it. -/
theorem spares_sound (d : DisplayList) (p : Px) (t : Aff) (r : IRect) (k : UInt8) (dst : Rgba)
    (ok : spares t r d = true) (inside : r.contains ⟨p.1,p.2⟩) : eval {} t p k dst d = dst := by
  induction d using DisplayList.rec (motive_2 := fun ds =>
    ∀ (t : Aff) (r : IRect) (k : UInt8) (dst : Rgba), sparesAll t r ds = true → r.contains ⟨p.1,p.2⟩ →
      evalChildren {} t p k dst ds = dst) generalizing t r k dst with
  | clip c child ih =>
    simp only [eval]
    split
    · rfl
    · rename_i shown
      have here := narrow_sound t c r p k inside shown
      simp only [spares,Bool.or_eq_true,decide_eq_true_eq] at ok
      rcases ok with none | ok
      · exact absurd here ((GRect.isEmpty_iff _).mp none _)
      · exact ih t _ _ dst ok here
  | transform m child ih =>
    simp only [eval]
    split
    · rfl
    · rename_i det
      simp only [spares,Bool.or_eq_true,decide_eq_true_eq,det,false_or] at ok
      exact ih _ r k dst ok inside
  | opacityGroup a child ih =>
    simp only [eval]
    simp only [spares,Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with rfl | ok
    · rw [Rgba.modulate_zero,clear_over]
    · rw [ih t r 255 Rgba.transparent ok inside]
      apply over₈_transparent
      simp [Rgba.modulate,Rgba.transparent,Rgba.premulChan,div255]
  | container cs ih => exact ih t r k dst (by simpa only [spares] using ok) inside
  | nil => rfl
  | cons d ds one rest =>
    rename_i t r k dst ok inside
    simp only [sparesAll,Bool.and_eq_true] at ok
    rw [evalChildren,one t r k dst ok.1 inside,rest t r k dst ok.2 inside]
  | _ => exact Bounds.atMap_sound _ p t k dst (apart_sound (by simpa only [spares] using ok) inside)

/-- A pixel of the area keeps its colour. -/
theorem spares_pixel {d : DisplayList} {p : Px} {r : IRect} (ok : spares Aff.id r d = true) (inside : r.contains ⟨p.1,p.2⟩)
    (dst : Rgba) : ⟦d⟧ p dst = dst := spares_sound d p Aff.id r 255 dst ok inside

end LeanGtk.DisplayList
