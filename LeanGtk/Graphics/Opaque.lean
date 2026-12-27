import LeanGtk.Graphics.Denote

/-!
# Exact opaque-region membership (Plan.md §4.3 R-5)

Source-over is monotone in every destination channel, including after rounding.
Consequently a command is independent of the background at a pixel exactly when it
paints the same result over transparent black and opaque white. This tests the two
extremes without enumerating colours or allocating an unbounded pixel grid.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.DisplayList

private def Below (a b : Rgba) : Prop :=
  a.r.toNat ≤ b.r.toNat ∧ a.g.toNat ≤ b.g.toNat ∧ a.b.toNat ≤ b.b.toNat ∧ a.a.toNat ≤ b.a.toNat

private theorem below_antisymm {a b : Rgba} (h : Below a b) (h' : Below b a) : a = b := by
  unfold Below at *
  apply Rgba.ext <;> apply UInt8.toNat_inj.mp <;> omega

private theorem over_channel_mono (s a x y : UInt8) (hs : s.toNat ≤ a.toNat)
    (h : x.toNat ≤ y.toNat) :
    (UInt8.ofNat (overChan s.toNat x.toNat a.toNat)).toNat ≤
    (UInt8.ofNat (overChan s.toNat y.toNat a.toNat)).toNat := by
  have hi (u : UInt8) : overChan s.toNat u.toNat a.toNat ≤ 255 :=
    Nat.le_trans (overChan_le_alpha hs (Nat.le_refl _))
      (overChan_alpha_le (Nat.le_of_lt_succ a.toNat_lt) (Nat.le_of_lt_succ u.toNat_lt))
  rw [toNat_ofNat_of_le (hi x), toNat_ofNat_of_le (hi y)]
  exact Nat.add_le_add_left (div255_mono (Nat.mul_le_mul_right (255 - a.toNat) h)) _

private theorem over_mono (s : Rgba) {a b : Rgba} (h : Below a b) :
    Below (over₈ s a) (over₈ s b) :=
  ⟨over_channel_mono _ _ _ _ s.r_le h.1, over_channel_mono _ _ _ _ s.g_le h.2.1,
   over_channel_mono _ _ _ _ s.b_le h.2.2.1, over_channel_mono s.a s.a _ _ (Nat.le_refl _) h.2.2.2⟩

private theorem eval_mono (p : Px) (d : DisplayList) (t : Aff) (k : UInt8)
    (a b : Rgba) (h : Below a b) : Below (eval {} t p k a d) (eval {} t p k b d) := by
  induction d using DisplayList.rec (motive_2 := fun ds =>
    ∀ (t : Aff) (k : UInt8) (a b : Rgba), Below a b →
      Below (evalChildren {} t p k a ds) (evalChildren {} t p k b ds))
    generalizing t k a b with
  | fill | stroke | shadow | image | opacityGroup =>
    simp only [eval, draw]
    exact over_mono _ h
  | roundedRect | border =>
    simp only [eval, draw]
    split
    · exact h
    · exact over_mono _ h
  | glyphRun gs paint =>
    simp only [eval, draw, ← Array.foldl_toList]
    induction gs.toList generalizing a b with
    | nil => exact h
    | cons g gs ih =>
      rw [List.foldl_cons, List.foldl_cons]
      exact ih _ _ (over_mono _ h)
  | clip c child ih | transform m child ih =>
    simp only [eval]
    split
    · exact h
    · exact ih _ _ _ _ h
  | container cs ih => exact ih _ _ _ _ h
  | nil => assumption
  | cons d ds ihd ihds =>
    rename_i t k a b h
    rw [evalChildren, evalChildren]
    exact ihds _ _ _ _ (ihd _ _ _ _ h)

/-- Membership in the opaque region. A true result permits skipping earlier paint at p. -/
def opaqueRegion (d : DisplayList) (p : Px) : Bool :=
  decide (⟦d⟧ p Rgba.transparent = ⟦d⟧ p (Rgba.ofRgb 255 255 255))

/-- R-5. At an opaque pixel even the rounded compositing operations cannot expose
any dependence on the previous colour. Conversely all such pixels are detected. -/
theorem opaqueRegion_iff (d : DisplayList) (p : Px) :
    d.opaqueRegion p = true ↔ ∀ a b, ⟦d⟧ p a = ⟦d⟧ p b := by
  rw [opaqueRegion, decide_eq_true_eq]
  constructor
  · intro h
    have eq (c : Rgba) : ⟦d⟧ p c = ⟦d⟧ p Rgba.transparent := by
      apply below_antisymm
      · rw [h]
        apply eval_mono
        have := c.a.toNat_lt
        have := c.r_le
        have := c.g_le
        have := c.b_le
        simp only [Below, Rgba.ofRgb, UInt8.reduceToNat]
        omega
      · apply eval_mono
        simp [Below, Rgba.transparent]
    intro a b
    exact (eq a).trans (eq b).symm
  · exact fun h => h _ _

/-- Earlier siblings are immaterial wherever the final command is opaque. -/
theorem skip_opaque_prefix (xs : List DisplayList) (d : DisplayList) (p : Px)
    (h : d.opaqueRegion p = true) (c : Rgba) :
    ⟦container (xs ++ [d])⟧ p c = ⟦d⟧ p c := by
  rw [denote_append, denote_cons, denote_empty]
  exact (opaqueRegion_iff d p).mp h _ _

end LeanGtk.DisplayList
