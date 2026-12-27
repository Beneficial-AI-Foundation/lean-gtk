import LeanGtk.Graphics.Bounds
import LeanGtk.Graphics.Render

/-!
# Display-list culling (Plan.md §4.3 R-3)

Drop commands disjoint from the device clip, preserving the order of surviving siblings.
Descend through containers, rectangular clips and opacity groups. Arbitrary transforms and
fractional masks are tested as a whole to avoid changing the inherited sampling context.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.DisplayList

/-- Test a finite extent against every rectangle of the repaint region. An unknown
extent can only be discarded when the repaint region is empty. -/
def misses (region : IRegion) (d : DisplayList) : Bool :=
  match d.bounds with
  | none => region.isEmpty
  | some r => (region ∩ GRegion.ofRect r).isEmpty

/-- A discarded command leaves any pixel in the repaint region unchanged. -/
theorem misses_sound (region : IRegion) (d : DisplayList) (p : Px)
    (hp : region.contains ⟨p.1,p.2⟩) (h : misses region d = true) (c : Rgba) :
    ⟦d⟧ p c = c := by
  apply bounds_sound
  unfold misses at h
  cases hb : d.bounds with
  | none =>
    rw [hb] at h
    exact absurd hp ((GRegion.isEmpty_iff _).mp h _)
  | some r =>
    rw [hb] at h
    intro hr
    apply (GRegion.isEmpty_iff (region ∩ GRegion.ofRect r)).mp h ⟨p.1,p.2⟩
    exact (GRegion.contains_inter _ _ _).mpr ⟨hp, (GRegion.contains_ofRect _ _).mpr hr⟩

mutual
/-- Discard commands outside the repaint region. Keep the same pixel function inside it. -/
def cull (region : IRegion) (d : DisplayList) : DisplayList :=
  match d with
  | .container ds => .container (cullChildren region [] ds)
  | .clip (.rect r) child => .clip (.rect r) (cull (region ∩ GRegion.ofRect r) child)
  | .opacityGroup a child => .opacityGroup a (cull region child)
  | _ => if misses region d then .container [] else d
termination_by structural d

/-- Accumulate kept siblings in reverse order so long sibling runs are tail recursive. -/
def cullChildren (region : IRegion) (acc ds : List DisplayList) : List DisplayList :=
  match ds with
  | [] => acc.reverse
  | d :: rest =>
    if misses region d then cullChildren region acc rest
    else cullChildren region (cull region d :: acc) rest
termination_by structural ds
end

private theorem leaf (region : IRegion) (d : DisplayList) (p : Px)
    (hp : region.contains ⟨p.1,p.2⟩) (c : Rgba) :
    ⟦if misses region d then container [] else d⟧ p c = ⟦d⟧ p c := by
  split
  · rename_i hm
    rw [denote_empty, misses_sound region d p hp hm c]
  · rfl

/-- Culling preserves the denotation throughout the repaint region. -/
theorem cull_denote (d : DisplayList) (region : IRegion) (p : Px)
    (hp : region.contains ⟨p.1,p.2⟩) (c : Rgba) : ⟦cull region d⟧ p c = ⟦d⟧ p c := by
  induction d using DisplayList.rec (motive_2 := fun ds =>
    ∀ (region : IRegion), region.contains ⟨p.1,p.2⟩ → ∀ (c : Rgba) (acc : List DisplayList),
      ⟦container (cullChildren region acc ds)⟧ p c =
      ⟦container ds⟧ p (⟦container acc.reverse⟧ p c)) generalizing region c with
  | fill | stroke | roundedRect | border | shadow | image | glyphRun | transform =>
    rw [cull] <;> try simp
    exact leaf _ _ _ hp c
  | clip cl child ih =>
    cases cl with
    | rect r =>
      rw [cull, denote_clip_rect, denote_clip_rect]
      split
      · rename_i hr
        exact ih _ ((GRegion.contains_inter _ _ _).mpr
          ⟨hp, (GRegion.contains_ofRect _ _).mpr hr⟩) c
      · rfl
    | mask | both =>
      rw [cull] <;> try simp
      exact leaf _ _ _ hp c
  | opacityGroup a child ih =>
    rw [cull, denote_opacityGroup, denote_opacityGroup, ih region hp]
  | container ds ih =>
    rw [cull, ih region hp c [], List.reverse_nil, denote_empty]
  | nil => rw [cullChildren, denote_empty]
  | cons d ds ihd ihds =>
    rename_i region hp c acc
    rw [cullChildren, denote_cons]
    split
    · rename_i hm
      rw [ihds region hp, misses_sound region d p hp hm]
    · rw [ihds region hp, List.reverse_cons, denote_append, denote_cons, denote_empty, ihd region hp]

/-- R-3. Culling a display list before rendering leaves the entire surface unchanged. -/
theorem render_cull (region : IRegion) (d : DisplayList) (s : Surface) :
    render (cull region d) region s = render d region s :=
  render_congr s (fun p hp c => cull_denote d region p hp c)

end LeanGtk.DisplayList
