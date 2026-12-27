import LeanGtk.Graphics.Fast.Scroll

/-! # Detect scrolling image pages (Plan.md §4.3 R-7, §8.4 P-3)

The first page clip proposes an integer displacement. Every pair of
pages must then agree in paint order, with exact image bytes, filter,
translated clip and translated affine map. Stationary viewport clips
may be ignored only where both frames cover the entire canvas.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.PageShift

open DisplayList

private def move (r : IRect) (dy : Int) : IRect :=
  ⟨r.x0,r.y0 + dy,r.x1,r.y1 + dy⟩

private theorem local_eq (m : Aff) (dy x y : Int) :
    localPoint m (x,y-dy) = localPoint {m with f := m.f + dy} (x,y) := by
  simp only [localPoint,Aff.inv,Aff.apply,Aff.det,Gradient.pixelCentre,
    Rat.intCast_sub,Pt.mk.injEq]
  constructor <;> grind

-- Compare cheap geometry before exact image equality. Surface equality uses
-- ByteArray.decEq on packed storage, without expanding any pixel channels.
private def pair (dy : Int) (a b : DisplayList) : Bool :=
  match a,b with
  | .clip (.rect r) (.transform m (.image img f)),
    .clip (.rect s) (.transform n (.image next g)) =>
    decide (s = move r dy ∧ n = {m with f := m.f + dy} ∧ g = f ∧ next = img)
  | _,_ => false

private theorem pair_eq (dy : Int) (a b : DisplayList) (ok : pair dy a b)
    (x y : Int) (bg : Rgba) : ⟦a⟧ (x,y-dy) bg = ⟦b⟧ (x,y) bg := by
  unfold pair at ok
  split at ok
  · rename_i r m img f s n next g
    obtain ⟨rfl,rfl,rfl,rfl⟩ := of_decide_eq_true ok
    have inside : r.contains ⟨x,y-dy⟩ ↔ (move r dy).contains ⟨x,y⟩ := by
      simp only [GRect.contains,move]
      omega
    simp only [denote_clip_rect,inside]
    simp only [denote,eval,Aff.mul_id,sampleImage,local_eq,Aff.det]
  · contradiction

private def pairs (dy : Int) : List DisplayList → List DisplayList → Bool
  | [],[] => true
  | a::as,b::bs => pair dy a b && pairs dy as bs
  | _,_ => false

private theorem pairs_eq (dy : Int) (as bs : List DisplayList) (ok : pairs dy as bs)
    (x y : Int) (bg : Rgba) :
    ⟦container as⟧ (x,y-dy) bg = ⟦container bs⟧ (x,y) bg := by
  induction as generalizing bs bg with
  | nil => cases bs <;> simp [pairs] at ok ⊢
  | cons a as ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [pairs,Bool.and_eq_true] at ok
      rw [denote_cons,denote_cons b,pair_eq _ _ _ ok.1]
      exact ih bs ok.2 _

private def covers (view r : IRect) : Bool :=
  decide (r.x0 ≤ view.x0 ∧ view.x1 ≤ r.x1 ∧ r.y0 ≤ view.y0 ∧ view.y1 ≤ r.y1)

private theorem subset {view r : IRect} (ok : covers view r) : view ⊆ r := by
  intro p h
  unfold covers at ok
  have := of_decide_eq_true ok
  simp only [GRect.contains] at h ⊢
  omega

-- A compiled custom draw has an outer visual clip and a clip to the widget.
private def pages? (view : IRect) : DisplayList → Option (List DisplayList)
  | .clip (.rect root) (.container [.clip (.rect widget) (.container ds)]) =>
    if covers view root && covers view widget then some ds else none
  | .clip (.rect root) (.container ds) => if covers view root then some ds else none
  | .container ds => some ds
  | _ => none

private theorem pages_eq {view : IRect} {d : DisplayList} {ds : List DisplayList}
    (ok : pages? view d = some ds) (x y : Int) (inside : view.contains ⟨x,y⟩) (bg : Rgba) :
    ⟦d⟧ (x,y) bg = ⟦container ds⟧ (x,y) bg := by
  unfold pages? at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨a,b⟩ := h
    cases ok
    simp only [denote_clip_rect,subset a _ inside,ite_true,denote_cons,denote_empty,
      subset b _ inside]
  · split at ok <;> try contradiction
    rename_i h
    cases ok
    simp only [denote_clip_rect,subset h _ inside,ite_true]
  · cases ok; rfl
  · contradiction

private def guess : List DisplayList → List DisplayList → Option Int
  | .clip (.rect a) _ :: _, .clip (.rect b) _ :: _ => some (b.y0 - a.y0)
  | _,_ => none

/-- Detect a nonzero translation with vertical overlap. Positive values move
the content down. Both stationary clips must contain the supplied viewport. -/
def detect (view : IRect) (a b : DisplayList) : Option Int := do
  let as ← pages? view a
  let bs ← pages? view b
  let dy ← guess as bs
  if dy ≠ 0 ∧ dy.natAbs < view.height.toNat ∧ pairs dy as bs then some dy else none

/-- On a hit, every overlapping pixel sees the same ordered blends for
every background, including where page rectangles overlap. -/
theorem detect_eq {view : IRect} {a b : DisplayList} {dy : Int}
    (hit : detect view a b = some dy) (x y : Int)
    (dst : view.contains ⟨x,y⟩) (src : view.contains ⟨x,y-dy⟩) (bg : Rgba) :
    ⟦a⟧ (x,y-dy) bg = ⟦b⟧ (x,y) bg := by
  cases ha : pages? view a with
  | none => simp [detect,ha] at hit
  | some as =>
    cases hb : pages? view b with
    | none => simp [detect,ha,hb] at hit
    | some bs =>
      cases hg : guess as bs with
      | none => simp [detect,ha,hb,hg] at hit
      | some delta =>
        simp [detect,ha,hb,hg] at hit
        obtain ⟨ok,rfl⟩ := hit
        rw [pages_eq ha _ _ src,pages_eq hb _ _ dst]
        exact pairs_eq _ _ _ ok.2.2 x y bg

/-- Reuse the overlap of a certified old frame and draw only the exposed
strip. The result equals a fresh frame for any certified strip painter. -/
theorem raster_eq {a b : DisplayList} (paint : Scroll.Painter b) (bg : Rgba)
    (s : Surface) (hp : s.Premul) (old : s = frame a bg s) {dy : Int}
    (hit : detect s.bounds a b = some dy) :
    Scroll.raster paint bg s hp dy = frame b bg s := by
  apply Scroll.raster_eq
  intro x y dst src
  exact (congrArg (fun t : Surface => t.get x (y-dy)) old).trans
    ((frame_get _ _ _ _ _ src).trans
      ((detect_eq hit x y dst src bg).trans (frame_get _ _ _ _ _ dst).symm))

end LeanGtk.PageShift
