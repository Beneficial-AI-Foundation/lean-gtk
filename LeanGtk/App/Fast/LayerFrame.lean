import LeanGtk.App.Fast.Scroll
import LeanGtk.Graphics.Fast.Layers

/-! # Present a retained layer batch (Plan.md §8.4 R-4, R-6, P-1, P-3)

The presenter accepts the cache of the last successful publication.
Only a candidate list enters the compositor. Other shapes, oversized
batches and failed validation delegate to the caller's presenter.
-/

namespace LeanGtk.Presentation

variable {σ μ ε : Type} {lim : Limits}

/-- A presentation policy with the same arguments as the reference. -/
abbrev Presenter (σ μ ε : Type) (lim : Limits) :=
  Target → Option Front → Snapshot.Frame σ μ ε lim → Result (Output σ μ ε lim)

/-- Admit a clipped opacity group in the first slot. At full opacity
tree paint elides the group, so continue an existing rectangle batch. -/
def layerCandidate (old : Layers.Cache) : DisplayList → Bool
  | .clip (.rect _) (.container (.clip (.rect _) (.opacityGroup ..) :: _)) => true
  | .clip (.rect _) (.container
      (.clip (.rect _) (.container [.roundedRect _ _ (.solid _)]) :: _)) => !old.isEmpty
  | _ => false

/-- Retain at most one canvas of packed pixels. -/
def layerBudget (t : Target) := 4 * t.w * t.h

/-- Certified bytes, target limits and retained storage for one candidate frame. -/
def LayerValid (lim : Limits) (t : Target) (d : DisplayList) (out : Layers.Output) : Prop :=
  out.surface = fresh t d ∧ Layers.bytes out.cache ≤ layerBudget t ∧ out.cache.length ≤ lim.nodes ∧
    t.w ≤ lim.side ∧ t.h ≤ lim.side

/-- Reject unrelated shapes before allocation or traversal. The cache
validates its sources independently of the previous presentation front. -/
def layerRaster? (lim : Limits) (old : Layers.Cache) (t : Target) (d : DisplayList) :
    Option {out : Layers.Output // LayerValid lim t d out} :=
  if layerCandidate old d then
    if fits : t.w ≤ lim.side ∧ t.h ≤ lim.side then
      let canvas := FastSolid.image t.w t.h t.background
      have hp : canvas.Premul := by
        rw [show canvas = _ from FastSolid.image_eq ..]
        exact Image.ofFn_premul _ _ _
      match ok : Layers.paint? lim (layerBudget t) old (.ofRect ⟨0,0,t.w,t.h⟩) canvas hp d with
      | none => none
      | some out =>
        some ⟨out,by
          obtain ⟨eq,bound,few⟩ := Layers.paint_eq _ _ _ _ _ _ _ _ ok
          refine ⟨?_,bound,few,fits⟩
          simpa only [canvas,FastSolid.image_eq,fresh] using eq⟩
    else none
  else none

private def transferLayers (fmt : PixelFormat) (s : Surface) (delta : Damage) : Array PresentOp :=
  if fmt = .rgba then
    let r := uploadRect s delta
    if r.IsEmpty then #[] else #[⟨r,fmt,scrollBytes s r⟩]
  else upload fmt s delta

private theorem transferLayers_eq (fmt : PixelFormat) (s : Surface) (delta : Damage) :
    transferLayers fmt s delta = upload fmt s delta := by
  unfold transferLayers
  split
  · rename_i h
    simp [h,upload,scrollBytes_eq]
  · rfl

/-- Return a replacement cache alongside a successful frame. Delegation
drops stale entries and preserves the fallback's exact errors. -/
def layerPresent (fallback : Presenter σ μ ε lim) (old : Layers.Cache)
    (t : Target) (prev : Option Front) (f : Snapshot.Frame σ μ ε lim) :
    Result (Output σ μ ε lim × Layers.Cache) :=
  match layerRaster? lim old t f.displayList with
  | none => (fallback t prev f).map fun out => (out,[])
  | some result =>
    let s := result.val.surface
    let delta := dirty t prev f.displayList
    .ok (⟨f,⟨t,f.displayList,s,result.property.1⟩,delta,transferLayers t.format s delta⟩,
      result.val.cache)

private theorem sameFrame (t : Target) (f : Snapshot.Frame σ μ ε lim) (delta : Damage)
    (a b : Surface) (ha : a = fresh t f.displayList) (hb : b = fresh t f.displayList) :
    Output.mk f ⟨t,f.displayList,a,ha⟩ delta (upload t.format a delta) =
      Output.mk f ⟨t,f.displayList,b,hb⟩ delta (upload t.format b delta) := by
  subst a b
  rfl

/-- Discarding the replacement cache recovers every reference result. -/
theorem layerPresent_eq {fallback : Presenter σ μ ε lim} (hf : @present σ μ ε lim = fallback)
    (old : Layers.Cache) (t : Target) (prev : Option Front) (f : Snapshot.Frame σ μ ε lim) :
    (layerPresent fallback old t prev f).map Prod.fst = present t prev f := by
  subst fallback
  unfold layerPresent
  split
  · cases present t prev f <;> rfl
  · rename_i result _
    have hw := (Limits.check_eq_ok_iff lim .side t.w).mpr result.property.2.2.2.1
    have hh := (Limits.check_eq_ok_iff lim .side t.h).mpr result.property.2.2.2.2
    simp only [present,bind,Except.bind,pure,Except.pure,hw,hh,Except.map,transferLayers_eq]
    apply congrArg Except.ok
    apply sameFrame

/-- Recover the ordinary accepted output in a stateful runtime proof. -/
theorem layerPresent_ok {fallback : Presenter σ μ ε lim} (hf : @present σ μ ε lim = fallback)
    {old : Layers.Cache} {t : Target} {prev : Option Front} {f : Snapshot.Frame σ μ ε lim}
    {pair : Output σ μ ε lim × Layers.Cache} (h : layerPresent fallback old t prev f = .ok pair) :
    present t prev f = .ok pair.1 := by
  rw [← layerPresent_eq hf old,h]
  rfl

/-- Successful output storage is bounded even given an arbitrary previous cache. -/
theorem layerPresent_bound (fallback : Presenter σ μ ε lim) (old : Layers.Cache)
    (t : Target) (prev : Option Front) (f : Snapshot.Frame σ μ ε lim)
    (pair : Output σ μ ε lim × Layers.Cache) (h : layerPresent fallback old t prev f = .ok pair) :
    Layers.bytes pair.2 ≤ layerBudget t := by
  unfold layerPresent at h
  split at h
  · cases eq : fallback t prev f with
    | error e => rw [eq] at h; contradiction
    | ok v => rw [eq] at h; cases h; exact Nat.zero_le _
  · rename_i result _
    cases h
    exact result.property.2.1

/-- What a cache takes with any target: one canvas of the largest size, in at most `nodes` slots. -/
def LayerFits (lim : Limits) (cache : Layers.Cache) : Prop :=
  Layers.bytes cache ≤ 4 * lim.side * lim.side ∧ cache.length ≤ lim.nodes

/-- Every returned cache is within the limits, also after a larger one. -/
theorem layerPresent_fits {fallback : Presenter σ μ ε lim} {old : Layers.Cache} {t : Target}
    {prev : Option Front} {f : Snapshot.Frame σ μ ε lim} {pair : Output σ μ ε lim × Layers.Cache}
    (h : layerPresent fallback old t prev f = .ok pair) : LayerFits lim pair.2 := by
  unfold layerPresent at h
  split at h
  · cases eq : fallback t prev f with
    | error e => rw [eq] at h; contradiction
    | ok v => rw [eq] at h; cases h; exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · rename_i result _
    cases h
    obtain ⟨_,bytes,few,w,h⟩ := result.property
    exact ⟨Nat.le_trans bytes (Nat.mul_le_mul (Nat.mul_le_mul_left 4 w) h),few⟩

/-- Delegation is exact, and a successful fallback releases the old cache. -/
theorem layerPresent_fallback (fallback : Presenter σ μ ε lim) (old : Layers.Cache)
    (t : Target) (prev : Option Front) (f : Snapshot.Frame σ μ ε lim)
    (miss : layerRaster? lim old t f.displayList = none) :
    layerPresent fallback old t prev f = (fallback t prev f).map (fun out => (out,[])) := by
  simp only [layerPresent,miss]

/-- Two outputs with their caches that look the same. -/
structure LayerAlike (g : String → String) (a b : Output σ μ ε lim × Layers.Cache) : Prop extends
    a.1.Alike g b.1 where
  cache : a.2 = b.2

/-- Frames that look the same are presented the same from the same layers (review/PLAN.md §4b). -/
theorem layerPresent_alike {g : String → String} {a b : Snapshot.Frame σ μ ε lim} (same : a.Alike g b)
    (old : Layers.Cache) (t : Target) (previous : Option Front) :
    Both (LayerAlike g) (layerPresent dispatchPresent old t previous a)
      (layerPresent dispatchPresent old t previous b) := by
  have plain := present_alike same t previous
  rw [present_eq_dispatchPresent] at plain
  revert plain
  obtain ⟨_,_,_,_,_,painted,_,shown⟩ := a
  obtain ⟨_,_,_,_,_,painted',_,shown'⟩ := b
  have eq : painted = painted' := same.painted
  subst eq shown shown'
  intro plain
  unfold layerPresent
  dsimp only
  split
  · revert plain
    generalize dispatchPresent t previous _ = x
    generalize dispatchPresent t previous _ = y
    intro plain
    cases plain with
    | ok same => exact .ok ⟨same,rfl⟩
    | error e => exact .error e
  · exact .ok ⟨⟨same,rfl,rfl,rfl⟩,rfl⟩

end LeanGtk.Presentation
