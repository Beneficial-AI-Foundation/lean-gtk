import LeanGtk.Spec.Correctness.WaylandBacklog

/-! # Proofs of `LeanGtk.Spec.Correctness.WaylandBacklog` -/

namespace LeanGtk.Proofs
open Wayland Wayland.Shm Spec.WaylandBacklog

variable {lim : Limits}

private theorem covers_bounds (sent : Option Surface) (s : Surface) : Covers sent s s.bounds := by
  intro _ _ _ _ x y hx hy out
  exact absurd (show s.bounds.contains ⟨x,y⟩ from ⟨by simp [Surface.bounds],by
    simp [Surface.bounds]; omega,by simp [Surface.bounds],by simp [Surface.bounds]; omega⟩) out

/-- One replacement keeps the damage. -/
private theorem merge_covers {sent : Option Surface} {old : Option Waiting}
    {g : Geometry} {image : Surface} {damage : Option IRect}
    (truth : ∀ q, old = some q → Covers sent q.image q.area)
    (cov : Covers ((old.map (·.image)).or sent) image (damage.getD image.bounds)) :
    Covers sent image (Waiting.area ⟨g,image,Waiting.merge old image damage⟩) := by
  unfold Waiting.area Waiting.merge
  cases old with
  | none => exact cov
  | some q =>
    have before := truth q rfl
    simp only
    split
    · rename_i same
      cases a : q.damage with
      | none => exact covers_bounds _ _
      | some a' =>
        cases damage with
        | none => exact covers_bounds _ _
        | some b =>
          simp only [Waiting.area,a,Option.getD_some] at before cov ⊢
          intro o was hw hh x y hx hy out k hk
          rw [before o was (by omega) (by omega) x y (by omega) (by omega)
              (fun h => out (GRect.subset_hull_left _ _ _ h)) k hk]
          exact cov q.image rfl same.1 same.2 x y hx hy
            (fun h => out (GRect.subset_hull_right _ _ _ h)) k hk
    · exact covers_bounds _ _

/-- Restates `Session.enqueue_fits` for any number of images. -/
theorem wayland_backlog_one : Spec.wayland_backlog_one := by
  intro lim s us u
  refine ⟨?_,?_⟩
  · induction us generalizing s with
    | nil =>
      intro fits
      refine ⟨Waiting.merge s.waiting u.image u.damage,?_⟩
      simp only [offer,List.nil_append,List.foldlM_cons,List.foldlM_nil,
        Session.enqueue_fits s u.geometry u.damage (fits u (by simp))]
      rfl
    | cons v us ih =>
      intro fits
      obtain ⟨d,ok⟩ := ih {s with waiting := some ⟨v.geometry,v.image,
        Waiting.merge s.waiting v.image v.damage⟩} (fun w hw => fits w (by simp_all))
      refine ⟨d,?_⟩
      simp only [offer,List.cons_append,List.foldlM_cons,
        Session.enqueue_fits s v.geometry v.damage (fits v (by simp))]
      exact ok
  · intro size image w h
    obtain ⟨_,a,_,b,c⟩ := size.bounded
    exact ⟨by omega,by omega,by rw [image.size_eq,w,h]; exact c⟩

/-- Combines `Session.enqueue_fits` and `Session.flush_blocked`. -/
theorem wayland_backlog_hidden : Spec.wayland_backlog_hidden := by
  intro lim s p us u live pending
  have one : ∀ (s : Session lim) (v : Waiting), s.presentation = some p →
      Session.Fits lim v.image →
      (do (← s.enqueue v.geometry v.image v.damage).flush) = Except.ok {s with
        waiting := some ⟨v.geometry,v.image,Waiting.merge s.waiting v.image v.damage⟩} := by
    intro s v live fits
    rw [Session.enqueue_fits s v.geometry v.damage fits]
    exact Session.flush_blocked (s := {s with
      waiting := some ⟨v.geometry,v.image,Waiting.merge s.waiting v.image v.damage⟩}) live pending
  induction us generalizing s with
  | nil =>
    intro fits
    refine ⟨Waiting.merge s.waiting u.image u.damage,?_⟩
    simp only [draw,List.nil_append,List.foldlM_cons,List.foldlM_nil,one s u live (fits u (by simp))]
    rfl
  | cons v us ih =>
    intro fits
    obtain ⟨d,ok⟩ := ih {s with waiting := some ⟨v.geometry,v.image,
      Waiting.merge s.waiting v.image v.damage⟩} live (fun w hw => fits w (by simp_all))
    refine ⟨d,?_⟩
    simp only [draw,List.cons_append,List.foldlM_cons,one s v live (fits v (by simp))]
    exact ok

private theorem enqueue_waiting {s t : Session lim} {g : Geometry} {image : Surface}
    {damage : Option IRect} (ok : s.enqueue g image damage = .ok t) :
    t.waiting = some ⟨g,image,Waiting.merge s.waiting image damage⟩ := by
  simp only [Session.enqueue,bind,Except.bind,pure,Except.pure,throw,throwThe,
    MonadExceptOf.throw] at ok
  repeat (split at ok <;> try contradiction)
  cases ok
  rfl

/-- By induction over the images, one replacement at a time. -/
theorem wayland_backlog_damage : Spec.wayland_backlog_damage := by
  intro lim s t sent us
  induction us generalizing s with
  | nil =>
    intro truth _ ok
    simp only [offer,List.foldlM_nil,pure,Except.pure] at ok
    cases ok
    exact ⟨truth,by simp⟩
  | cons u us ih =>
    intro truth honest ok
    simp only [offer,List.foldlM_cons,bind,Except.bind] at ok
    split at ok
    · contradiction
    · rename_i n step
      have w := enqueue_waiting step
      have now : latest n sent = some u.image := by simp [latest,w]
      obtain ⟨a,b⟩ := ih n (by
        intro q hq
        rw [w] at hq
        cases hq
        exact merge_covers truth honest.1) (by rw [now]; exact honest.2) ok
      refine ⟨a,?_⟩
      rw [b,now]
      cases us with
      | nil => simp
      | cons v vs => simp [List.getLast?_cons]

/-- Restates `Session.flush_sends`. -/
theorem wayland_backlog_sent : Spec.wayland_backlog_sent := by
  intro lim s t ok
  rcases Session.flush_sends ok with same|⟨q,p,c,pool,history,damage,pub,a,b,d,sent,area,e,f,g,h,i⟩
  · exact .inl same
  · refine .inr ⟨q,p,c,pool,history,damage,pub,a,b,d,sent,?_,e,f,
      Wayland.Presentation.State.refreshQueued_waits sent,g,h,i⟩
    intro shown cov
    rcases area with rfl|rfl
    · exact cov
    · exact covers_bounds _ _

end LeanGtk.Proofs
