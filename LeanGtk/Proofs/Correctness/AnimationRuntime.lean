import LeanGtk.Spec.Correctness.AnimationRuntime
import LeanGtk.Proofs.Correctness.WindowAnimation

/-! # End-to-end presentation consistency (Plan.md §4.8 A-5 through A-7 and §4.9 X-7) -/

namespace LeanGtk.Proofs
open LeanGtk.Runtime

/-- Pacing finite tracks cannot delay an existing host deadline. -/
theorem animation_runtime_plan : Spec.animation_runtime_plan := by
  intro σ μ ε ρ lim mode p s e cs
  suffices aux : ∀ (n : State σ μ lim) (pace : Duration) (host : Scheduler.Plan),
      ((n.animation.planAll n.transitions pace host).frame = true ↔ host.frame = true ∨
        (∃ item ∈ n.animation.tracks, item.2.active n.animation.clock.animation = true) ∨
      Scheduler.running n.animation.clock (WindowAnimation.transitionDeadlines n.transitions) = true ∨
      Scheduler.running n.animation.clock (n.animation.scroll.deadlines n.animation.clock.animation) = true ∨
      (∃ m ∈ n.animation.controls.live, m.active n.animation.clock.animation = true)) ∧
      ∀ t, host.wakeAt = some t →
        ∃ w, (n.animation.planAll n.transitions pace host).wakeAt = some w ∧ w ≤ t from aux _ _ _
  intro n pace host
  refine ⟨n.animation.planAll_frame _ _ _,?_⟩
  intro t h
  unfold WindowAnimation.State.planAll Scheduler.planTracks
  split
  · rw [h]
    exact ⟨_,rfl,Nat.min_le_right ..⟩
  · exact ⟨t,h,Nat.le_refl _⟩

/-- The actual runtime keeps the pending request through a partial budget. -/
theorem animation_runtime_pending : Spec.animation_runtime_pending :=
  fun _ _ _ _ _ => step_pending

/-- Selection uses the old owner registry and this budget's accepted messages. -/
theorem animation_runtime_tracks : Spec.animation_runtime_tracks := by
  intro σ μ ε ρ lim mode p s e cs part req staged n out published
  obtain ⟨_,f,a,_,ok,ha,_⟩ := step_snapshot mode p s e cs published
  obtain ⟨current,_,stage,targets,pending,_⟩ :=
    WindowAnimation.State.publish_ok _ _ _ _ _ (State.prepare_ok _ _ _ ok).1
  change n.animation = _ at ha
  have stagedEq : n.animation.tracks = (staged.stage lim current).1.tracks := by
    rw [ha]
    exact congrArg (fun x => x.1.tracks) stage.symm
  refine ⟨by rw [ha]; exact pending,?_,current,by rw [ha]; exact targets,?_⟩
  · intro v he hv
    have force : staged.forceReduce = true := by
      unfold staged
      rw [he]
      exact hv
    rw [stagedEq]
    simp [WindowAnimation.State.stage,WindowAnimation.State.updates,force]
  · intro owner t
    have keep : staged.targets = s.animation.targets ∧ staged.pending = req ∧
        staged.tracks = s.animation.tracks := by
      unfold staged
      cases e <;> exact ⟨rfl,rfl,rfl⟩
    rw [stagedEq,window_tracks,keep.1,keep.2.1,keep.2.2]

/-- Install the layout used to paint the certified front, including on
the static fast path and when focus changes during publication. -/
theorem animation_runtime_frame : Spec.animation_runtime_frame := by
  intro σ μ ε ρ lim mode p s e cs w n out cfg routing published
  obtain ⟨_,f,a,built,ok,installed,layers,root,_,_,_,_,b,hb,_,pixels,_⟩ :=
    step_snapshot mode p s e cs published
  obtain ⟨matched,controls,_,_,paint⟩ := State.prepare_ok _ _ _ ok
  obtain ⟨_,_,_,_,paths,draw⟩ := window_animation _ _ _ _ _ _ _ _ _ matched
  have rn : n.host.route.root = some (a.frame w.state).layout.root := root
  have base : a.base.frame.layout.root.paint cfg.scale cfg.controls = .ok a.base.frame.painted := by
    split at draw
    · rw [draw]
      obtain ⟨_,_,_,_,_,_,_,painted,_⟩ := Snapshot.buildWith_ok _ _ _ _ _ _ built
      exact painted
    · exact draw.2
  have hc : n.animation.controls = a.controls.state :=
    congrArg WindowAnimation.State.controls installed
  obtain ⟨stage,reset,sampled⟩ :=
    WindowAnimation.Controls.publish_ok _ _ _ _ _ _ _ _ _ controls base
  refine ⟨f,a,built,root,?_,?_,base,hc,stage,?_,?_,layers,ok,paint,b,hb,pixels⟩
  · unfold State.accessibility
    rw [rn]
    rfl
  · intro path
    exact (LaidOut.drawn_id _ _ path).trans <| (a.layers.live_id (a.source cfg) w.state.animation.clock.animation
      w.state.animation.forceReduce path).trans (paths path)
  · rw [hc]
    exact reset
  · rw [hc]
    exact sampled

end LeanGtk.Proofs
