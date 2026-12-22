import LeanGtk.Spec.Correctness.Tracks

/-! # Typed presentation lifecycle (Plan.md §4.8 A-2, A-3, A-5, A-6, A-7 and §4.9 X-7) -/

namespace LeanGtk.Proofs
open Anim

/-- Exhaust the request and prior-track cases on the concrete update. -/
theorem track_updates : Spec.track_updates := by
  intro lim now tx previous k
  refine ⟨rfl,Tracks.target_update lim now tx previous k,?_,?_,?_⟩
  · intro hr
    simp [Tracks.get_update,Tracks.replace,hr]
  · intro hr same
    simp [Tracks.get_update,Tracks.replace,hr,Transaction.changed,same]
  · intro diff
    have hc : tx.changed k = true := decide_eq_true diff
    cases hr : tx.reduceMotion with
    | true =>
      cases h : tx.request <;>
        simp [Tracks.get_update,Tracks.replace,hr,Transaction.animation,hc,h]
    | false =>
      cases ha : tx.animation k with
      | none => simp [Tracks.get_update,Tracks.replace,hr,hc,ha]
      | some a =>
        cases h : Tracks.prior previous now tx k <;>
          by_cases hd : a.duration lim = 0 <;>
          simp [Tracks.get_update,Tracks.replace,hr,hc,ha,h,hd]

/-- The transition sampled by the presentation layer is continuous at replacement. -/
theorem track_retarget : Spec.track_retarget := Tracks.continue_frame

private theorem prune_sample (s : Tracks) (now later : Nat) (h : now ≤ later) :
    (s.prune now).sample later = s.sample later := by
  simp only [Tracks.sample,Tracks.value,Tracks.live_prune _ _ _ h]
  rfl

/-- The mask exposes only active typed samples, including after pruning. -/
theorem track_sample : Spec.track_sample := by
  intro s now k
  refine ⟨?_,?_,?_,prune_sample s now⟩
  · change (s.live now k).isSome = true ↔ _
    simp only [Option.isSome_iff_exists,Tracks.live,Option.filter_eq_some_iff]
  · intro t ht ha
    have h : s.live now k = some t := Option.filter_eq_some_iff.mpr ⟨ht,ha⟩
    rw [Tracks.sample_get,Tracks.value,h]
  · intro off
    have h : s.live now k = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp off)
    rw [Tracks.sample_get,Tracks.value,h]

/-- Erasing the component types preserves exact frame demand. -/
theorem track_demand : Spec.track_demand := by
  intro s c
  constructor
  · simp only [Scheduler.running,Tracks.deadlines,List.any_map,Tracks.active]
    apply congrArg (List.any Tracks.keys)
    funext k
    simp only [Function.comp_apply,Tracks.live]
    cases s.get k with
    | none => rfl
    | some t =>
      by_cases h : t.duration = 0 <;> by_cases hd : c.animation < t.deadline <;>
        simp [Timeline.active,Option.filter,h,hd]
  · have all (k : Attribute) : k ∈ Tracks.keys := by cases k <;> simp [Tracks.keys]
    simp only [Tracks.active,List.any_eq_true,all,true_and,Tracks.sample]

/-- Only live tracks with matching model targets can survive. -/
theorem track_prior : Spec.track_prior := Tracks.prior_iff

end LeanGtk.Proofs
