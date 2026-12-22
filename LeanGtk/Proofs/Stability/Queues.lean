import LeanGtk.Spec.Stability.Queues

/-! # Queue proofs (Plan.md §4.1 S-7, §4.7 V-9) -/

namespace LeanGtk.Proofs

/-- Inspect both the exact merge witness and the projection onto all critical events. -/
theorem event_queue : Spec.event_queue := by
  intro lim q e
  dsimp only
  refine ⟨(q.offerRaw e).1.bounded, ?_⟩
  unfold BoundedQueue.offerRaw
  split
  · simp
  · have scan := EventQueue.compact_spec [] (q.items.toList ++ [e])
    split
    next he =>
      rw [he] at scan
      exact ⟨rfl, rfl, scan⟩
    next zs he =>
      rw [he] at scan
      obtain ⟨ys,hm,rfl⟩ := scan
      refine ⟨?_, hm⟩
      obtain ⟨p,a,b,r,ha,_,h₁,h₂⟩ := hm
      simp only [Option.toList_none, List.append_nil]
      rw [h₁, h₂]
      simp [ha]

/-- Capacity never forces an app message out of storage. -/
theorem message_queue : Spec.message_queue := by
  intro lim μ q m
  refine ⟨(q.offer m).1.bounded, ?_⟩
  unfold BoundedQueue.offer
  split
  · simp
  · simp

/-- The two array slices have the requested length and concatenate to the original. -/
theorem message_drain : Spec.message_drain := by
  intro lim μ q
  have h := q.drain_spec lim.msgsPerFrame
  exact ⟨h.1, h.2, q.drainFrame.2.bounded⟩

end LeanGtk.Proofs
