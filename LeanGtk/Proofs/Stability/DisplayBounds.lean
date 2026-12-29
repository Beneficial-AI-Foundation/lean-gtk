import LeanGtk.Spec.Stability.DisplayBounds

/-! # What waits for the X11 display (Plan.md §4.1 S-7, review/PLAN.md §7b) -/

namespace LeanGtk.Proofs
open X11 X11.Multi

/-- No session exists at the start, so every session of the run comes from a setup reply. -/
theorem display_changes_bounded : Spec.display_changes_bounded := by
  intro σ μ ε ρ lim s t reports opened run
  refine ⟨(Staging.run_within opened run).1,fun live wire present => ?_⟩
  have start : RandR.Link.Consistent s := by
    intro _ w found
    rw [(Staging.blank opened).2] at found
    contradiction
  exact (RandR.Link.turns_consistent start run live wire present).1.queues

/-- The application has a turn only when no change waits. -/
theorem display_changes_ordered : Spec.display_changes_ordered := by
  intro σ μ ε ρ lim b r ok
  exact (Staging.iteration_staged ok).2.imp id fun h => ⟨h.1,h.2.2⟩

/-- A frame is due twice, for its properties and for its pixels. -/
theorem display_changes_progress : Spec.display_changes_progress := by
  intro σ μ ε ρ lim b
  exact ⟨Staging.due_le b.1,fun r now ok => Staging.iteration_due now ok⟩

/-- Each packet is checked with the bytes before it. -/
theorem display_output_bounded : Spec.display_output_bounded :=
  fun _ _ _ _ _ _ _ _ _ ok => Sending.step_output ok

/-- The scheduler asks the application last. -/
theorem display_output_waits : Spec.display_output_waits :=
  fun _ _ _ _ _ _ _ live ordinary ok => Sending.iteration_waits live ordinary ok

-- A loop that never stops early, and a relation of its state before and after some items.
private theorem looped {α β : Type} (R : List α → β → β → Prop) (f : α → β → Result (ForInStep β))
    (nil : ∀ b, R [] b b)
    (step : ∀ a b x, f a b = .ok x → ∃ c, x = .yield c ∧ ∀ xs d, R xs c d → R (a :: xs) b d) :
    ∀ (xs : List α) (b c : β), forIn xs b f = .ok c → R xs b c
  | [],b,c,ok => by cases ok; exact nil b
  | a :: xs,b,c,ok => by
    simp only [List.forIn_cons,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i x now
    obtain ⟨m,rfl,more⟩ := step a b x now
    exact more _ _ (looped R f nil step xs m c ok)

private theorem chunk_pixels {lim : Limits} {t : Present.Target} {op : PresentOp}
    {cs : Array Present.Chunk} {i : Nat} (covers : Present.Covers lim t op cs i) :
    (cs.toList.map fun c => Spec.pixelBytes (c.request t)).sum ≤ 4*i := by
  induction covers with
  | empty => exact Nat.zero_le _
  | push _ _ _ slice _ ih =>
    simp only [Array.toList_push,List.map_append,List.map_cons,List.map_nil,List.sum_append,
      List.sum_cons,List.sum_nil,Spec.pixelBytes,Present.Chunk.request,slice,ByteArray.size_extract] at ih ⊢
    omega

/-- The areas are added up first, and the packets of a rectangle together have its area. -/
theorem frame_pixels_bounded : Spec.frame_pixels_bounded := by
  intro lim target pending ops requests ok
  unfold Session.frameRequests at ok
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok
  · cases ok; exact Nat.zero_le _
  split at ok
  · contradiction
  split at ok <;> try contradiction
  rename_i sums areas
  split at ok <;> try contradiction
  rename_i rev packets
  cases ok
  rw [← Array.forIn_toList] at areas packets
  have area := looped (fun xs (b c : Nat × Nat) =>
      b.2 + (xs.map Present.area).sum ≤ c.2 ∧ (b.2 ≤ lim.side*lim.side → c.2 ≤ lim.side*lim.side))
    _ (fun b => ⟨by simp,id⟩) (by
      intro op b x now
      repeat' split at now
      all_goals first
        | contradiction
        | (cases now
           refine ⟨_,rfl,fun xs d h => ⟨?_,fun _ => h.2 (by dsimp only; omega)⟩⟩
           have := h.1
           simp only [List.map_cons,List.sum_cons] at this ⊢
           omega)) _ _ _ areas
  have bytes := looped (fun xs (b c : List Wire.GraphicsRequest) =>
      (c.map Spec.pixelBytes).sum ≤ (b.map Spec.pixelBytes).sum + 4*(xs.map Present.area).sum)
    _ (fun b => by simp) (by
      intro op b x now
      split at now <;> try contradiction
      rename_i cs encoded
      split at now <;> try contradiction
      rename_i c all
      cases now
      refine ⟨_,rfl,fun xs d h => ?_⟩
      rw [← Array.forIn_toList] at all
      have one := looped (fun xs (b c : List Wire.GraphicsRequest) => (c.map Spec.pixelBytes).sum =
          (b.map Spec.pixelBytes).sum + (xs.map fun c => Spec.pixelBytes (c.request target)).sum)
        _ (fun b => by simp) (by
          intro chunk b x now
          cases now
          refine ⟨_,rfl,fun xs d h => ?_⟩
          simp only [List.map_cons,List.sum_cons] at h ⊢
          omega) _ _ _ all
      have few := chunk_pixels (Present.encode_covers _ _ _ _ encoded).2
      simp only [List.map_cons,List.sum_cons] at h ⊢
      omega) _ _ _ packets
  have small := area.2 (Nat.zero_le _)
  have sum := area.1
  simp only [List.map_nil,List.sum_nil,Nat.zero_add] at sum bytes
  rw [List.map_reverse,List.sum_reverse]
  omega

end LeanGtk.Proofs
