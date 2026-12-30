import LeanGtk.Spec.Stability.DisplayBounds
import LeanGtk.Backend.X11.BatchHistory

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
  fun _ _ _ _ _ _ _ _ _ ok => let h := Sending.step_output ok
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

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

/-- A turn of the driver is a short write, a withdrawn claim or a step. -/
theorem partial_write_ordered : Spec.partial_write_ordered := by
  intro β σ μ ε ρ stop b next edge
  cases edge with
  | short wrote write exchange =>
    obtain ⟨_,_,same⟩ := Driver.XHost.Batch.retry write
    obtain ⟨x,out,off,left⟩ := same _
    exact .inl ⟨x,out,_,wrote,off,left⟩
  | withdraw mark inside start denied =>
    exact .inr (.inl ⟨_,mark,start,rfl,
      (ClaimSlot.withdrawn_batch _ _ (start ▸ Nat.le_of_lt inside)).1⟩)
  | step wrote write stable exchange go =>
    obtain ⟨_,_,_,fresh,step⟩ := Driver.XHost.Batch.advanced write go
    exact .inr (.inr ⟨_,_,wrote,(Driver.XHost.Batch.complete_queue write).1,fresh,step⟩)

/-- The setup request is checked, and so is every later output. -/
theorem partial_write_bounded : Spec.partial_write_bounded := by
  intro β σ μ ε ρ stop initial current opened fresh run
  have first : initial.out.display.size ≤ Limits.default.displayReply := by
    obtain ⟨s,⟨p,cfg,name,data,mode,now,ok⟩ | ⟨p,cfg,address,uid,name,data,mode,now,timeout,ok⟩ |
      ⟨profile,access,p,cfg,name,data,mode,now,ok⟩⟩ := opened
    · exact Sending.start_output ok
    · exact Sending.start_input_output ok
    · exact Sending.start_profile_output ok
  induction run with
  | start => exact ⟨first,.inl fresh⟩
  | more _ edge ih =>
    cases edge with
    | short wrote write exchange =>
      obtain ⟨_,_,same⟩ := Driver.XHost.Batch.retry write
      obtain ⟨_,out,_,left⟩ := same _
      rw [out]
      exact ⟨ih.1,.inr left⟩
    | withdraw mark inside start denied =>
      have size := (ClaimSlot.withdrawn_batch _ _ (start ▸ Nat.le_of_lt inside)).1
      exact ⟨Nat.le_trans (Nat.le_of_eq size) ih.1,.inr (Nat.lt_of_lt_of_eq inside size.symm)⟩
    | step wrote write stable exchange go =>
      obtain ⟨_,_,_,fresh,step⟩ := Driver.XHost.Batch.advanced write go
      exact ⟨(Sending.step_output step).1,.inl fresh⟩

/-- Only the write itself sets the deadline. The exchange in between cannot. -/
theorem partial_write_stall : Spec.partial_write_stall := by
  intro β σ μ ε ρ b stop time
  refine ⟨fun n sent keep ok => Driver.XHost.Batch.retry_deadline ok,fun d waits held late => ?_⟩
  cases ok : b.write 0 stop time with
  | error e => exact ⟨e,rfl⟩
  | ok out =>
    exfalso
    cases out with
    | retry =>
      obtain ⟨_,_,⟨h,_⟩ | ⟨_,same,early⟩⟩ := Driver.XHost.Batch.retry_deadline ok
      · rw [held] at h; simp at h
      · cases held.symm.trans same
        exact absurd early (Nat.not_lt.mpr late)
    | complete =>
      have := (Driver.XHost.Batch.complete_queue ok).1
      omega

/-- The budget of a read subtracts what is there. -/
theorem partial_write_reads : Spec.partial_write_reads :=
  fun _ _ _ _ _ s x out jobs time waits => (s.plan_read x out jobs time waits).2

/-- What the host is told to make belongs to a window, and what no window has it is told to close. -/
theorem shared_memory_bounded : Spec.shared_memory_bounded := by
  intro σ μ ε ρ lim s t held opened run live
  have h := Segments.holding opened run
  have now := h.1 live
  refine ⟨now.2.1,fun wire session => ?_⟩
  have own := h.2 live wire session
  have few := (now.2.2 wire session).1.1.segments
  exact ⟨own,few,fun ids once sub =>
    Nat.le_trans (once.length_le_of_subset fun id mem => own id (sub id mem)) few⟩

/-- The pool of a window is checked before its segments are named. -/
theorem released_segments_reported : Spec.released_segments_reported :=
  fun _ _ _ _ _ _ _ _ _ ok => X11.Multi.Kept.step_released ok

theorem shared_memory_step : Spec.shared_memory_step :=
  fun _ _ _ _ _ _ _ _ _ ok => (Sending.step_output ok).2.2.2

/-- Each upload of a plan needs a segment that is free. -/
theorem shared_memory_unanswered : Spec.shared_memory_unanswered := by
  intro lim
  constructor
  · intro share pool target ops here busy
    unfold Shm.Share.plan
    simp only [here]
    split
    · rfl
    rename_i ready
    cases ops with
    | nil => simp at ready
    | cons op ops =>
      have none : pool.plan target op = none := by
        unfold Shm.Pool.plan
        split
        · have missing : pool.slots.findIdx? (·.phase == .free) = none := by
            rw [List.findIdx?_eq_none_iff]
            intro slot mem
            simpa using busy slot mem
          simp [missing]
        · rfl
      simp [Shm.Pool.planAll,none]
  · exact fun s t o ops ok => MultiSession.State.prepare_ordinary ok

end LeanGtk.Proofs
