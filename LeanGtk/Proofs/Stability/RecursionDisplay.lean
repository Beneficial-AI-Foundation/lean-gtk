import LeanGtk.Spec.Stability.RecursionDisplay

/-! # Proofs of the rounds between a program and a display (Plan.md §4.1 S-4, S-7, review/PLAN.md §7c) -/

namespace LeanGtk.Proofs

section
open X11.Shm

private def free (slots : List Slot) : Nat := slots.countP (·.phase == .free)

private theorem busy_less {slots : List Slot} {f : Slot → Phase} (only : ∀ s ∈ slots, f s = .free → s.phase = .free)
    {s : Slot} (mem : s ∈ slots) (was : s.phase = .free) (now : f s ≠ .free) :
    free (slots.map fun s => {s with phase := f s}) + 1 ≤ free slots := by
  induction slots with
  | nil => simp at mem
  | cons x xs ih =>
    have rest : free (xs.map fun s => {s with phase := f s}) ≤ free xs := by
      unfold free
      rw [List.countP_map]
      exact List.countP_mono_left fun y hy h => by
        simpa using only y (by simp [hy]) (by simpa using h)
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [free,was,now] at *
      omega
    · have more := ih (fun y hy => only y (by simp [hy])) mem
      by_cases h : f x = .free
      · have := only x (by simp) h
        simp only [free,List.map_cons,List.countP_cons,List.countP_map] at *
        simp only [h,this,BEq.rfl,↓reduceIte]
        omega
      · simp only [free,List.map_cons,List.countP_cons,List.countP_map] at *
        simp [h]
        omega

private theorem plan_free {lim : Limits} (t : X11.Present.Target) (ops : List PresentOp) :
    ∀ (p : Pool lim) us, p.planAll t ops = some us → us.length = ops.length ∧ ops.length ≤ free p.slots := by
  induction ops with
  | nil => intro p us h; cases h; simp
  | cons op ops ih =>
    intro p us h
    rw [Pool.planAll] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest,hr,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨same,most⟩ := ih _ _ hr
    obtain ⟨_,_,s,at_,was,put⟩ := Pool.plan_ok hu
    have less := busy_less (f := fun s => if s.segment = u.put.segment then .busy 0 u.put.drawable else s.phase)
      (slots := p.slots) (fun s _ h => by split at h <;> simp_all) (List.mem_of_getElem? at_) was
      (by simp [put,putOf])
    have : free (p.commit u 0).slots + 1 ≤ free p.slots := less
    simp only [List.length_cons]
    omega

/-- Each upload takes a free segment, and the next one does not find it free. -/
theorem segment_plan_bounded : Spec.segment_plan_bounded := by
  intro lim p t ops
  have few : free p.slots ≤ p.slots.length := List.countP_le_length
  have count := p.count
  refine ⟨fun us h => ?_,?_⟩
  · have := plan_free t ops p us h
    exact ⟨this.1,by omega⟩
  · by_cases short : ops.length ≤ maxSegments + 1
    · rw [List.take_of_length_le short]
    · have none_ : ∀ ops : List PresentOp, maxSegments < ops.length → p.planAll t ops = none := by
        intro ops long
        cases h : p.planAll t ops with
        | none => rfl
        | some us => have := plan_free t ops p us h; omega
      rw [none_ ops (by omega),none_ _ (by simp; omega)]

end

section
open Mac.Loop

private theorem readOn_asks {lim : Limits} {ω : Type} {next : EStateM Error ω (Option ByteArray)} {asked : ω → Nat}
    (one : ∀ u r v, next u = .ok r v → asked v ≤ asked u + 1) (n : Nat) :
    ∀ h u r v, readOn lim next h n u = .ok r v → asked v ≤ asked u + n := by
  induction n with
  | zero => intro h u r v ok; cases ok; omega
  | succ n ih =>
    intro h u r v ok
    simp only [readOn,bind,EStateM.bind,pure] at ok
    split at ok <;> try contradiction
    rename_i got w first
    have a := one _ _ _ first
    cases got with
    | none => cases ok; omega
    | some b =>
      cases e : h.add? lim b with
      | some g =>
        simp only [e] at ok
        have := ih _ _ _ _ ok
        omega
      | none => simp only [e] at ok; cases ok; omega

/-- One call for the first record, and `readOn` makes at most one for each of its rounds. -/
theorem mac_wait_bounded : Spec.mac_wait_bounded := by
  intro σ μ ε ρ τ ω lim ops asked one s ms u got v ok
  have tail : ∀ b u v, (if s.mergeInput && merges lim b then do
        let (held,ahead) ← readOn lim (ops.next 0) (.start b) (lim.eventQueue-1)
        return ⟨held.record,ahead,held.count⟩
      else return {record := b} : EStateM Error ω Reading) u = .ok got v →
      asked v ≤ asked u + (lim.eventQueue - 1) := by
    intro b u v ok
    split at ok
    · simp only [bind,EStateM.bind,pure] at ok
      split at ok <;> try contradiction
      rename_i read
      cases ok
      exact readOn_asks (one 0) _ _ _ _ _ read
    · cases ok; omega
  simp only [State.read] at ok
  cases has : s.ahead with
  | some b =>
    simp only [has] at ok
    have := tail b u v ok
    omega
  | none =>
    simp only [has,bind,EStateM.bind] at ok
    split at ok <;> try contradiction
    rename_i first
    have a := one _ _ _ _ first
    split at ok
    · have := tail _ _ v ok
      omega
    · cases ok; omega

end

section
open Mac.Surfaces Wayland.Shm

private theorem absorb_few (lim : Limits) (w h : Nat) (d : Area) (m : Missed) (few : ∀ as, m = some as → as.length ≤ 16) :
    ∀ as, absorb lim w h d m = some as → as.length ≤ 16 := by
  intro as ok
  cases m with
  | none => contradiction
  | some ds =>
    simp only [absorb] at ok
    split at ok
    · exact few as ok
    · split at ok <;> try contradiction
      rename_i fits
      cases ok
      exact Nat.le_trans fits.1 (Nat.min_le_left ..)

/-- `areaCap` is at most 16. -/
theorem mac_areas_bounded : Spec.mac_areas_bounded := by
  refine ⟨by simp,fun lim p few => ⟨fun i d => ?_,fun d target => ?_,fun i as mem => ?_,by simpa using few⟩⟩
  · unfold Mac.Surfaces.Pool.areas
    cases h : absorb lim p.width p.height (band p.width p.height d) (p.slots[i]?.getD none) with
    | none => simp
    | some as =>
      refine absorb_few _ _ _ _ _ (fun as h => few as ?_) as h
      cases e : p.slots[i]? with
      | none => simp [e] at h
      | some m => simp [e] at h; exact h ▸ List.mem_of_getElem? e
  · have all : ∀ as, some as ∈ p.slots.map (absorb lim p.width p.height (band p.width p.height d)) → as.length ≤ 16 := by
      intro as mem
      obtain ⟨m,hm,e⟩ := List.mem_map.mp mem
      exact absorb_few _ _ _ _ _ (fun as h => few as (h ▸ hm)) as e
    intro as mem
    cases target with
    | none => exact all as mem
    | some i =>
      rcases List.mem_or_eq_of_mem_set mem with h | h
      · exact all as h
      · cases h; simp
  · rcases List.mem_or_eq_of_mem_set mem with h | h
    · exact few as h
    · contradiction

end

end LeanGtk.Proofs
