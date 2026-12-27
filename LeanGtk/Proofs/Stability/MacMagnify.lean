import LeanGtk.Spec.Stability.MacMagnify

/-! # The pinch gesture on macOS (Plan.md §4.6 H-3, §4.10 B-1, B-6) -/

namespace LeanGtk.Proofs
open Mac

private theorem same_record {r other : Magnify.Report} (h : other.record = r.record) : other = r := by
  have a := (Magnify.decode_iff .default r.record r).2 ⟨rfl,by decide⟩
  have b := (Magnify.decode_iff .default r.record other).2 ⟨h.symm,by decide⟩
  rw [a] at b
  exact (Except.ok.inj b).symm

/-- The decoder compares the whole record. -/
theorem mac_magnify_record : Spec.mac_magnify_record := by
  intro lim b
  refine ⟨fun r => Service.decode_magnify lim b r,fun r => ⟨r.record_size,r.record_start,fun _ => same_record⟩,?_⟩
  intro h
  simp [Service.optional,h]

/-- The other readers look at the first bytes. -/
theorem mac_magnify_only : Spec.mac_magnify_only := by
  refine ⟨fun lim b e h m => ?_,fun lim b other r h => ?_,fun lim r => ?_⟩
  · have plain := Service.decode_event h
    refine ⟨plain m,fun mem => ?_⟩
    have alone : ∀ x : RawEvent, x = e.raw → RawEvent.magnify m ≠ x := fun _ same is => plain m (same ▸ is.symm)
    unfold Ime.keyEvents Event.events at mem
    repeat' split at mem
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at mem
    all_goals exact alone _ rfl mem
  · obtain ⟨rfl,_⟩ := (Service.decode_magnify lim b r).1 h
    exact other r.record_start
  · have start := r.record_start
    have size := r.record_size
    obtain ⟨rest,tag⟩ := r.record_tag "AppKit files"
    have full : Service.fullScreen? r.record = none := by
      cases h : Service.fullScreen? r.record with
      | none => rfl
      | some on =>
        rw [(Service.fullScreen?_eq _ on).1 h] at start
        have first := congrArg (fun b => b.data[0]?) start
        cases on <;> simp [Service.fullScreenRecord,ByteArray.data_extract] at first
    refine ⟨?_,?_,?_,?_⟩
    · simp [Files.notice?,size,tag,bind,Except.bind,pure,Except.pure]
    · rw [Ime.isText,start]; rfl
    · rw [Service.isAction,start]; rfl
    · exact full

private theorem events_phases (lim : Limits) (r : Magnify.Report) :
    (r.events lim).filterMap (fun e => (Spec.MacMagnify.pinch? e).map (·.phase)) = Magnify.phases r.phase := by
  rw [← r.samples_phases,Magnify.Report.events,List.filterMap_map]
  exact List.filterMap_eq_map ▸ rfl

/-- A table of the bits. -/
theorem mac_magnify_phases : Spec.mac_magnify_phases := by
  intro lim r
  refine ⟨?_,fun e mem => ⟨r.events_ok lim e mem,?_⟩,?_⟩
  · have n := congrArg List.length r.samples_phases
    rw [List.length_map] at n
    rw [Magnify.Report.events,List.length_map,n,Magnify.phases_cases]
    cases Magnify.last? r.phase <;> simp <;> repeat' split
    all_goals simp
  · obtain ⟨m,inside,rfl⟩ := List.mem_map.1 mem
    exact ⟨m,r.samples_place m inside,rfl⟩
  · rw [events_phases,Magnify.phases_cases]
    simp only [Magnify.begins,Magnify.last?,bne_iff_ne]
    congr 1
    · repeat' split
      all_goals simp_all
    · repeat' split
      all_goals simp_all

private theorem factor_clamp (lim : Limits) (m : MagnifyEvent) (lo : -32768 ≤ m.change)
    (hi : m.change ≤ 65536) (live : m.phase ≠ .cancelled ∨ m.change = 0) :
    (Spec.MacMagnify.pinch? (RawEvent.clamp lim (.magnify m))).map (·.factor) =
      some (1 + (m.change : Rat) / 65536) := by
  have same : m.bounded = m := m.bounded_same ⟨lo,hi,fun c => live.resolve_left (· c)⟩
  simp only [RawEvent.clamp,Spec.MacMagnify.pinch?,Option.map_some,MagnifyEvent.factor,same]

private theorem report_factor (lim : Limits) (r : Magnify.Report) (lo : -32768 ≤ r.change.toInt)
    (hi : r.change.toInt ≤ 65536) (some' : r.phase ≠ 32)
    (live : r.phase &&& 16 ≠ 0 → r.phase &&& 1 ≠ 0) (rest : Rat) :
    ((r.events lim).filterMap fun e => (Spec.MacMagnify.pinch? e).map (·.factor)).foldr (· * ·) rest =
      (1 + (r.change.toInt : Rat) / 65536) * rest := by
  have split' : ∃ p more, Magnify.phases r.phase = p :: more ∧ p ≠ .cancelled ∧ more.length ≤ 1 := by
    rw [Magnify.phases]
    by_cases b : r.phase &&& 1 = 0
    · have c : r.phase &&& 16 = 0 := Decidable.not_not.1 fun c => live c b
      by_cases e : r.phase &&& 8 = 0
      · exact ⟨.changed,[],by simp [Magnify.begins,Magnify.last?,b,c,e,some'],by decide,by decide⟩
      · exact ⟨.ended,[],by simp [Magnify.begins,Magnify.last?,b,c,e],by decide,by decide⟩
    · refine ⟨.began,(Magnify.last? r.phase).toList,by simp [Magnify.begins,b],by decide,?_⟩
      cases Magnify.last? r.phase <;> simp
  obtain ⟨p,more,eq,alive,few⟩ := split'
  have first := factor_clamp lim ⟨p,r.place,r.change.toInt⟩ lo hi (.inl alive)
  have still (q : MagnifyPhase) := factor_clamp lim ⟨q,r.place,0⟩ (by simp) (by simp) (.inr rfl)
  have samples : r.samples = ⟨p,r.place,r.change.toInt⟩ :: more.map fun q => ⟨q,r.place,0⟩ := by
    rw [r.samples_eq,eq]
  rcases more with _ | ⟨q,_ | ⟨_,_⟩⟩
  · simp [Magnify.Report.events,samples,first]
  · simp only [Magnify.Report.events,samples,List.map_cons,List.map_nil,List.filterMap_cons,first,still q,
      List.filterMap_nil,List.foldr_cons,List.foldr_nil]
    grind
  · simp at few

/-- One record at a time. -/
theorem mac_magnify_factor : Spec.mac_magnify_factor := by
  intro lim reports all
  induction reports with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨lo,hi,some',live⟩ := all r (by simp)
    rw [List.flatMap_cons,List.filterMap_append,List.foldr_append,ih fun x m => all x (by simp [m]),
      report_factor lim r lo hi some' live]
    rfl

private theorem run_one (lim : Limits) (v : Validator.State) (e : RawEvent) :
    Validator.run lim v [e] = Validator.step lim v e := by
  change Validator.Batch.mk _ ((Validator.step lim v e).events.reverseAux []).reverse = _
  rw [List.reverseAux_eq,List.append_nil,List.reverse_reverse]

private theorem cancel_twice (lim : Limits) (p : Point) (change : Int) :
    RawEvent.clamp lim (RawEvent.clamp lim (.magnify ⟨.cancelled,p,change⟩)) =
      RawEvent.clamp lim (.magnify ⟨.cancelled,p,0⟩) := by
  have twice := RawEvent.clamp_pointer lim ⟨.move,p,{},none⟩
  simp only [RawEvent.clamp,RawEvent.pointer.injEq,PointerEvent.mk.injEq] at twice
  simp only [RawEvent.clamp,MagnifyEvent.bounded,reduceIte,twice]

/-- The validator drops an end that belongs to no gesture. -/
theorem mac_magnify_cancel : Spec.mac_magnify_cancel := by
  intro lim v r phase
  have one : r.events lim = [RawEvent.clamp lim (.magnify ⟨.cancelled,r.place,r.change.toInt⟩)] := by
    have eq : Magnify.phases r.phase = [.cancelled] := by rw [phase]; decide
    simp [Magnify.Report.events,r.samples_eq,eq]
  have zero := cancel_twice lim r.place r.change.toInt
  rw [one]
  dsimp only
  rw [run_one,Validator.step,zero]
  rcases v with ⟨held,inside,last,_ | p⟩ <;>
    simp [RawEvent.clamp,RawEvent.resets,Validator.State.Allows,Validator.State.refuse,Validator.State.advance,
      MagnifyPhase.last,MagnifyEvent.bounded]

/-- By the turns of the backend. -/
theorem mac_magnify_given : Spec.mac_magnify_given := by
  intro σ μ ε ρ lim s
  refine ⟨fun r ready room => ?_,fun e rest free left => Backend.step_left s e rest free left⟩
  refine Backend.step_magnify s _ r ready ((Service.decode_magnify lim _ r).2 ⟨rfl,room⟩) ?_
  rw [Service.isAction,r.record_start]
  rfl

end LeanGtk.Proofs
