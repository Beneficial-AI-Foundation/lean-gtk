import LeanGtk.Spec.Security.SecureActions

/-! # Secure dwell across presentation changes (Plan.md §4.6 H-8) -/

namespace LeanGtk.Proofs

open SecureAction

variable {μ : Type} {lim : Limits}

private theorem geometry {x : Sample μ lim} {o : Lifecycle.Owner}
    (h : candidate x.ctx x.point = some o) (shown : Pictured x.ctx.root o.id) : Spec.SecureAt x o := by
  unfold candidate at h
  split at h
  · contradiction
  next p hp =>
    dsimp only at h
    split at h
    · contradiction
    next t hit =>
      split at h
      · rename_i accepts
        simp only [Bool.and_eq_true] at accepts
        rw [HitTarget.frontToBack_eq, List.find?_eq_some_iff_append] at hit
        obtain ⟨_,a,b,e,hb⟩ := hit
        have id : t.id = o.id := by
          unfold Lifecycle.owner? at h
          split at h
          · cases h; rfl
          · contradiction
        refine ⟨p,t,b.reverse,a.reverse,hp,?_,
          (HitTarget.accepts_iff _ _ _).mp accepts.1.1,?_,id,h,shown⟩
        · simpa using congrArg List.reverse e
        · intro later hl
          simpa using hb later (List.mem_reverse.mp hl)
      · contradiction

private theorem recorded (rev : List (Sample μ lim)) (o : Lifecycle.Owner) (start : Nat)
    (h : (run rev.reverse).dwell = some (o,start)) :
    ∃ pre first rest, rev.reverse = pre ++ first :: rest ∧ first.time = start ∧
      ∀ x ∈ first :: rest, Spec.SecureAt x o ∧ start ≤ x.time ∧ x.time ≤ (run rev.reverse).last := by
  induction rev generalizing o start with
  | nil => contradiction
  | cons z rev ih =>
    have last : (run (z :: rev).reverse).last = z.time := by
      simp [run, observe]
      repeat' first | rfl | split
    rw [last]
    rw [List.reverse_cons]
    simp only [List.reverse_cons, run, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    change (observe (run rev.reverse) z.ctx z.time z.point).dwell = _ at h
    unfold observe at h
    split at h
    · contradiction
    next current hc =>
      have both := Option.filter_eq_some_iff.mp hc
      have ok := geometry (x := z) both.1 (of_decide_eq_true both.2)
      have fresh : ∃ (pre : List (Sample μ lim)) (first : Sample μ lim) (rest : List (Sample μ lim)),
          rev.reverse ++ [z] = pre ++ first :: rest ∧ first.time = z.time ∧
          ∀ x ∈ first :: rest, Spec.SecureAt x current ∧ z.time ≤ x.time ∧ x.time ≤ z.time :=
        ⟨rev.reverse,z,[],rfl,rfl,by simpa using ok⟩
      split at h
      next prev beginTime old =>
        split at h
        next he =>
          cases h
          obtain ⟨rfl,le⟩ := he
          obtain ⟨pre,first,rest,split,stamp,all⟩ := ih _ _ old
          have low := (all first (by simp)).2.2
          refine ⟨pre,first,rest ++ [z],by rw [split,List.append_assoc,List.cons_append],stamp,?_⟩
          intro x hx
          rw [← List.cons_append] at hx
          rcases List.mem_append.mp hx with left | right
          · obtain ⟨atX,a,b⟩ := all x left
            exact ⟨atX,a,Nat.le_trans b le⟩
          · obtain rfl := List.mem_singleton.mp right
            exact ⟨ok,by omega,Nat.le_refl _⟩
        next => cases h; exact fresh
      next => cases h; exact fresh

/-- The start that the monitor keeps is the time of the first sample of the rest. -/
theorem secure_press_start (xs : List (Sample μ lim)) (ctx : Grab.Context μ lim) (time target p)
    (ok : permit (run xs) ctx time target p) :
    ∃ o pre first rest, (run xs).dwell = some (o,first.time) ∧ target.id = o.id ∧
      Spec.SecureAt ⟨ctx,time,some p⟩ o ∧
      xs = pre ++ first :: rest ∧ first.time + lim.secureDelay ≤ time ∧
      ∀ x ∈ first :: rest, Spec.SecureAt x o ∧ first.time ≤ x.time ∧ x.time ≤ time := by
  unfold permit at ok
  split at ok
  · contradiction
  next o start hs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨le,delay⟩,id⟩,_⟩,hit⟩,over⟩ := ok
    have shown : Pictured ctx.root o.id := id ▸ ((clear_iff ..).mp over).2
    have hh := recorded xs.reverse o start (by simpa using hs)
    rw [List.reverse_reverse] at hh
    obtain ⟨pre,first,rest,split,rfl,all⟩ := hh
    refine ⟨o,pre,first,rest,hs,id,geometry hit shown,split,delay,?_⟩
    intro x hx
    obtain ⟨atX,a,b⟩ := all x hx
    exact ⟨atX,a,Nat.le_trans b le⟩

/-- Recover the full qualifying suffix and check the final press independently. -/
theorem secure_press : Spec.secure_press := by
  intro μ lim xs ctx time target p hp
  obtain ⟨o,pre,first,rest,_,all⟩ := secure_press_start xs ctx time target p hp
  exact ⟨o,pre,first,rest,all⟩

/-- The last test of `permit`. -/
theorem secure_uncovered : Spec.secure_uncovered :=
  fun _ _ _ _ _ _ _ ok => permit_clear ok

/-- No press can inherit an old generation's qualifying interval. -/
theorem secure_replacement : Spec.secure_replacement := by
  intro μ lim s ctx time target p o start h changed
  apply Bool.eq_false_iff.mpr
  intro hp
  simp only [permit,h,Bool.and_eq_true,beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨_,id⟩,_⟩,hit⟩,over⟩ := hp
  obtain ⟨_,t,_,_,_,_,_,_,tid,live,_⟩ :=
    geometry (x := ⟨ctx,time,some p⟩) hit (id ▸ ((clear_iff ..).mp over).2)
  exact changed (by rw [id,← tid]; exact live)

end LeanGtk.Proofs
