import LeanGtk.Spec.Correctness.MacMergeLoop

/-! # Proofs about the AppKit loop and the input that waits (Plan.md §4.1 S-7, §4.6 H-3, H-9)

What concerns one turn is proved next to `perform`, in `Backend/Mac/Loop.lean`.
-/

namespace LeanGtk.Proofs
open Backend Mac Mac.Loop Spec.MacMergeLoop

section
variable {σ μ ε ρ τ ω : Type} {lim : Limits}

/-- Reading on from a queue does the steps of `Merge.run`. The number of steps is enough. -/
private theorem readOn_feeds {ops : Ops (EStateM Error ω) μ ε ρ τ} {waiting : ω → List ByteArray}
    (feeds : Feeds ops waiting) (n : Nat) (h k : Merge.Held) (left : Option ByteArray) (u v : ω)
    (enough : lim.eventQueue ≤ h.count + n) (ok : readOn lim (ops.next 0) h n u = .ok (k,left) v) :
    ∃ front, waiting u = front ++ (left.toList ++ waiting v) ∧
      front.foldlM (Merge.Held.add? lim) h = some k ∧ k.count = h.count + front.length ∧
      h.run lim (waiting u) = k.record :: Merge.run lim (left.toList ++ waiting v) := by
  induction n generalizing h u with
  | zero =>
    cases ok
    refine ⟨[],rfl,rfl,rfl,?_⟩
    cases e : waiting v with
    | nil => rfl
    | cons b rest =>
      have full : k.add? lim b = none := by
        unfold Merge.Held.add?
        exact ite_eq_right (by omega)
      exact Merge.Held.run_none full rest
  | succ n ih =>
    simp only [readOn,bind,EStateM.bind,pure] at ok
    cases e : waiting u with
    | nil =>
      obtain ⟨x,next,empty⟩ := feeds.none 0 u e
      simp only [next] at ok
      cases ok
      exact ⟨[],by simp [empty],rfl,rfl,by simp [empty,Merge.run,Merge.Held.run]⟩
    | cons b rest =>
      obtain ⟨x,next,after⟩ := feeds.some 0 u b rest e
      simp only [next] at ok
      cases a : h.add? lim b with
      | none =>
        simp only [a] at ok
        cases ok
        exact ⟨[],by simp [after],rfl,rfl,by simpa [after] using Merge.Held.run_none a rest⟩
      | some g =>
        simp only [a] at ok
        have one := (Merge.Held.add?_eq.1 a).2.2
        obtain ⟨front,split,all,count,run⟩ := ih g x (by omega) ok
        rw [after] at split run
        exact ⟨b :: front,by simp [split],by simp [List.foldlM_cons,a,all],by simp; omega,
          (Merge.Held.run_some a rest).trans run⟩

/-- One wait: the group of the record that it reads, and what still waits. -/
private theorem read_feeds {ops : Ops (EStateM Error ω) μ ε ρ τ} {waiting : ω → List ByteArray}
    (feeds : Feeds ops waiting) (s : State σ μ ε ρ τ lim) (ms : UInt32) (u v : ω) (got : Reading)
    (ok : s.read ops ms u = .ok got v) :
    (got.record = none ∧ got.ahead = none ∧ got.count = 1 ∧ inbox waiting s u = [] ∧ waiting v = []) ∨
    ∃ r group, got.record = some r ∧ Merged lim r group ∧ got.count = group.length ∧
      inbox waiting s u = group ++ (got.ahead.toList ++ waiting v) ∧
      (s.mergeInput = true →
        Merge.run lim (inbox waiting s u) = r :: Merge.run lim (got.ahead.toList ++ waiting v)) ∧
      (s.mergeInput = false → group = [r]) := by
  -- What is done with the first record, wherever it came from.
  have go : ∀ b (x : ω), inbox waiting s u = b :: waiting x →
      (if s.mergeInput && merges lim b then do
        let (held,ahead) ← readOn lim (ops.next 0) (.start b) (lim.eventQueue-1)
        return ⟨held.record,ahead,held.count⟩
      else return {record := b} : EStateM Error ω Reading) x = .ok got v →
      ∃ r group, got.record = some r ∧ Merged lim r group ∧ got.count = group.length ∧
        inbox waiting s u = group ++ (got.ahead.toList ++ waiting v) ∧
        (s.mergeInput = true →
          Merge.run lim (inbox waiting s u) = r :: Merge.run lim (got.ahead.toList ++ waiting v)) ∧
        (s.mergeInput = false → group = [r]) := by
    intro b x all ok
    split at ok
    next on =>
      simp only [bind,EStateM.bind,pure,EStateM.pure] at ok
      split at ok
      next k _ read =>
        obtain ⟨held,left⟩ := k
        cases ok
        have start : (Merge.Held.start b).count = 1 := rfl
        obtain ⟨front,split,all',count,run⟩ := readOn_feeds feeds _ _ _ _ _ _ (by omega) read
        refine ⟨held.record,b :: front,rfl,⟨b,front,held,rfl,all',rfl⟩,by simp; omega,?_,fun _ => ?_,
          fun off => by simp [off] at on⟩
        · rw [all,split]; rfl
        · rw [all]; exact run
      next => contradiction
    next no =>
      cases ok
      refine ⟨b,[b],rfl,⟨b,[],.start b,rfl,rfl,rfl⟩,rfl,all,fun on => ?_,fun _ => rfl⟩
      have other : Merge.kind lim b = .other := by simpa [on,merges] using no
      rw [all]
      change (Merge.Held.start b).run lim (waiting v) = b :: Merge.run lim (waiting v)
      cases waiting v with
      | nil => rfl
      | cons c rest =>
        refine Merge.Held.run_none ?_ rest
        unfold Merge.Held.add?
        split
        · rw [show (Merge.Held.start b).record = b from rfl,Merge.join?_other other]; rfl
        · rfl
  cases a : s.ahead with
  | some b =>
    refine .inr (go b u (by simp [inbox,a]) ?_)
    simpa only [State.read,a,pure_bind] using ok
  | none =>
    simp only [State.read,a,bind,EStateM.bind] at ok
    cases e : waiting u with
    | nil =>
      obtain ⟨x,next,empty⟩ := feeds.none ms u e
      simp only [next] at ok
      cases ok
      exact .inl ⟨rfl,rfl,rfl,by simp [inbox,a,e],empty⟩
    | cons b rest =>
      obtain ⟨x,next,after⟩ := feeds.some ms u b rest e
      simp only [next] at ok
      exact .inr (go b x (by simp [inbox,a,e,after]) ok)

end

/-- Proof of `Spec.mac_loop_merges`. -/
theorem mac_loop_merges : Spec.mac_loop_merges := by
  intro σ μ ε ρ τ ω lim ops service transfer accessibility surfaces s n w v
  constructor
  · intro t u ms resume now p h
    obtain ⟨got,x,sample,next,read,clock,went,_,ahead,_⟩ :=
      perform_read ops service transfer accessibility surfaces s n w u v t ms resume now p h
    exact ⟨got,x,sample,next,read,clock,went,ahead⟩
  intro waiting handed came feeds turns
  induction turns with
  | none s w => exact ⟨⟨[],rfl,nofun,by simp,rfl⟩,fun _ _ => rfl,fun _ => by simp⟩
  | @read s n l w u x v z t ms resume got handed came now p did turn rest ih =>
    obtain ⟨got',x',sample,next,read,clock,_,on,ahead,merged⟩ :=
      perform_read ops service transfer accessibility surfaces s n w u v t ms resume now p turn
    rw [did] at read
    cases read
    have before : inbox waiting s u = inbox waiting s w := by simp only [inbox,feeds.now _ _ _ now]
    have after : inbox waiting n v = got.ahead.toList ++ waiting x := by
      simp only [inbox,feeds.now _ _ _ clock,ahead]
    obtain ⟨⟨groups,firsts,good,all,count⟩,yes,no⟩ := ih
    rw [after] at all yes no
    rw [on] at yes no
    have one := read_feeds feeds s ms u x got did
    rw [before] at one
    rcases one with ⟨record,left,single,empty,over⟩ | ⟨r,group,record,stands,size,split,run,alone⟩
    · simp only [left,over,Option.toList_none,List.append_nil] at all yes no
      simp only [record,empty,Option.toList_none,List.nil_append]
      exact ⟨⟨groups,firsts,good,all,by rw [count,merged,single]; rfl⟩,yes,no⟩
    · have some_ : 0 < group.length := by obtain ⟨_,_,_,rfl,_⟩ := stands; simp
      simp only [record,Option.toList_some,List.singleton_append]
      refine ⟨⟨(r,group) :: groups,by simp [firsts],?_,?_,?_⟩,fun m c => ?_,fun m => ?_⟩
      · intro g mem
        rcases List.mem_cons.1 mem with rfl | mem
        · exact stands
        · exact good g mem
      · rw [split,List.append_assoc,all]; simp
      · simp only [List.length_cons,List.flatMap_cons,List.length_append]
        omega
      · rw [run m,yes m c]; rfl
      · rw [split,alone m,List.append_assoc,no m]; rfl
  | @other s n l w u v z t act handed more came now p not turn joined rest ih =>
    obtain ⟨on,ahead,merged⟩ :=
      perform_ahead ops service transfer accessibility surfaces s n w u v t act now p not turn
    have after : inbox waiting n v = inbox waiting s w ++ more := by
      simp only [inbox,ahead,joined,List.append_assoc]
    rw [after,on,merged] at ih
    obtain ⟨⟨groups,firsts,good,all,count⟩,yes,no⟩ := ih
    refine ⟨⟨groups,firsts,good,by rw [← List.append_assoc]; exact all,count⟩,fun m c => ?_,
      fun m => by rw [← List.append_assoc]; exact no m⟩
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.1 c
    simpa using yes m rfl

/-- Proof of `Spec.mac_loop_ahead`. -/
theorem mac_loop_ahead : Spec.mac_loop_ahead := by
  constructor
  · intro σ μ ε ρ τ lim m _ _ ops s b has
    refine ⟨fun ms => by simp only [State.read,has],fun no ms => ?_⟩
    have skip : (s.mergeInput && merges lim b) = false := by
      rcases no with off | other
      · simp [off]
      · simp [merges,other]
    simp only [State.read,has,skip,pure_bind,Bool.false_eq_true,↓reduceIte]
  · intro σ μ ε ρ τ ω lim ops s b has
    refine ⟨fun ms u got v ok => s.read_first ops ms b has u v got ok,?_⟩
    intro service transfer accessibility surfaces n w u v t act now p no h
    exact (perform_ahead ops service transfer accessibility surfaces s n w u v t act now p no h).2.1.trans has

/-- Proof of `Spec.mac_loop_unmerged`. -/
theorem mac_loop_unmerged : Spec.mac_loop_unmerged := by
  refine ⟨fun _ _ _ _ _ _ p cfg mode services s h => start_ahead p cfg mode services s h,?_,?_⟩
  · intro σ μ ε ρ τ lim m _ _ ops service transfer accessibility surfaces s off empty
    exact performWith_congr _ _ ops s service transfer accessibility surfaces
      fun t ms resume p => s.wait_one ops off empty t ms resume p
  · intro σ μ ε ρ τ ω lim ops service transfer accessibility surfaces s n w v off empty h
    have clock : ∃ t u, ops.now w = .ok t u := by
      cases now : ops.now w with
      | ok t u => exact ⟨t,u,rfl⟩
      | error => simp only [perform,performWith,bind,EStateM.bind,EStateM.run,now] at h; cases h
    obtain ⟨t,u,now⟩ := clock
    cases p : s.plan t with
    | error => simp only [perform,performWith,bind,EStateM.bind,EStateM.run,now,p] at h; cases h
    | ok act =>
      by_cases wait : ∃ ms resume, act = .poll ms resume
      · obtain ⟨ms,resume,rfl⟩ := wait
        obtain ⟨got,x,sample,next,read,_,_,on,ahead,merged⟩ :=
          perform_read ops service transfer accessibility surfaces s n w u v t ms resume now p h
        have none_ : got.ahead = none ∧ got.count = 1 := by
          simp only [State.read,empty,off,Bool.false_and,Bool.false_eq_true,↓reduceIte,bind,EStateM.bind,pure] at read
          repeat' split at read
          all_goals first
            | contradiction
            | (cases read; exact ⟨rfl,rfl⟩)
        exact ⟨on.trans off,ahead.trans none_.1,by rw [merged,none_.2]; rfl⟩
      · have k := perform_ahead ops service transfer accessibility surfaces s n w u v t act now p
          (fun ms resume e => wait ⟨ms,resume,e⟩) h
        exact ⟨k.1.trans off,k.2.1.trans empty,k.2.2⟩

end LeanGtk.Proofs
