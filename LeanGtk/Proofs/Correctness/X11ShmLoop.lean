import LeanGtk.Spec.Correctness.X11ShmLoop
import LeanGtk.Proofs.Correctness.X11Shm

/-! # Shared-memory presentation in the loop, proofs (Plan.md §4.10 B-3, B-8, §4.3 R-10) -/

namespace LeanGtk.Proofs
open X11 X11.Wire X11.Shm Spec

variable {lim : Limits}

/- Puts in flight keep their slots busy, and planned uploads keep theirs free. -/
private structure Kept (p : Pool lim) (pending : List Upload) (reading : List (UInt32 × Nat)) :
    Prop where
  busy : ∀ r ∈ reading, ∃ s ∈ p.slots, s.segment = r.1 ∧ ∃ d, s.phase = .busy r.2 d
  free : ∀ u ∈ pending, ∃ s ∈ p.slots, s.segment = u.put.segment ∧ s.phase = .free
  apart : (pending.map fun u => u.put.segment).Nodup

private def Inv (s : Share lim) (reading : List (UInt32 × Nat)) : Prop :=
  match s.pool with
  | none => reading = [] ∧ s.pending = []
  | some p => Kept p s.pending reading

private theorem mem_update {p : Pool lim} {f : Slot → Phase} {s : Slot} (h : s ∈ p.slots) :
    Slot.mk s.segment (f s) ∈ (p.update f).slots := List.mem_map.mpr ⟨s,h,rfl⟩

/- A phase change that leaves free slots and unfinished busy slots alone keeps everything. -/
private theorem Kept.update {p : Pool lim} {us : List Upload} {reading rest : List (UInt32 × Nat)}
    (k : Kept p us reading) (f : Slot → Phase) (sub : ∀ r ∈ rest, r ∈ reading)
    (hb : ∀ r ∈ rest, ∀ s ∈ p.slots, s.segment = r.1 → ∀ d, s.phase = .busy r.2 d →
      f s = s.phase)
    (hf : ∀ s ∈ p.slots, s.phase = .free → f s = .free) : Kept (p.update f) us rest where
  busy r hr := by
    obtain ⟨s,hs,seg,d,ph⟩ := k.busy r (sub r hr)
    exact ⟨_,mem_update hs,seg,d,(hb r hr s hs seg d ph).trans ph⟩
  free u hu := by
    obtain ⟨s,hs,seg,ph⟩ := k.free u hu
    exact ⟨_,mem_update hs,seg,hf s hs ph⟩
  apart := k.apart

private theorem Kept.commit {p : Pool lim} {u : Upload} {us : List Upload}
    {reading : List (UInt32 × Nat)} (k : Kept p (u :: us) reading) (n : Nat) :
    Kept (p.commit u n) us ((u.put.segment,n) :: reading) := by
  obtain ⟨x,hx,xs,xf⟩ := k.free u List.mem_cons_self
  have nd := List.nodup_cons.mp (List.map_cons ▸ k.apart)
  refine ⟨?_,?_,nd.2⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | old
    · exact ⟨_,mem_update hx,xs,u.put.drawable,by simp [xs]⟩
    · obtain ⟨s,hs,seg,d,ph⟩ := k.busy r old
      refine ⟨_,mem_update hs,seg,d,?_⟩
      have ne : s.segment ≠ u.put.segment := by
        intro eq
        rw [p.unique hs hx (eq.trans xs.symm),xf] at ph
        contradiction
      simp only [ne,↓reduceIte,ph]
  · intro v hv
    obtain ⟨s,hs,seg,ph⟩ := k.free v (List.mem_cons_of_mem _ hv)
    refine ⟨_,mem_update hs,seg,?_⟩
    have ne : s.segment ≠ u.put.segment := by
      intro eq
      exact nd.1 (List.mem_map.mpr ⟨v,hv,(seg.symm.trans eq)⟩)
    simp only [ne,↓reduceIte,ph]

private theorem plan_free {p : Pool lim} {t : Present.Target} {op : PresentOp} {u : Upload}
    (h : p.plan t op = some u) :
    ∃ s ∈ p.slots, s.segment = u.put.segment ∧ s.phase = .free := by
  obtain ⟨_,_,s,slot,free,eq⟩ := Pool.plan_ok h
  exact ⟨s,List.mem_of_getElem? slot,by rw [eq]; rfl,free⟩

private theorem planAll_free {t : Present.Target} : ∀ {ops : List PresentOp} {p : Pool lim}
    {us : List Upload}, p.planAll t ops = some us →
    (∀ u ∈ us, ∃ s ∈ p.slots, s.segment = u.put.segment ∧ s.phase = .free) ∧
    (us.map fun u => u.put.segment).Nodup
  | [],p,us,h => by cases h; simp
  | op :: ops,p,us,h => by
    simp only [Pool.planAll,bind,Option.bind,pure] at h
    split at h <;> try contradiction
    rename_i u first
    dsimp only at h
    split at h <;> cases h
    rename_i rest more
    obtain ⟨free,nd⟩ := planAll_free more
    -- A slot that is still free after the commit was free before, and is another one.
    have back : ∀ v ∈ rest, ∃ s ∈ p.slots, s.segment = v.put.segment ∧ s.phase = .free ∧
        s.segment ≠ u.put.segment := by
      intro v hv
      obtain ⟨s,hs,seg,ph⟩ := free v hv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
      dsimp only at seg ph
      split at ph
      · contradiction
      · exact ⟨x,hx,seg,ph,by assumption⟩
    refine ⟨?_,List.nodup_cons.mpr ⟨?_,nd⟩⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact plan_free first
      · obtain ⟨s,hs,seg,ph,_⟩ := back v hv
        exact ⟨s,hs,seg,ph⟩
    · intro mem
      obtain ⟨v,hv,eq⟩ := List.mem_map.mp mem
      obtain ⟨s,_,seg,_,ne⟩ := back v hv
      exact ne (seg.trans eq)

private theorem plan_parts {s t : Share lim} {target : Present.Target} {ops : List PresentOp}
    {us : List Upload} (h : s.plan target ops = some (t,us)) :
    ∃ p, s.pool = some p ∧ s.pending = [] ∧ p.planAll target ops = some us ∧
      t.pool = s.pool ∧ t.pending = us := by
  unfold Share.plan at h
  split at h <;> try contradiction
  rename_i p pool
  split at h <;> try contradiction
  rename_i cond
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨vs,planned,eq⟩ := h
  split at eq <;> cases eq
  simp only [Bool.or_eq_true,not_or,Bool.not_eq_true,Bool.not_eq_false',
    List.isEmpty_iff] at cond
  exact ⟨p,pool,cond.1.1.2,planned,rfl,rfl⟩

private theorem inv {s : Share lim} {reading : List (UInt32 × Nat)}
    (run : X11ShareRun lim s reading) : Inv s reading := by
  induction run with
  | empty => exact ⟨rfl,rfl⟩
  | @frame s reading _ w h ih =>
    unfold Share.frame
    split
    · cases hp : s.pool with
      | none => simp only [Inv,hp] at ih ⊢; exact ⟨rfl,ih.2⟩
      | some p => simp only [Inv,hp] at ih ⊢; exact ih
    split
    · cases hp : s.pool with
      | none => simp only [Inv,hp] at ih ⊢; exact ⟨rfl,ih.2⟩
      | some p => simp only [Inv,hp] at ih ⊢; exact ih
    · simp [Inv]
  | @attach s reading _ p handles _ ih =>
    unfold Share.attach
    split
    · rename_i cond
      simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,List.isEmpty_iff] at cond
      rw [Inv,cond.1] at ih
      show Kept p s.pending reading
      rw [ih.1,ih.2]
      exact ⟨by simp,by simp,by simp⟩
    · exact ih
  | plan _ ok ih =>
    obtain ⟨p,pool,_,planned,same,pending⟩ := plan_parts ok
    simp only [Inv,pool,same,pending] at ih ⊢
    exact ⟨ih.busy,(planAll_free planned).1,(planAll_free planned).2⟩
  | @put s t reading _ put serial ok ih =>
    unfold Share.put at ok
    split at ok <;> try contradiction
    rename_i p u rest pool pending
    split at ok <;> try contradiction
    rename_i eq
    cases ok
    simp only [Inv,pool,pending] at ih
    rw [← eq]
    exact ih.commit serial
  | refuse _ ih => exact ih
  | @abandon s reading _ ih =>
    unfold Share.abandon
    simp only [Inv] at ih ⊢
    split <;> rename_i pool <;> simp only [pool] at ih
    · exact ⟨ih.1,trivial⟩
    · exact ⟨ih.busy,by simp,by simp⟩
  | @response s reading _ serial failed ih =>
    unfold Share.response
    split
    · exact ih
    rename_i p pool
    simp only [Inv,pool] at ih
    split
    · rename_i q answer
      unfold Pool.response at answer
      split at answer <;> try contradiction
      cases answer
      refine ih.update _ (fun _ h => h) ?_ ?_
      · intro r _ s _ _ d ph; simp only [ph]
      · intro s _ ph; simp only [ph]
    · simpa only [Inv,Share.refuse,pool] using ih
  | @event s reading rest _ seq event still ih =>
    unfold Share.observe
    cases pool : s.pool with
    | none =>
      simp only [Inv,pool,Option.map_none] at ih ⊢
      refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun r hr => ?_,ih.2⟩
      have := (still r hr).1
      rw [ih.1] at this
      contradiction
    | some p =>
      simp only [Inv,pool,Option.map_some] at ih ⊢
      unfold Pool.observe
      split
      · rename_i c n hc hn
        refine ih.update _ (fun r h => (still r h).1) ?_ ?_
        · intro r hr s _ seg d ph
          refine ite_eq_right ?_
          intro done
          simp only [Slot.finishedBy,Bool.and_eq_true,beq_iff_eq] at done
          have same := done.1.2
          rw [ph] at same
          injection same with serial _
          exact (still r hr).2 p pool ⟨by rw [hn,serial],c,hc,done.1.1.symm.trans seg⟩
        · intro s _ ph; simp only [ph,ite_self]
      · exact ⟨fun r h => ih.busy r (still r h).1,ih.free,ih.apart⟩

/-- Proof of `Spec.x11_shm_loop_idle`. -/
theorem x11_shm_loop_idle : Spec.x11_shm_loop_idle := by
  intro lim s reading run
  have k := inv run
  refine ⟨?_,?_,?_⟩
  · intro u hu r hr eq
    cases pool : s.pool with
    | none => simp only [Inv,pool] at k; rw [k.1] at hr; contradiction
    | some p =>
      simp only [Inv,pool] at k
      obtain ⟨a,ha,as,d,busy⟩ := k.busy r hr
      obtain ⟨b,hb,bs,free⟩ := k.free u hu
      rw [p.unique ha hb (as.trans (eq.trans bs.symm)),free] at busy
      contradiction
  · cases pool : s.pool with
    | none => simp only [Inv,pool] at k; simp [k.2]
    | some p => simp only [Inv,pool] at k; exact k.apart
  · intro t target ops us h
    obtain ⟨_,_,empty,_,_,pending⟩ := plan_parts h
    exact ⟨pending,empty⟩

private abbrev Steps := Result (ForInStep (List GraphicsRequest))

private theorem pushed {t : Present.Target} : ∀ (cs : List Present.Chunk)
    (acc : List GraphicsRequest),
    (forIn cs acc fun c acc => (Except.ok (ForInStep.yield (c.request t :: acc)) : Steps)) =
      .ok ((cs.map (·.request t)).reverse ++ acc)
  | [],_ => rfl
  | c :: cs,acc => by
    simp only [List.forIn_cons,bind,Except.bind]
    rw [pushed cs]
    simp

private theorem collected {t : Present.Target}
    (f : PresentOp → List GraphicsRequest → Steps)
    (good : ∀ op acc cs, Present.encode lim t op = .ok cs →
      f op acc = .ok (.yield ((cs.toList.map (·.request t)).reverse ++ acc)))
    (bad : ∀ op acc e, Present.encode lim t op = .error e → f op acc = .error e) :
    ∀ (ops : List PresentOp) (acc out : List GraphicsRequest), forIn ops acc f = .ok out →
      ∃ css, ops.mapM (Present.encode lim t) = .ok css ∧
        out.reverse = acc.reverse ++ css.flatMap fun cs => cs.toList.map (·.request t)
  | [],acc,out,h => by cases h; exact ⟨[],rfl,by simp⟩
  | op :: ops,acc,out,h => by
    simp only [List.forIn_cons,bind,Except.bind] at h
    cases enc : Present.encode lim t op with
    | error e => simp only [bad op acc e enc] at h; contradiction
    | ok cs =>
      simp only [good op acc cs enc] at h
      obtain ⟨css,all,eq⟩ := collected f good bad ops _ _ h
      refine ⟨cs :: css,by simp [List.mapM_cons,enc,all,bind,Except.bind,pure,Except.pure],?_⟩
      rw [eq]
      simp

private theorem frameRequests_chunks {target : Present.Target} {pending : Nat}
    {ops : Array PresentOp} {requests : List GraphicsRequest}
    (h : Session.frameRequests lim target pending ops = .ok requests) :
    ∃ css : List (Array Present.Chunk),
      ops.toList.mapM (Present.encode lim target) = .ok css ∧
      requests = css.flatMap fun cs => cs.toList.map (·.request target) := by
  unfold Session.frameRequests at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  split at h
  · rename_i empty
    cases h
    rw [Array.isEmpty_iff.mp empty]
    exact ⟨[],rfl,rfl⟩
  split at h
  · contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i out done
  cases h
  rw [← Array.forIn_toList] at done
  obtain ⟨css,all,eq⟩ := collected (lim := lim) (t := target) _
    (by
      intro op acc cs enc
      simp only [enc]
      rw [← Array.forIn_toList]
      simp only [pushed])
    (by intro op acc e enc; simp only [enc]) ops.toList [] out done
  exact ⟨css,all,by simpa using eq⟩

private theorem reference_append {caps : Request.Caps} (a b : List GraphicsRequest)
    (screen : X11Screen) : x11Reference lim caps (a ++ b) screen =
      x11Reference lim caps b (x11Reference lim caps a screen) := List.foldl_append ..

private theorem reference_chunks {t : Present.Target} {op : PresentOp} {cs : Array Present.Chunk}
    (h : Present.encode lim t op = .ok cs) (screen : X11Screen) :
    x11Reference lim t.caps (cs.toList.map (·.request t)) screen =
      cs.foldl (fun screen c => x11PutImage lim t.caps screen c.packet) screen := by
  have wire : ∀ {n : Nat} {cs : Array Present.Chunk}, Present.Covers lim t op cs n →
      ∀ c ∈ cs, (c.request t).encode lim t.caps = .ok c.packet := by
    intro n cs covers
    induction covers with
    | empty => simp
    | push _ _ _ _ wire ih =>
      intro c hc
      rcases Array.mem_push.mp hc with old | rfl
      · exact ih c old
      · exact wire
  have all := wire (Present.encode_covers _ _ _ _ h).2
  rw [← Array.foldl_toList,x11Reference,List.foldl_map]
  have all : ∀ c ∈ cs.toList, (c.request t).encode lim t.caps = .ok c.packet :=
    fun c hc => all c (Array.mem_toList_iff.mp hc)
  generalize cs.toList = l at all
  induction l generalizing screen with
  | nil => rfl
  | cons c l ih =>
    rw [List.foldl_cons,List.foldl_cons,all c List.mem_cons_self]
    exact ih _ fun c hc => all c (List.mem_cons_of_mem _ hc)

private theorem frame_pixels {t : Present.Target} {memory : UInt32 → ByteArray} :
    ∀ {ops : List PresentOp} {p : Pool lim} {us : List Upload} {packets : List ByteArray}
      {css : List (Array Present.Chunk)} (screen : X11Screen),
    p.planAll t ops = some us →
    us.mapM (fun u => u.request.encode lim t.caps p.ext) = .ok packets →
    ops.mapM (Present.encode lim t) = .ok css →
    (∀ u ∈ us, X11ShmHolds (memory u.put.segment) u) →
    packets.foldl (x11ShmPutImage lim t.caps p.ext memory) screen =
      x11Reference lim t.caps (css.flatMap fun cs => cs.toList.map (·.request t)) screen
  | [],p,us,packets,css,screen,plan,enc,chunks,_ => by
    cases plan; cases enc; cases chunks; rfl
  | op :: ops,p,us,packets,css,screen,plan,enc,chunks,holds => by
    simp only [Pool.planAll,bind,Option.bind,pure] at plan
    split at plan <;> try contradiction
    rename_i u first
    dsimp only at plan
    split at plan <;> cases plan
    rename_i rest more
    simp only [List.mapM_cons,bind,Except.bind,pure,Except.pure] at enc chunks
    split at enc <;> try contradiction
    rename_i b hb
    split at enc <;> cases enc
    rename_i bs hbs
    split at chunks <;> try contradiction
    rename_i cs hcs
    split at chunks <;> cases chunks
    rename_i css hcss
    rw [List.foldl_cons,List.flatMap_cons,reference_append,reference_chunks hcs,
      x11_shm_pixels lim p t op u b cs memory screen first hb hcs (holds u List.mem_cons_self)]
    exact frame_pixels (p := p.commit u 0) _ more hbs hcss
      fun v hv => holds v (List.mem_cons_of_mem _ hv)

/-- Proof of `Spec.x11_shm_loop_pixels`. -/
theorem x11_shm_loop_pixels : Spec.x11_shm_loop_pixels := by
  intro lim s t p target ops us packets pending requests memory screen pool plan enc frame holds
  obtain ⟨q,pool',_,planned,_,_⟩ := plan_parts plan
  rw [pool] at pool'
  cases pool'
  obtain ⟨css,chunks,rfl⟩ := frameRequests_chunks frame
  exact frame_pixels screen planned enc chunks holds

/-- Proof of `Spec.x11_shm_loop_reference`. -/
theorem x11_shm_loop_reference : Spec.x11_shm_loop_reference := by
  intro lim s o ops h
  have none_ : s.shareable? = none := by
    unfold MultiSession.State.shareable?
    rcases h with h | h
    · simp [h]
    · simp [h,Client.Sharing.ready?]
  refine ⟨s.prepare_reference o ops none_,?_⟩
  simp [MultiSession.State.attachable?,none_,guard,bind,Option.bind,failure]

/-- Proof of `Spec.x11_shm_loop_frame`. -/
theorem x11_shm_loop_frame : Spec.x11_shm_loop_frame :=
  fun _ s t o ops f ok => s.prepare_frame t o ops f ok

/-- Proof of `Spec.x11_shm_loop_errors`. -/
theorem x11_shm_loop_errors : Spec.x11_shm_loop_errors :=
  fun _ s t r next msg ok => s.receiveShared_ok t r next msg ok

/-- Proof of `Spec.x11_shm_loop_refused`. -/
theorem x11_shm_loop_refused : Spec.x11_shm_loop_refused :=
  fun _ s t r next d batches err bad ok => s.receiveBatches_refused t r next d batches err bad ok

end LeanGtk.Proofs
