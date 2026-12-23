import LeanGtk.Spec.Correctness.X11Shm

/-! # Shared-memory presentation proofs (Plan.md §4.10 B-1, B-2, B-8, §4.3 R-10) -/

namespace LeanGtk.Proofs
open X11 X11.Wire X11.Shm Spec

variable {lim : Limits}

private theorem mem_update {p : Pool lim} {f : Slot → Phase} {s : Slot} (h : s ∈ p.slots) :
    Slot.mk s.segment (f s) ∈ (p.update f).slots := List.mem_map.mpr ⟨s,h,rfl⟩

private theorem get_update {p : Pool lim} {f : Slot → Phase} {i : Nat} {s : Slot}
    (h : p.slots[i]? = some s) : (p.update f).slots[i]? = some ⟨s.segment,f s⟩ := by
  show (p.slots.map _)[i]? = _
  rw [List.getElem?_map,h]
  rfl

/-- Every put that may still be read keeps its slot busy at its own serial. -/
private def Held (p : Pool lim) (reading : List (UInt32 × Nat)) : Prop :=
  ∀ r ∈ reading, ∃ s ∈ p.slots, s.segment = r.1 ∧ ∃ d, s.phase = .busy r.2 d

private theorem observe_slot (p : Pool lim) (seq : Sequence.State) (event : ServerEvent)
    {i : Nat} {s : Slot} (h : p.slots[i]? = some s) :
    (p.observe seq event).slots[i]? = some s ∨
    ((p.observe seq event).slots[i]? = some ⟨s.segment,.free⟩ ∧
      ∃ c n, completion? p.ext event = some c ∧ Client.eventSerial seq event = some n ∧
        c.segment = s.segment ∧ s.phase = .busy n c.drawable) := by
  unfold Pool.observe
  split
  · rename_i c n hc hn
    rw [get_update h]
    by_cases done : s.finishedBy c n = true
    · refine .inr ⟨by rw [ite_eq_left done],c,n,hc,hn,?_⟩
      simp only [Slot.finishedBy,Bool.and_eq_true,beq_iff_eq] at done
      exact ⟨done.1.1.symm,done.1.2⟩
    · exact .inl (by rw [ite_eq_right done])
  · exact .inl h

private theorem held {p : Pool lim} {reading : List (UInt32 × Nat)}
    (run : X11ShmRun lim p reading) : Held p reading := by
  induction run with
  | create => intro r hr; simp at hr
  | attach _ segment serial ih =>
    intro r hr
    obtain ⟨s,hs,seg,d,busy⟩ := ih r hr
    refine ⟨_,mem_update hs,seg,d,?_⟩
    simp [busy]
  | response _ serial failed ok ih =>
    intro r hr
    obtain ⟨s,hs,seg,d,busy⟩ := ih r hr
    unfold Pool.response at ok
    split at ok <;> try contradiction
    cases ok
    refine ⟨_,mem_update hs,seg,d,?_⟩
    simp only [busy]
  | @put p reading _ t op u serial ok ih =>
    obtain ⟨_,_,x,slot,free,putEq⟩ := Pool.plan_ok ok
    have hx := List.mem_of_getElem? slot
    have segEq : u.put.segment = x.segment := by rw [putEq]; rfl
    intro r hr
    rcases List.mem_cons.mp hr with rfl | old
    · refine ⟨_,mem_update hx,segEq.symm,u.put.drawable,?_⟩
      simp [segEq]
    · obtain ⟨s,hs,seg,d,busy⟩ := ih r old
      refine ⟨_,mem_update hs,seg,d,?_⟩
      have ne : s.segment ≠ u.put.segment := by
        intro eq
        have := p.unique hs hx (eq.trans segEq)
        rw [this,free] at busy
        contradiction
      simp only [ne,↓reduceIte,busy]
  | @event p reading rest _ seq event still ih =>
    intro r hr
    obtain ⟨old,open_⟩ := still r hr
    obtain ⟨s,hs,seg,d,busy⟩ := ih r old
    obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem hs
    rcases observe_slot p seq event (List.getElem?_eq_getElem lt) with same | ⟨_,c,n,hc,hn,cs,ph⟩
    · exact ⟨_,List.mem_of_getElem? same,seg,d,busy⟩
    · rw [busy] at ph
      injection ph with serial _
      exact absurd ⟨by rw [hn,serial],c,hc,cs.trans seg⟩ open_

/-- Proof of `Spec.x11_shm_idle`. -/
theorem x11_shm_idle : Spec.x11_shm_idle := by
  intro lim p reading run t op u ok r hr eq
  obtain ⟨_,_,x,slot,free,putEq⟩ := Pool.plan_ok ok
  obtain ⟨s,hs,seg,d,busy⟩ := held run r hr
  have : s = x := p.unique hs (List.mem_of_getElem? slot) (by rw [seg,eq,putEq]; rfl)
  rw [this,free] at busy
  contradiction

/-- Proof of `Spec.x11_shm_completion`. -/
theorem x11_shm_completion : Spec.x11_shm_completion := by
  intro lim p seq event
  refine ⟨fun sent => ?_,fun i s h => observe_slot p seq event h⟩
  unfold Pool.observe
  split
  · rename_i c n hc _
    rw [(completion_real hc).1] at sent
    contradiction
  · rfl

/-- Proof of `Spec.x11_shm_budget`. -/
theorem x11_shm_budget : Spec.x11_shm_budget :=
  fun _ p => ⟨p.count,p.budget.1,p.budget.2,p.distinct⟩

/-- Proof of `Spec.x11_shm_requests`. -/
theorem x11_shm_requests : Spec.x11_shm_requests := by
  intro lim caps e op b h
  have w := (Operation.wire h).2.2
  obtain ⟨_,_,major,minor,_,_,size,_⟩ := id w
  exact ⟨major,minor,size,w,Operation.decode_encode h⟩

/-- Proof of `Spec.x11_shm_replies`. -/
theorem x11_shm_replies : Spec.x11_shm_replies :=
  ⟨fun _ _ _ _ _ h => ⟨(readVersion_progress h).1,(readVersion_progress h).2.1⟩,replyBody_body,
    completion_body⟩

/-- Proof of `Spec.x11_shm_attached`. -/
theorem x11_shm_attached : Spec.x11_shm_attached := by
  intro lim p serial failed
  constructor
  · rintro ⟨rfl,s,hs,waits⟩
    unfold Pool.response
    rw [ite_eq_left (by simpa using ⟨s,hs,waits⟩)]
  · intro q ok i s h
    unfold Pool.response at ok
    split at ok <;> try contradiction
    cases ok
    rw [get_update h]
    cases ph : s.phase with
    | attaching n =>
      by_cases le : n ≤ serial
      · exact .inr ⟨by simp [le],n,le,rfl⟩
      · exact .inl (by simp only [le,↓reduceIte,← ph])
    | _ => exact .inl (by simp only [← ph])

/- The identities that place a tile of rows or one span of a row in the packed rectangle. -/
private theorem tile {w col row cw ch a b : Nat} (ha : a < w) (fit : col + cw ≤ w)
    (shape : ch = 1 ∨ (col = 0 ∧ cw = w)) :
    ((col ≤ a ∧ a < col + cw ∧ row ≤ b ∧ b < row + ch) ↔
      (row*w + col ≤ b*w + a ∧ b*w + a < row*w + col + cw*ch)) ∧
    (col ≤ a → row ≤ b → b < row + ch →
      row*w + col + ((b-row)*cw + (a-col)) = b*w + a) := by
  have less {m n : Nat} (h : m < n) : m*w + w ≤ n*w := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w h
  rcases shape with rfl | ⟨rfl,rfl⟩
  · constructor
    · constructor
      · rintro ⟨h1,h2,h3,h4⟩
        have : b = row := by omega
        subst this; omega
      · rintro ⟨h1,h2⟩
        rcases Nat.lt_trichotomy b row with h | h | h
        · have := less h; omega
        · subst h; omega
        · have := less h; omega
    · intro h1 h2 h3
      have : b = row := by omega
      subst this; simp; omega
  · constructor
    · rw [Nat.mul_comm cw ch,Nat.add_zero,← Nat.add_mul]
      constructor
      · rintro ⟨h1,h2,h3,h4⟩
        have := Nat.mul_le_mul_right cw h3
        have := less h4
        omega
      · rintro ⟨h1,h2⟩
        refine ⟨by omega,by omega,?_,?_⟩
        · by_cases h : b < row
          · have := less h; omega
          · omega
        · by_cases h : b < row + ch
          · exact h
          · have := Nat.mul_le_mul_right cw (Nat.le_of_not_lt h); omega
    · intro _ h2 _
      have := Nat.mul_le_mul_right cw h2
      rw [Nat.sub_mul]; omega

private theorem rd_extract {b : ByteArray} {i j k : Nat} (h : i + k < j) (hj : j ≤ b.size) :
    Buf.rd (b.extract i j) k = Buf.rd b (i + k) := by
  have h1 : k < (b.extract i j).size := by rw [ByteArray.size_extract]; omega
  have h2 : i + k < b.size := by omega
  simp only [Buf.rd,h1,h2,↓reduceDIte,ByteArray.getElem_extract]

/- The picture after the first `n` pixels of the packed rectangle are drawn. -/
private def drawn (t : Present.Target) (op : PresentOp) (n : Nat) (screen : X11Screen) :
    X11Screen := fun d px py k =>
  let w := op.rect.width.toNat
  let m := (py - op.rect.y0).toNat * w + (px - op.rect.x0).toNat
  if d = t.drawable ∧ op.rect.x0 ≤ px ∧ px < op.rect.x0 + w ∧ op.rect.y0 ≤ py ∧ m < n then
    Buf.rd op.bytes (4*m + k)
  else screen d px py k

private theorem drawn_chunks {t : Present.Target} {op : PresentOp} {cs : Array Present.Chunk}
    {n : Nat} (size : op.bytes.size = 4 * Present.area op) (screen : X11Screen)
    (h : Present.Covers lim t op cs n) :
    n ≤ Present.area op ∧
    cs.foldl (fun screen c => x11PutImage lim t.caps screen c.packet) screen =
      drawn t op n screen := by
  induction h with
  | empty => exact ⟨Nat.zero_le _,by funext d px py k; simp [drawn]⟩
  | @push cs i c prev pos progress slice wire ih =>
    obtain ⟨_,ih⟩ := ih
    obtain ⟨xeq,yeq,fitW,fitH,shape⟩ := pos
    have iEq : i / op.rect.width.toNat * op.rect.width.toNat + i % op.rect.width.toNat = i :=
      Nat.div_add_mod' _ _
    generalize hw : op.rect.width.toNat = w at *
    generalize i / w = row at *
    generalize i % w = col at *
    have total : i + c.count ≤ Present.area op := by
      show i + c.width.toNat * c.height.toNat ≤ op.rect.width.toNat * op.rect.height.toNat
      rw [hw,Nat.mul_comm w,← iEq]
      have := Nat.mul_le_mul_right w fitH
      rw [Nat.add_mul] at this
      rcases shape with one | ⟨zero,full⟩
      · rw [one] at this ⊢; omega
      · rw [zero,full,Nat.mul_comm w]; omega
    refine ⟨total,?_⟩
    rw [Array.foldl_push,ih]
    simp only [x11PutImage,GraphicsRequest.decode_encode _ _ _ _ wire,Present.Chunk.request]
    funext d px py k
    simp only [x11Blit,drawn,hw]
    by_cases hd : d = t.drawable
    case neg => simp only [hd,false_and,↓reduceIte]
    simp only [hd,true_and]
    by_cases inside : op.rect.x0 ≤ px ∧ px < op.rect.x0 + w ∧ op.rect.y0 ≤ py
    · obtain ⟨h1,h2,h3⟩ := inside
      generalize ha : (px - op.rect.x0).toNat = a
      generalize hb : (py - op.rect.y0).toNat = b
      have T := @tile w col row c.width.toNat c.height.toNat a b (by omega) fitW shape
      rw [iEq] at T
      have count : c.count = c.width.toNat * c.height.toNat := rfl
      rw [← count] at T
      by_cases hit : i ≤ b*w + a ∧ b*w + a < i + c.count
      · have box := T.1.mpr hit
        rw [ite_eq_left (by omega),ite_eq_left (by omega)]
        have at_ := T.2 box.1 box.2.2.1 box.2.2.2
        have e1 : (px - c.x.toInt).toNat = a - col := by omega
        have e2 : (py - c.y.toInt).toNat = b - row := by omega
        have hk := k.isLt
        rw [e1,e2,slice,rd_extract (by omega) (by rw [size]; omega)]
        congr 1; omega
      · have box := fun x => hit (T.1.mp x)
        rw [ite_eq_right (by intro x; exact box (by omega))]
        by_cases before : b*w + a < i
        · rw [ite_eq_left (by omega),ite_eq_left (by omega)]
        · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

private theorem nat16 {n : Nat} (h : n < 65536) : n.toUInt16.toNat = n := by
  simp [Nat.toUInt16,Nat.mod_eq_of_lt h]

private theorem int16 {x : Int} (lo : -32768 ≤ x) (hi : x < 32768) : x.toInt16.toInt = x :=
  Int16.toInt_ofInt_of_le lo (by omega)

/-- Proof of `Spec.x11_shm_pixels`. -/
theorem x11_shm_pixels : Spec.x11_shm_pixels := by
  intro lim p t op u packet cs memory screen plan encoded chunks holds
  obtain ⟨fits,bytes,s,_,_,putEq⟩ := Pool.plan_ok plan
  obtain ⟨_,_,_,w16,_,h16,x1,x2,y1,y2⟩ := fits
  obtain ⟨compat,covers⟩ := Present.encode_covers _ _ _ _ chunks
  have size := compat.2.2
  rw [(drawn_chunks size screen covers).2]
  simp only [x11ShmPutImage,Operation.decode_encode encoded,Upload.request]
  rw [X11ShmHolds,bytes,putEq] at holds
  rw [putEq]
  simp only [Upload.offset,putOf] at holds ⊢
  rw [putEq] at holds
  funext d px py k
  simp only [x11Blit,drawn,nat16 w16,nat16 h16,int16 x1 x2,int16 y1 y2]
  have area : Present.area op = op.rect.height.toNat * op.rect.width.toNat := Nat.mul_comm _ _
  rw [area] at size ⊢
  generalize op.rect.width.toNat = w at *
  generalize op.rect.height.toNat = h at *
  by_cases hd : d = t.drawable
  case neg => simp only [hd,false_and,↓reduceIte]
  simp only [hd,true_and]
  by_cases inside : op.rect.x0 ≤ px ∧ px < op.rect.x0 + w ∧ op.rect.y0 ≤ py
  · obtain ⟨h1,h2,h3⟩ := inside
    generalize ha : (px - op.rect.x0).toNat = a
    generalize hb : (py - op.rect.y0).toNat = b
    by_cases low : b < h
    · have last : b*w + w ≤ h*w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w low
      rw [ite_eq_left (by omega),ite_eq_left (by omega)]
      have hk := k.isLt
      have := holds (4*(b*w + a) + k) (by rw [size]; omega)
      simp only [putOf,UInt32.toNat_zero,UInt16.toNat_zero,Nat.zero_add] at this ⊢
      exact this
    · have := Nat.mul_le_mul_right w (Nat.le_of_not_lt low)
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]

private theorem within {r b : IRect} (ne : ¬ (r ∩ b).IsEmpty) :
    b.x0 ≤ (r ∩ b).x0 ∧ (r ∩ b).x1 ≤ b.x1 ∧ b.y0 ≤ (r ∩ b).y0 ∧ (r ∩ b).y1 ≤ b.y1 := by
  simp only [GRect.IsEmpty,not_or,Int.not_le] at ne
  have first := (GRect.contains_inter r b ⟨(r ∩ b).x0,(r ∩ b).y0⟩).mp (by
    simp only [GRect.contains]; omega)
  have last := (GRect.contains_inter r b ⟨(r ∩ b).x1-1,(r ∩ b).y1-1⟩).mp (by
    simp only [GRect.contains]; omega)
  have a := first.2
  have z := last.2
  simp only [GRect.contains] at a z
  omega

/-- Proof of `Spec.x11_shm_bounds`. -/
theorem x11_shm_bounds : Spec.x11_shm_bounds := by
  intro lim p t op u plan
  obtain ⟨fits,bytes,s,slot,_,putEq⟩ := Pool.plan_ok plan
  obtain ⟨compat,room,w0,w16,h0,h16,x1,x2,y1,y2⟩ := fits
  have size : op.bytes.size = 4 * op.rect.width.toNat * op.rect.height.toNat := by
    rw [compat.2.2,Present.area,Nat.mul_assoc]
  have zero := p.nonzero s (List.mem_of_getElem? slot)
  have offset : u.offset = 0 := by rw [Upload.offset,putEq]; rfl
  refine ⟨?_,by rw [offset,bytes]; omega,?_,?_⟩
  · have depth : t.depth = 24 ∨ t.depth = 32 := compat.2.1.imp And.left And.left
    have ne {n : Nat} (h0 : 0 < n) (h : n < 65536) : n.toUInt16 ≠ 0 := by
      intro eq
      have := congrArg UInt16.toNat eq
      rw [nat16 h] at this
      simp at this; omega
    simp only [Upload.request,Operation.valid,putEq,Put.valid,putOf,Bool.and_eq_true,Bool.or_eq_true,
      beq_iff_eq,bne_iff_ne,decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨depth,zero⟩,rfl⟩,ne w0 w16⟩,ne h0 h16⟩,?_⟩,?_⟩ <;> simp
  · rw [offset,putEq]
    simp only [putOf,nat16 w16,nat16 h16]
    omega
  · intro surface d mem
    unfold Presentation.upload at mem
    dsimp only at mem
    split at mem
    · simp at mem
    rename_i nonempty
    have rect : op.rect = Presentation.uploadRect surface d := by
      rw [Array.mem_singleton.mp mem]
    have box := within nonempty
    change _ ∧ _ at box
    have box : 0 ≤ op.rect.x0 ∧ op.rect.x1 ≤ surface.w ∧ 0 ≤ op.rect.y0 ∧
        op.rect.y1 ≤ surface.h := by rw [rect]; exact box
    rw [putEq]
    simp only [putOf,nat16 w16,nat16 h16,int16 x1 x2,int16 y1 y2]
    have W : op.rect.width = op.rect.x1 - op.rect.x0 := rfl
    have H : op.rect.height = op.rect.y1 - op.rect.y0 := rfl
    omega

end LeanGtk.Proofs
