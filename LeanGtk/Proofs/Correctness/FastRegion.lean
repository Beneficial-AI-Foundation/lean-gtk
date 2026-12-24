import LeanGtk.Spec.Correctness.FastRegion

/-! # Banded regions refine rectangle lists (Plan.md §4.2 G-1, §8.4 P-2) -/

namespace LeanGtk.Proofs
open FastRegion

private def Hit (xs : List Span) (x : Int) : Prop := ∃ s ∈ xs, s.has x

private theorem hit_cons (a : Span) (xs : List Span) (x : Int) :
    Hit (a :: xs) x ↔ a.has x ∨ Hit xs x := by
  simp [Hit]

private theorem pack (xs : List Span)
    (ordered : xs.Pairwise (fun a b => a.hi ≤ b.hi)) (pos : ∀ s ∈ xs, s.lo < s.hi) :
    let out := xs.foldr push []
    Runs out ∧ (∀ s ∈ out, ∃ t ∈ xs, s.hi = t.hi) ∧ (∀ x, Hit out x ↔ Hit xs x) := by
  induction xs with
  | nil => simp [Runs]
  | cons s xs ih =>
    obtain ⟨before,sorted⟩ := List.pairwise_cons.mp ordered
    simp only [List.forall_mem_cons] at pos
    obtain ⟨valid,ends,same⟩ := ih sorted pos.2
    dsimp only at valid ends same ⊢
    rw [List.foldr_cons]
    have le : ∀ t ∈ xs.foldr push [], s.hi ≤ t.hi := by
      intro t ht
      obtain ⟨u,hu,e⟩ := ends t ht
      exact e.symm ▸ before u hu
    cases h : xs.foldr push [] with
    | nil =>
      rw [h] at same
      simp [push,Runs,pos.1,hit_cons,← same]
    | cons a rest =>
      rw [h] at valid ends same le
      simp only [Runs,List.forall_mem_cons,List.pairwise_cons] at valid
      simp only [List.forall_mem_cons] at ends le
      have tail : ∀ t ∈ rest, ∃ u ∈ s :: xs, t.hi = u.hi := by
        intro t ht
        obtain ⟨u,hu,e⟩ := ends.2 t ht
        exact ⟨u,List.mem_cons_of_mem _ hu,e⟩
      obtain ⟨u,hu,e⟩ := ends.1
      have eu := List.mem_cons_of_mem s hu
      rw [push]
      split
      · refine ⟨⟨?_,List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr valid.2⟩⟩,?_,?_⟩
        · exact List.forall_mem_cons.mpr ⟨pos.1,List.forall_mem_cons.mpr valid.1⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · assumption
          · have := valid.2.1 t ht
            omega
        · exact List.forall_mem_cons.mpr ⟨⟨s,by simp,rfl⟩,List.forall_mem_cons.mpr ⟨⟨u,eu,e⟩,tail⟩⟩
        · intro x
          rw [hit_cons,hit_cons s xs,same]
      · refine ⟨⟨?_,List.pairwise_cons.mpr ⟨valid.2.1,valid.2.2⟩⟩,
          List.forall_mem_cons.mpr ⟨⟨u,eu,e⟩,tail⟩,?_⟩
        · exact List.forall_mem_cons.mpr ⟨by dsimp; omega,valid.1.2⟩
        · intro x
          rw [hit_cons,hit_cons s xs,← same,hit_cons]
          rw [← or_assoc]
          exact or_congr (by simp only [Span.has]; omega) Iff.rfl

private theorem merged (xs : List Span) :
    Runs (merge xs) ∧ ∀ x, Hit (merge xs) x ↔ Hit xs x := by
  let ys := xs.filter fun s => decide (s.lo < s.hi)
  let cmp (a b : Span) := decide (a.hi ≤ b.hi)
  have ord := List.pairwise_mergeSort (le := cmp)
    (by simp [cmp]; intros; omega) (by simp [cmp]; intros; omega) ys
  simp only [cmp,decide_eq_true_eq] at ord
  have h := pack _ ord (by simp [ys])
  refine ⟨h.1,fun x => (h.2.2 x).trans ?_⟩
  simp only [Hit,List.mem_mergeSort,ys,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨s,⟨hs,_⟩,hp⟩
    exact ⟨s,hs,hp⟩
  · rintro ⟨s,hs,hp⟩
    exact ⟨s,⟨hs,Int.lt_of_le_of_lt hp.1 hp.2⟩,hp⟩

private theorem adjacent (a b : Int) (ys : List Int) :
    strips (a :: b :: ys) = ⟨a,b⟩ :: strips (b :: ys) := rfl

private theorem above (a : Int) (ys : List Int) (h : (a :: ys).Pairwise (· ≤ ·)) :
    ∀ s ∈ strips (a :: ys), a ≤ s.lo := by
  induction ys generalizing a with
  | nil => simp [strips]
  | cons b ys ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp h
    have ab := first b (by simp)
    rw [adjacent,List.forall_mem_cons]
    exact ⟨Int.le_refl _,fun s hs => Int.le_trans ab (ih b rest s hs)⟩

private theorem apart (ys : List Int) (h : ys.Pairwise (· ≤ ·)) :
    (strips ys).Pairwise (fun a b => a.hi ≤ b.lo) := by
  induction ys with
  | nil => simp [strips]
  | cons a ys ih =>
    cases ys with
    | nil => simp [strips]
    | cons b ys =>
      have rest := (List.pairwise_cons.mp h).2
      rw [adjacent,List.pairwise_cons]
      exact ⟨above b ys rest,ih rest⟩

private theorem gap (ys : List Int) (h : ys.Pairwise (· ≤ ·)) (s : Span) (hs : s ∈ strips ys) :
    ∀ e ∈ ys, e ≤ s.lo ∨ s.hi ≤ e := by
  induction ys with
  | nil => simp [strips] at hs
  | cons a ys ih =>
    have left := above a ys h s hs
    obtain ⟨_,rest⟩ := List.pairwise_cons.mp h
    rw [List.forall_mem_cons]
    refine ⟨Or.inl left,?_⟩
    cases ys with
    | nil => simp
    | cons b ys =>
      rw [adjacent] at hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact fun e he => Or.inr (by
          rcases List.mem_cons.mp he with rfl | he
          · exact Int.le_refl _
          · exact (List.pairwise_cons.mp rest).1 e he)
      · exact ih rest hs

private theorem covered (ys : List Int) (h : ys.Pairwise (· ≤ ·)) (y : Int)
    (l : ∃ a ∈ ys, a ≤ y) (r : ∃ b ∈ ys, y < b) :
    ∃ s ∈ strips ys, s.has y := by
  induction ys with
  | nil => simp at l
  | cons a ys ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp h
    obtain ⟨u,hu,lu⟩ := l
    have ay : a ≤ y := by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact lu
      · exact Int.le_trans (first _ hu) lu
    obtain ⟨v,hv,rv⟩ := r
    have mem := (List.mem_cons.mp hv).resolve_left (by omega)
    cases ys with
    | nil => simp at mem
    | cons b ys =>
      rw [adjacent]
      by_cases by' : b ≤ y
      · obtain ⟨s,hs,hp⟩ := ih rest ⟨b,by simp,by'⟩ ⟨v,mem,rv⟩
        exact ⟨s,List.mem_cons_of_mem _ hs,hp⟩
      · exact ⟨⟨a,b⟩,by simp,ay,by dsimp; omega⟩

private theorem emitted (f : Span → List Span) (s : Span) (b : Band) :
    emit f s = some b ↔ s.lo < s.hi ∧ merge (f s) ≠ [] ∧ ⟨s,merge (f s)⟩ = b := by
  simp [emit]

private def Covers (bs : List Band) (x y : Int) : Prop :=
  ∃ b ∈ bs, b.y.has y ∧ Hit b.xs x

private theorem row_eq (bs : List Band) (x y : Int) (s : Span) (hy : s.has y)
    (h : ∀ e ∈ edges bs, e ≤ s.lo ∨ s.hi ≤ e) :
    Hit (row bs s) x ↔ Covers bs x y := by
  unfold Hit row Covers
  constructor
  · rintro ⟨t,ht,hx⟩
    obtain ⟨b,hb,ht⟩ := List.mem_flatMap.mp ht
    split at ht
    · exact ⟨b,hb,by unfold Span.has at *; omega,t,ht,hx⟩
    · simp at ht
  · rintro ⟨b,hb,hp,t,ht,hx⟩
    have l := h b.y.lo (List.mem_flatMap.mpr ⟨b,hb,by simp⟩)
    have r := h b.y.hi (List.mem_flatMap.mpr ⟨b,hb,by simp⟩)
    have sub : b.y.lo ≤ s.lo ∧ s.hi ≤ b.y.hi := by unfold Span.has at *; omega
    exact ⟨t,List.mem_flatMap.mpr ⟨b,hb,by simp [sub,ht]⟩,hx⟩

variable {α : Type}

private theorem sweep_sim (op : List Span → List Span → List Span) (F : Prop → Prop → Prop)
    (hz : ¬ F False False)
    (ok : ∀ xs zs x, Hit (op xs zs) x ↔ F (Hit xs x) (Hit zs x)) (a b : FastRegion α) :
    (sweep op a b).Valid ∧ ∀ x y, Covers (sweep op a b).bands x y ↔
      F (Covers a.bands x y) (Covers b.bands x y) := by
  let ys := (edges a.bands ++ edges b.bands).mergeSort (fun a b => decide (a ≤ b))
  let f := fun s => op (row a.bands s) (row b.bands s)
  have sorted : ys.Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le := fun a b : Int => decide (a ≤ b))
      (by simp; intros; omega) (by simp; intros; omega) (edges a.bands ++ edges b.bands)
    simpa [ys] using h
  constructor
  · constructor
    · intro d hd
      obtain ⟨s,_,hs⟩ := List.mem_filterMap.mp hd
      obtain ⟨pos,ne,rfl⟩ := (emitted f s d).mp hs
      exact ⟨pos,ne,(merged _).1⟩
    · apply List.Pairwise.filterMap (emit f) _ (apart ys sorted)
      intro u v huv c hc d hd
      rw [← ((emitted f u c).mp hc).2.2,← ((emitted f v d).mp hd).2.2]
      exact huv
  · intro x y
    have localEq (s : Span) (hs : s ∈ strips ys) (hy : s.has y) :
        Hit (merge (f s)) x ↔ F (Covers a.bands x y) (Covers b.bands x y) := by
      have g := gap ys sorted s hs
      rw [(merged _).2,ok,row_eq _ x y s hy,row_eq _ x y s hy]
      · exact fun e he => g e (by simp [ys,he])
      · exact fun e he => g e (by simp [ys,he])
    constructor
    · rintro ⟨d,hd,hy,hx⟩
      obtain ⟨s,hs,he⟩ := List.mem_filterMap.mp hd
      obtain ⟨_,_,rfl⟩ := (emitted f s d).mp he
      exact (localEq s hs hy).mp hx
    · intro hp
      have existsBand : ∃ d ∈ a.bands ++ b.bands, d.y.has y := by
        by_cases ha : Covers a.bands x y
        · obtain ⟨d,hd,hy,_⟩ := ha
          exact ⟨d,by simp [hd],hy⟩
        by_cases hb : Covers b.bands x y
        · obtain ⟨d,hd,hy,_⟩ := hb
          exact ⟨d,by simp [hd],hy⟩
        simp only [ha,hb] at hp
        exact False.elim (hz hp)
      obtain ⟨d,hd,hy⟩ := existsBand
      have mem (e : Int) (he : e ∈ [d.y.lo,d.y.hi]) : e ∈ ys := by
        rw [show ys = (edges (a.bands ++ b.bands)).mergeSort (fun a b => decide (a ≤ b))
          by simp [edges,ys],List.mem_mergeSort]
        exact List.mem_flatMap.mpr ⟨d,hd,he⟩
      obtain ⟨s,hs,hsy⟩ := covered ys sorted y ⟨_,mem d.y.lo (by simp),hy.1⟩
        ⟨d.y.hi,mem _ (by simp),hy.2⟩
      have hx := (localEq s hs hsy).mpr hp
      have ne : merge (f s) ≠ [] := by intro e; simp [Hit,e] at hx
      have pos := Int.lt_of_le_of_lt hsy.1 hsy.2
      exact ⟨⟨s,merge (f s)⟩,List.mem_filterMap.mpr
        ⟨s,hs,(emitted f _ _).mpr ⟨pos,ne,rfl⟩⟩,hsy,hx⟩

private theorem joined (a b : FastRegion α) :
    (a ∪ b).Valid ∧ ∀ x y, Covers (a ∪ b).bands x y ↔
      Covers a.bands x y ∨ Covers b.bands x y := by
  apply sweep_sim (· ++ ·) Or (by simp)
  simp [Hit,or_and_right,exists_or]

private theorem met (xs zs : List Span) (x : Int) :
    Hit (meet xs zs) x ↔ Hit xs x ∧ Hit zs x := by
  constructor
  · rintro ⟨t,ht,hx⟩
    obtain ⟨a,ha,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
    simp only [Span.has] at hx
    exact ⟨⟨a,ha,by unfold Span.has; omega⟩,⟨b,hb,by unfold Span.has; omega⟩⟩
  · rintro ⟨⟨a,ha,hx⟩,⟨b,hb,hz⟩⟩
    refine ⟨_,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,?_⟩
    simp only [Span.has] at *
    omega

private theorem cut_eq (xs : List Span) (b : Span) (x : Int) :
    Hit (cut xs b) x ↔ Hit xs x ∧ ¬ b.has x := by
  simp only [Hit,cut,List.mem_flatMap,List.mem_filter,List.mem_cons,List.not_mem_nil,or_false,
    decide_eq_true_eq,Span.has]
  constructor
  · rintro ⟨s,⟨a,ha,⟨rfl | rfl,pos⟩⟩,hp⟩ <;> dsimp only at hp <;> exact ⟨⟨a,ha,by omega⟩,by omega⟩
  · rintro ⟨⟨a,ha,px⟩,nx⟩
    by_cases h : x < b.lo
    · exact ⟨_,⟨a,ha,Or.inl rfl,by dsimp; omega⟩,by dsimp; omega⟩
    · exact ⟨_,⟨a,ha,Or.inr rfl,by dsimp; omega⟩,by dsimp; omega⟩

private theorem subtracted (xs zs : List Span) (x : Int) :
    Hit (zs.foldl cut xs) x ↔ Hit xs x ∧ ¬ Hit zs x := by
  induction zs generalizing xs with
  | nil => simp [Hit]
  | cons b zs ih =>
    rw [List.foldl_cons,ih,cut_eq,hit_cons]
    simp [and_assoc]

variable [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]

private theorem to_list (g : FastRegion α) (p : GPoint α) :
    g.toRegion.contains p ↔ Covers g.bands (Coord.key p.x) (Coord.key p.y) := by
  constructor
  · rintro ⟨r,hr,hp⟩
    obtain ⟨b,hb,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    simp only [GRect.contains,Coord.le_iff (α := α),Coord.lt_iff (α := α),Coord.key_ofKey] at hp
    exact ⟨b,hb,hp.2.2,s,hs,hp.1,hp.2.1⟩
  · rintro ⟨b,hb,hy,s,hs,hx⟩
    refine ⟨_,List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨s,hs,rfl⟩⟩,?_⟩
    simp only [GRect.contains,Coord.le_iff (α := α),Coord.lt_iff (α := α),Coord.key_ofKey]
    exact ⟨hx.1,hx.2,hy⟩

/-- Normalization removes empty rectangles without changing any point. -/
theorem fastRegion_ofRegion : Spec.fastRegion_ofRegion := by
  intro α _ _ _ _ _ _ _ _ r
  obtain ⟨valid,ok⟩ := joined (raw r) empty
  refine ⟨valid,fun p => ?_⟩
  rw [ofRegion,to_list,ok]
  rw [or_iff_left (by simp [Covers,empty])]
  constructor
  · rintro ⟨b,hb,hy,s,hs,hx⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    obtain rfl := List.mem_singleton.mp hs
    exact ⟨r,hr,(Coord.le_iff _ _).mpr hx.1,(Coord.lt_iff _ _).mpr hx.2,
      (Coord.le_iff _ _).mpr hy.1,(Coord.lt_iff _ _).mpr hy.2⟩
  · rintro ⟨r,hr,hp⟩
    simp only [GRect.contains,Coord.le_iff (α := α),Coord.lt_iff (α := α)] at hp
    exact ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,hp.2.2,_,List.mem_singleton.mpr rfl,hp.1,hp.2.1⟩

/-- All three set operations simulate their rectangle-list versions. -/
theorem fastRegion_ops : Spec.fastRegion_ops := by
  intro α _ _ _ _ _ _ _ _ a b
  obtain ⟨vu,hu⟩ := joined a b
  obtain ⟨vi,hi⟩ := sweep_sim meet And (by simp) met a b
  obtain ⟨vd,hd⟩ := sweep_sim (fun xs zs => zs.foldl cut xs) (fun p q => p ∧ ¬ q)
    (by simp) subtracted a b
  refine ⟨vu,vi,vd,fun p => ?_⟩
  simp only [GRegion.contains_union,GRegion.contains_inter,GRegion.contains_diff,to_list]
  exact ⟨hu _ _,hi _ _,hd _ _⟩

/-- Addition by a fixed key preserves all gaps and commutes with decoding. -/
theorem fastRegion_translate : Spec.fastRegion_translate := by
  intro α _ _ _ _ _ _ _ _ a d valid
  constructor
  · simpa [Valid,translate,Runs,List.pairwise_map] using valid
  · have key (i : Int) (v : α) :
        (Coord.ofKey (i + Coord.key v) : α) = Coord.ofKey i + v := by
      apply Coord.key_inj
      simp [Coord.key_add,Coord.key_ofKey]
    simp [translate,toRegion,GRegion.translate,List.flatMap_map,List.map_flatMap,
      Function.comp_def,GRect.translate,key]

omit [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α] in
private theorem find_band (bs : List Band) (x y : Int)
    (valid : (FastRegion.mk (α := α) bs).Valid) :
    (match bs.find? (fun b => decide (y < b.y.hi)) with
    | none => false
    | some b => decide (b.y.lo ≤ y) && b.xs.any fun s => decide (s.has x)) = true ↔
      Covers bs x y := by
  induction bs with
  | nil => simp [Covers]
  | cons a bs ih =>
    simp only [Valid,List.forall_mem_cons,List.pairwise_cons] at valid
    have rest := ih ⟨valid.1.2,valid.2.2⟩
    by_cases h : y < a.y.hi
    · have no : ¬ Covers bs x y := by
        rintro ⟨b,hb,hy,_⟩
        have := valid.2.1 b hb
        exact Int.not_le_of_gt h (Int.le_trans this hy.1)
      simp [h,Covers,Span.has,Hit] at no ⊢
      intro b hb left right s hs lo hi
      exact False.elim (Int.not_le_of_gt hi (no b hb left right s hs lo))
    · simp [h,Covers,Span.has] at rest ⊢
      exact rest

/-- The first band ending beyond the point is the only possible match. -/
theorem fastRegion_queries : Spec.fastRegion_queries := by
  intro α _ _ _ _ _ _ _ _ a valid
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [GRegion.isEmpty_iff]
    simp only [isEmpty,List.isEmpty_iff,to_list]
    constructor
    · intro h p
      simp [h,Covers]
    · intro h
      cases e : a.bands with
      | nil => rfl
      | cons b bs =>
        obtain ⟨pos,ne,runs⟩ := valid.1 b (by simp [e])
        obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ ne
        have n := h ⟨Coord.ofKey s.lo,Coord.ofKey b.y.lo⟩
        simp only [Coord.key_ofKey] at n
        exact False.elim (n ⟨b,by simp [e],⟨Int.le_refl _,pos⟩,s,hs,Int.le_refl _,runs.1 s hs⟩)
  · intro p
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,to_list]
    exact find_band _ _ _ valid

end LeanGtk.Proofs
