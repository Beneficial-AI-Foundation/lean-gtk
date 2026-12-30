import LeanGtk.Graphics.Fill
import LeanGtk.Graphics.StrokeLemmas

/-! # The fuel of the raster loops is enough (Plan.md §4.1 S-4, S-6, review/PLAN.md §7c)

Some loops of the filler, the flattener and the stroker take the number of rounds as an argument. Here is that the
argument never ends a loop early: with more fuel the result is the same. The dash walk is the interesting one.
Each round finishes an element of the pattern or a segment of the line, and the walk crosses at most
`⌊length / period⌋ + 1` whole periods. -/

namespace LeanGtk.Raster

/-- The edges after the last one are never read. -/
theorem activate_fuel (es : Array Edge) (bot : Int) (extra : Nat) : ∀ fuel idx act, es.size ≤ idx + fuel →
    activate es bot (fuel+extra) idx act = activate es bot fuel idx act
  | 0, idx, act, h => by
    cases extra with
    | zero => rfl
    | succ n => simp only [activate,Array.getElem?_eq_none (show es.size ≤ idx by omega)]
  | fuel+1, idx, act, h => by
    rw [show fuel+1+extra = (fuel+extra)+1 by omega,activate,activate]
    split
    · split
      · exact activate_fuel es bot extra fuel (idx+1) _ (by omega)
      · rfl
    · rfl

/-- The bounding box reads every edge once. -/
theorem edgeBBox_fuel (es : Array Edge) (extra : Nat) : ∀ fuel i a b c d, es.size ≤ i + fuel →
    edgeBBox.go es (fuel+extra) i a b c d = edgeBBox.go es fuel i a b c d
  | 0, i, a, b, c, d, h => by
    cases extra with
    | zero => rfl
    | succ n => simp only [edgeBBox.go,show ¬ i < es.size by omega,↓reduceDIte]
  | fuel+1, i, a, b, c, d, h => by
    rw [show fuel+1+extra = (fuel+extra)+1 by omega,edgeBBox.go,edgeBBox.go]
    split
    · exact edgeBBox_fuel es extra fuel (i+1) _ _ _ _ (by omega)
    · rfl

namespace Stroke

private theorem cubicPts_last (n : Nat) (a b c d : FPt) : ∀ fuel k acc, k + fuel = n →
    (cubicPts n a b c d (fuel+1) k acc).size = acc.size + (fuel+1) ∧
      (cubicPts n a b c d (fuel+1) k acc).back? = some (d,false)
  | 0, k, acc, h => by
    have : k = n := by omega
    simp [cubicPts,this]
  | fuel+1, k, acc, h => by
    have ih := cubicPts_last n a b c d fuel (k+1)
      (acc.push (if k = n then (d,false) else (bezAt n k a b c d,true))) (by omega)
    rw [cubicPts]
    refine ⟨?_,ih.2⟩
    have := ih.1
    simp only [Array.size_push] at this
    omega

/-- A curve gets exactly `n` points, and the last one is its end. -/
theorem cubicPts_end (n : Nat) (a b c d : FPt) (acc : Array (FPt × Bool)) (some : 0 < n) :
    (cubicPts n a b c d n 1 acc).size = acc.size + n ∧
      (cubicPts n a b c d n 1 acc).back? = Option.some (d,false) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  exact cubicPts_last (k+1) a b c d k 1 acc (by omega)

/-- The search for the offset ends inside the pattern. -/
theorem dashStart_fuel (arr : Array Rat) (ph : Rat) (extra : Nat) : ∀ fuel idx cum, arr.size ≤ idx + fuel →
    dashStartGo arr ph (fuel+extra) idx cum = dashStartGo arr ph fuel idx cum
  | 0, idx, cum, h => by
    cases extra with
    | zero => rfl
    | succ n => simp only [dashStartGo,Array.getElem?_eq_none (show arr.size ≤ idx by omega)]
  | fuel+1, idx, cum, h => by
    rw [show fuel+1+extra = (fuel+extra)+1 by omega,dashStartGo,dashStartGo]
    split
    · rfl
    · split
      · rfl
      · exact dashStart_fuel arr ph extra fuel (idx+1) _ (by omega)

private theorem arcCountGo_spec (r2 : Rat) (tol : Nat) : ∀ fuel m,
    m ≤ arcCountGo r2 tol m fuel ∧ arcCountGo r2 tol m fuel ≤ m + fuel ∧
      (r2 ≤ 4 * (tol : Rat) * tol * ((arcCountGo r2 tol m fuel : Rat) * arcCountGo r2 tol m fuel *
          arcCountGo r2 tol m fuel * arcCountGo r2 tol m fuel) ∨ arcCountGo r2 tol m fuel = m + fuel)
  | 0, m => by simp [arcCountGo]
  | fuel+1, m => by
    rw [arcCountGo]
    split
    · rename_i h; exact ⟨Nat.le_refl _,by omega,.inl h⟩
    · have ih := arcCountGo_spec r2 tol fuel (m+1)
      exact ⟨by omega,by omega,ih.2.2.imp_right (by omega)⟩

/-- The chords of a round cap or join are fine enough, or there are as many as the cap allows. -/
theorem arcCount_spec (cap : Nat) (r2 : Rat) (tol : Nat) (some : 1 ≤ cap) :
    1 ≤ arcCount cap r2 tol ∧ arcCount cap r2 tol ≤ cap ∧
      (r2 ≤ 4 * (tol : Rat) * tol * ((arcCount cap r2 tol : Rat) * arcCount cap r2 tol *
          arcCount cap r2 tol * arcCount cap r2 tol) ∨ arcCount cap r2 tol = cap) := by
  have h := arcCountGo_spec r2 tol (cap-1) 1
  have e : arcCount cap r2 tol = arcCountGo r2 tol 1 (cap-1) := by
    rw [arcCount,arcCountGoI_eq]
    exact Nat.min_eq_right (by omega)
  rw [e]
  exact ⟨h.1,by omega,h.2.2.imp_right (by omega)⟩

/-! ## The dash walk -/

-- What is left of the pattern after element `i`.
private def rest (arr : Array Rat) (i : Nat) : Rat := ((arr.toList.drop (i+1))).sum

private def ahead (segs : Array SegG) (i : Nat) : Rat := ((segs.toList.drop i).map (·.len)).sum

private theorem ahead_step {segs : Array SegG} {i : Nat} {g : SegG} (h : segs[i]? = some g) :
    ahead segs i = g.len + ahead segs (i+1) := by
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp h
  rw [ahead,ahead,List.drop_eq_getElem_cons (by simpa using lt)]
  simp [eq]

private theorem sum_nonneg {xs : List Rat} (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := h x (by simp)
    have := ih fun y m => h y (by simp [m])
    simp only [List.sum_cons]
    grind

private theorem ahead_nonneg {segs : Array SegG} (h : ∀ g ∈ segs, 0 ≤ g.len) (i : Nat) : 0 ≤ ahead segs i := by
  refine sum_nonneg fun x m => ?_
  obtain ⟨g,mem,rfl⟩ := List.mem_map.mp m
  exact h g (Array.mem_toList_iff.mp (List.mem_of_mem_drop mem))

private theorem rest_step {arr : Array Rat} {i : Nat} (h : i+1 < arr.size) :
    rest arr i = arr[i+1]?.getD 0 + rest arr (i+1) := by
  rw [rest,rest,List.drop_eq_getElem_cons (by simpa using h)]
  simp [h]

private theorem rest_last {arr : Array Rat} {i : Nat} (h : arr.size ≤ i+1) : rest arr i = 0 := by
  rw [rest,List.drop_eq_nil_of_le (by simpa using h)]
  rfl

private theorem whole {arr : Array Rat} (h : 0 < arr.size) : arr[0]?.getD 0 + rest arr 0 = arr.toList.sum := by
  obtain ⟨xs⟩ := arr
  cases xs with
  | nil => simp at h
  | cons x xs => simp [rest]

/-- If the line ends before `q` more periods, the walk takes at most one round for each segment, for each element
left in this period and for each element of `q` periods. -/
private theorem dashLoop_enough (line : StrokeStyle) (dm : Int) (pen : Pen) (segs : Array SegG) (arr : Array Rat)
    (long : ∀ g ∈ segs, 0 ≤ g.len) (extra : Nat) : ∀ (fuel : Nat) (d : DashSt) (es : Array Edge) (q : Nat),
    d.idx < arr.size → (∀ g, segs[d.i]? = some g → d.s ≤ g.len) → (segs.size ≤ d.i → d.s = 0) →
    ahead segs d.i - d.s < d.rem + rest arr d.idx + q * arr.toList.sum →
    (segs.size - d.i) + (arr.size - d.idx) + q * arr.size + 1 ≤ fuel →
      dashLoop line dm pen segs arr (fuel+extra) d es = dashLoop line dm pen segs arr fuel d es
  | 0, _, _, _, _, _, _, _, h => by omega
  | fuel+1, d, es, q, inside, on, past, short, enough => by
    rw [show fuel+1+extra = (fuel+extra)+1 by omega,dashLoop,dashLoop]
    cases at_ : segs[d.i]? with
    | none => rfl
    | some g =>
      obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp at_
      have onIt := on g at_
      have step := ahead_step at_
      have pos := ahead_nonneg long (d.i+1)
      have next : ∀ g', segs[d.i+1]? = some g' → (0 : Rat) ≤ g'.len :=
        fun g' h => long g' (Array.mem_of_getElem? h)
      dsimp only
      split
      · rename_i ends
        by_cases more : d.idx+1 < arr.size
        · simp only [more,↓reduceIte]
          refine dashLoop_enough line dm pen segs arr long extra fuel _ _ q more ?_ (fun h => by dsimp only at h; omega) ?_
            (by dsimp only; omega)
          · intro g' h; cases at_.symm.trans h; dsimp only; grind
          · have := rest_step more
            dsimp only
            grind
        · simp only [more,↓reduceIte]
          have none := rest_last (arr := arr) (i := d.idx) (by omega)
          cases q with
          | zero => exfalso; grind
          | succ q =>
            refine dashLoop_enough line dm pen segs arr long extra fuel _ _ q (by dsimp only; omega) ?_
              (fun h => by dsimp only at h; omega) ?_ ?_
            · intro g' h; cases at_.symm.trans h; dsimp only; grind
            · have := whole (arr := arr) (by omega)
              have : ((q+1 : Nat) : Rat) = q + 1 := by simp
              dsimp only
              grind
            · dsimp only
              have : (q+1) * arr.size = q * arr.size + arr.size := Nat.succ_mul ..
              omega
      · split
        · refine dashLoop_enough line dm pen segs arr long extra fuel _ _ q inside next (fun _ => rfl) ?_
            (by dsimp only; omega)
          dsimp only
          grind
        · refine dashLoop_enough line dm pen segs arr long extra fuel _ _ q inside next (fun _ => rfl) ?_
            (by dsimp only; omega)
          dsimp only
          grind

private theorem div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  refine Rat.not_lt.mp fun h => ?_
  rw [Rat.div_lt_iff hb,Rat.zero_mul] at h
  exact absurd h (Rat.not_lt.mpr ha)

private theorem sqrtQ_nonneg (q : Rat) : 0 ≤ sqrtQ q := by
  have pos : (0 : Rat) < (sqrtDen q : Nat) := by
    exact_mod_cast Nat.mul_pos q.den_pos (Nat.pow_pos (by decide))
  exact div_nonneg (by exact_mod_cast Nat.zero_le _) pos

/-- A segment has no negative length. -/
theorem mkSegs_len (pen : Pen) (metric : Metric) (pts : Array (FPt × Bool)) :
    ∀ g ∈ mkSegs pen metric pts, 0 ≤ g.len := by
  unfold mkSegs
  split
  · intro g m; exact absurd m (Array.not_mem_empty g)
  · rename_i a b _
    refine Array.foldl_induction (motive := fun _ (acc : Array SegG × FPt × Bool) => ∀ g ∈ acc.1, 0 ≤ g.len)
      (fun g m => absurd m (Array.not_mem_empty g)) ?_
    intro i acc ih g m
    split at m
    · exact ih g m
    · rcases Array.mem_push.mp m with m | rfl
      · exact ih g m
      · unfold mkSeg
        cases metric <;> exact sqrtQ_nonneg _

private theorem dashSetup_spec {line : StrokeStyle} {arr : Array Rat} {per ph : Rat}
    (h : dashSetup line = some (arr,per,ph)) :
    (∀ x ∈ arr, 0 ≤ x) ∧ per = arr.toList.sum ∧ 0 < per := by
  simp only [dashSetup] at h
  split at h
  · cases h
  · rename_i valid
    simp only [Bool.or_eq_true,not_or,Array.any_eq_true',decide_eq_true_eq,not_exists,not_and] at valid
    have each : ∀ x ∈ line.dash, 0 ≤ x := fun x m => Rat.not_lt.mp (valid.2 x m)
    have twice : ∀ x ∈ (if line.dash.size % 2 = 1 then line.dash ++ line.dash else line.dash), 0 ≤ x := by
      intro x m
      split at m
      · rcases Array.mem_append.mp m with m | m <;> exact each x m
      · exact each x m
    generalize (if line.dash.size % 2 = 1 then line.dash ++ line.dash else line.dash) = a at h twice
    split at h
    · cases h
    · rename_i pos
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,_⟩ := h
      exact ⟨twice,by rw [← Array.foldl_toList,List.sum_eq_foldl],Rat.not_le.mp pos⟩

private theorem dashStart_spec (arr : Array Rat) (ph : Rat) (each : ∀ x ∈ arr, 0 ≤ x) (some : 0 < arr.size) :
    ∀ fuel idx cum, (dashStartGo arr ph fuel idx cum).1 < arr.size ∧ 0 ≤ (dashStartGo arr ph fuel idx cum).2
  | 0, _, _ => ⟨some,by simp only [dashStartGo,Array.getElem?_eq_getElem some]; exact each _ (Array.getElem_mem _)⟩
  | fuel+1, idx, cum => by
    rw [dashStartGo]
    split
    · exact ⟨some,by simp only [Array.getElem?_eq_getElem some]; exact each _ (Array.getElem_mem _)⟩
    · rename_i a at_
      split
      · refine ⟨(Array.getElem?_eq_some_iff.mp at_).1,?_⟩
        dsimp only
        grind
      · exact dashStart_spec arr ph each some fuel (idx+1) _

private theorem totalLen_eq (segs : Array SegG) : totalLen segs = ahead segs 0 := by
  rw [totalLen,ahead,List.drop_zero,List.sum_eq_foldl,List.foldl_map,Array.foldl_toList]

/-- **The dash budget is enough.** The rounds that `strokeSub` allows reach the end of the line. -/
theorem dash_fuel (line : StrokeStyle) (dm : Int) (pen : Pen) (metric : Metric) (pts : Array (FPt × Bool))
    {arr : Array Rat} {per ph : Rat} (h : dashSetup line = some (arr,per,ph)) (extra : Nat) (es : Array Edge) :
    let segs := mkSegs pen metric pts
    let st := dashStartGo arr ph arr.size 0 0
    let fuel := segs.size + dashEstimate arr per segs + 1
    dashLoop line dm pen segs arr (fuel+extra) {idx := st.1, rem := st.2} es =
      dashLoop line dm pen segs arr fuel {idx := st.1, rem := st.2} es := by
  intro segs st fuel
  obtain ⟨each,rfl,pos⟩ := dashSetup_spec h
  have some : 0 < arr.size := by
    rcases Nat.eq_zero_or_pos arr.size with z | p
    · rw [Array.eq_empty_of_size_eq_zero z] at pos
      exact absurd pos (by decide)
    · exact p
  have long : ∀ g ∈ segs, 0 ≤ g.len := mkSegs_len pen metric pts
  obtain ⟨inside,left⟩ := dashStart_spec arr ph each some arr.size 0 0
  have later : 0 ≤ rest arr st.1 := sum_nonneg fun x m => each x (Array.mem_toList_iff.mp (List.mem_of_mem_drop m))
  have total := ahead_nonneg long 0
  let k := (totalLen segs / arr.toList.sum).floor
  have floor : totalLen segs < ((k+1 : Int) : Rat) * arr.toList.sum :=
    (Rat.div_lt_iff pos).mp (Rat.lt_floor_add_one _)
  have k0 : 0 ≤ k := Rat.le_floor_iff.mpr (by
    rw [Rat.intCast_zero,totalLen_eq]
    exact div_nonneg total pos)
  have cast : ((k.toNat+1 : Nat) : Rat) = ((k+1 : Int) : Rat) := by
    rw [← Rat.intCast_natCast]
    congr 1
    omega
  refine dashLoop_enough line dm pen segs arr long extra fuel _ es (k.toNat+1) inside
    (fun g h => long g (Array.mem_of_getElem? h)) (fun _ => rfl) ?_ ?_
  · dsimp only
    rw [cast,← totalLen_eq]
    have : 0 ≤ st.2 := left
    grind
  · dsimp only [fuel,dashEstimate]
    have e : arr.size * (k.toNat+2) = (k.toNat+1) * arr.size + arr.size := by
      rw [Nat.mul_comm,show k.toNat+2 = (k.toNat+1)+1 by omega,Nat.succ_mul]
    change _ ≤ segs.size + (arr.size * (k.toNat+2) + 2) + 1
    omega

end Stroke
end LeanGtk.Raster
