import LeanGtk.Spec.Correctness.MacMerge

/-! # Merging the input that waits on macOS (Plan.md §4.1 S-7, §4.6 H-3, H-9) -/

namespace LeanGtk.Proofs
open Mac Spec.MacMerge

/-- By the second record itself. -/
theorem mac_merge_moves : Spec.mac_merge_moves := fun _ _ _ _ _ k h => Merge.join?_move k h

private theorem same_end {x y : Int} (h : 0 ≤ x ∧ 0 ≤ y ∨ x ≤ 0 ∧ y ≤ 0) : SameEnd x y := by
  intro low high offset lo hi
  simp only [clamp]
  omega

/-- The record is read back before it is used. -/
theorem mac_merge_scroll : Spec.mac_merge_scroll := by
  intro lim a b c e k h
  obtain ⟨f, kf, ⟨p, q, place, mods, x, y, lx, ly⟩, read, _, rest⟩ := Merge.join?_scroll k h
  exact ⟨f, kf, p, q, place, mods, ⟨read, lx, ly⟩, rest, same_end x, same_end y⟩

private theorem one_event (lim : Limits) (r : Magnify.Report) (phase : Magnify.phases r.phase = [.changed])
    (lo : MagnifyEvent.least ≤ r.change.toInt) (hi : r.change.toInt ≤ MagnifyEvent.most) :
    ∃ x : MagnifyEvent, (r.events lim).map pinch? = [some x] ∧ x.phase = .changed ∧
      some x.position = (pinch? (RawEvent.clamp lim (.magnify ⟨.changed, r.place, 0⟩))).map (·.position) ∧
      x.change = r.change.toInt ∧ x.factor = 1 + (r.change.toInt : Rat) / 65536 := by
  have same : MagnifyEvent.bounded ⟨.changed, r.place, r.change.toInt⟩ = ⟨.changed, r.place, r.change.toInt⟩ :=
    MagnifyEvent.bounded_same _ ⟨lo, hi, nofun⟩
  simp only [Magnify.Report.events, r.samples_eq, phase, List.map_cons, List.map_nil, RawEvent.clamp, pinch?, same]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

private theorem product_near (a b : Int) :
    (1 + (Merge.product a b : Rat) / 65536) - (1 + (a : Rat) / 65536) * (1 + (b : Rat) / 65536) < 1 / 65536 ∧
    (1 + (a : Rat) / 65536) * (1 + (b : Rat) / 65536) - (1 + (Merge.product a b : Rat) / 65536) < 1 / 65536 := by
  unfold Merge.product
  generalize hq : (a * b + 32768) / 65536 = q
  have lo : 65536 * q ≤ a * b + 32768 := by omega
  have hi : a * b + 32768 < 65536 * q + 65536 := by omega
  have lo := Rat.intCast_le_intCast.mpr lo
  have hi := Rat.intCast_lt_intCast.mpr hi
  simp only [Rat.intCast_add, Rat.intCast_mul] at *
  constructor <;> grind

/-- Two factors that both make larger, or both smaller: once at the end of the interval, always there. -/
private theorem same_scale {x y : Rat} (py : 0 < y) (h : 1 ≤ x ∧ 1 ≤ y ∨ x ≤ 1 ∧ y ≤ 1) :
    SameScale x y := by
  intro low high scale pos lo hi
  have ps : 0 < scale := by grind
  rw [← Rat.mul_assoc]
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have up : scale ≤ scale * x := by
      have := Rat.mul_le_mul_of_nonneg_left hx (Rat.le_of_lt ps); grind
    by_cases c : scale * x ≤ high
    · have : limit low high (scale * x) = scale * x := by unfold limit; grind
      rw [this]
    · have e : limit low high (scale * x) = high := by unfold limit; grind
      have a : high ≤ high * y := by
        have := Rat.mul_le_mul_of_nonneg_left hy (show (0 : Rat) ≤ high by grind); grind
      have b : high * y ≤ scale * x * y := Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt py)
      rw [e]; unfold limit; grind
  · have down : scale * x ≤ scale := by
      have := Rat.mul_le_mul_of_nonneg_left hx (Rat.le_of_lt ps); grind
    by_cases c : low ≤ scale * x
    · have : limit low high (scale * x) = scale * x := by unfold limit; grind
      rw [this]
    · have e : limit low high (scale * x) = low := by unfold limit; grind
      have a : low * y ≤ low := by
        have := Rat.mul_le_mul_of_nonneg_left hy (Rat.le_of_lt pos); grind
      have b : scale * x * y ≤ low * y := Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt py)
      rw [e]; unfold limit; grind

private theorem factors {a b : Int} (la : MagnifyEvent.least ≤ a) (lb : MagnifyEvent.least ≤ b)
    (h : 0 ≤ a ∧ 0 ≤ b ∨ a ≤ 0 ∧ b ≤ 0) :
    SameScale (1 + (a : Rat) / 65536) (1 + (b : Rat) / 65536) := by
  have la := Rat.intCast_le_intCast.mpr la
  have lb := Rat.intCast_le_intCast.mpr lb
  simp only [MagnifyEvent.least] at la lb
  refine same_scale (by grind) ?_
  rcases h with ⟨x, y⟩ | ⟨x, y⟩ <;> have x := Rat.intCast_le_intCast.mpr x <;>
    have y := Rat.intCast_le_intCast.mpr y
  · left; constructor <;> grind
  · right; constructor <;> grind

/-- The rounding is at most half a unit. -/
theorem mac_merge_pinch : Spec.mac_merge_pinch := by
  intro lim a b c r k h
  obtain ⟨s, ks, ⟨place, way, ra, rb, sa, sb, lo, hi⟩, t, _, kt, _, pt, change⟩ := Merge.join?_pinch k h
  obtain ⟨x, ex, px, qx, cx, fx⟩ := one_event lim r (Merge.kind_pinch.1 k).2 ra rb
  obtain ⟨y, ey, py, qy, cy, fy⟩ := one_event lim s (Merge.kind_pinch.1 ks).2 sa sb
  obtain ⟨z, ez, pz, qz, _, fz⟩ := one_event lim t (Merge.kind_pinch.1 kt).2 (change ▸ lo) (change ▸ hi)
  rw [place] at qx
  rw [pt] at qz
  have same := factors ra sa way
  rw [← fx, ← fy] at same
  have near := product_near r.change.toInt s.change.toInt
  rw [← change, ← fx, ← fy, ← fz] at near
  exact ⟨s, t, ks, (Merge.kind_pinch.1 kt).1, place, pt, x, y, z, ex, ey, ez, by rw [cx, cy]; exact way, px, py, pz,
    Option.some.inj (qz.trans qx.symm), Option.some.inj (qz.trans qy.symm), near.1, near.2, same⟩

private theorem alike_trans {lim : Limits} {a b c : ByteArray} (h : Alike lim a b) (k : Alike lim b c) :
    Alike lim a c := by
  unfold Alike at *
  cases ka : Merge.kind lim a <;> cases kb : Merge.kind lim b <;> cases kc : Merge.kind lim c <;>
    simp_all

private theorem join_alike {lim : Limits} {a b c : ByteArray} (h : Merge.join? lim a b = some c) :
    Alike lim a c ∧ Alike lim b c := by
  unfold Alike
  cases k : Merge.kind lim a with
  | move e =>
    obtain ⟨rfl, f, kf, _⟩ := Merge.join?_move k h
    simp [kf]
  | scroll e =>
    obtain ⟨f, kf, _, _, kc, _⟩ := Merge.join?_scroll k h
    simp [kf, kc]
  | pinch r =>
    obtain ⟨s, ks, _, t, _, kt, _⟩ := Merge.join?_pinch k h
    simp [ks, kt]
  | other => rw [Merge.join?_other k] at h; cases h

private theorem group_alike {lim : Limits} {out : ByteArray} (rest : List ByteArray) :
    ∀ a, rest.foldlM (Merge.join? lim) a = some out → a :: rest = [out] ∨ ∀ r ∈ a :: rest, Alike lim r out := by
  induction rest with
  | nil => intro a h; cases h; exact .inl rfl
  | cons b bs ih =>
    intro a h
    cases j : Merge.join? lim a b with
    | none => simp [List.foldlM_cons, j] at h
    | some c =>
      have h : bs.foldlM (Merge.join? lim) c = some out := by simpa [List.foldlM_cons, j] using h
      obtain ⟨ac, bc⟩ := join_alike j
      right
      rcases ih c h with one | all
      · cases one
        simp [ac, bc]
      · have co := all c (by simp)
        intro r mem
        simp only [List.mem_cons] at mem
        rcases mem with rfl | rfl | mem
        · exact alike_trans ac co
        · exact alike_trans bc co
        · exact all r (by simp [mem])

private theorem group_last {lim : Limits} {out : ByteArray} {e : PointerEvent}
    (k : Merge.kind lim out = .move e) (rest : List ByteArray) :
    ∀ a, rest.foldlM (Merge.join? lim) a = some out → (a :: rest).getLast? = some out := by
  induction rest with
  | nil => intro a h; cases h; rfl
  | cons b bs ih =>
    intro a h
    cases j : Merge.join? lim a b with
    | none => simp [List.foldlM_cons, j] at h
    | some c =>
      have h : bs.foldlM (Merge.join? lim) c = some out := by simpa [List.foldlM_cons, j] using h
      have last := ih c h
      cases bs with
      | nil =>
        cases h
        have ac := (join_alike j).1
        unfold Alike at ac
        rw [k] at ac
        cases ka : Merge.kind lim a with
        | move => rw [(Merge.join?_move ka j).1]; rfl
        | _ => simp [ka] at ac
      | cons d ds => simpa [List.getLast?_cons_cons] using last

/-- The groups of `run`, from a held record that stands for the records `before`. -/
private theorem groups (lim : Limits) (bs : List ByteArray) : ∀ (h : Merge.Held) (before : List ByteArray),
    Stands lim before h.record → h.count = before.length → h.count ≤ max 1 lim.eventQueue →
    ∃ gs : List (List ByteArray × ByteArray), gs.flatMap (·.1) = before ++ bs ∧ gs.map (·.2) = h.run lim bs ∧
      ∀ g ∈ gs, Stands lim g.1 g.2 ∧ g.1.length ≤ max 1 lim.eventQueue := by
  induction bs with
  | nil =>
    intro h before stands count few
    exact ⟨[(before, h.record)], by simp, rfl, by simpa [← count] using ⟨stands, few⟩⟩
  | cons b bs ih =>
    intro h before stands count few
    cases j : h.add? lim b with
    | none =>
      obtain ⟨gs, flat, outs, all⟩ := ih (.start b) [b] ⟨b, [], rfl, rfl⟩ rfl (Nat.le_max_left ..)
      refine ⟨(before, h.record) :: gs, by simp [flat], by rw [Merge.Held.run_none j]; simp [outs, Merge.run], ?_⟩
      intro g mem
      rcases List.mem_cons.1 mem with rfl | mem
      · exact ⟨stands, count ▸ few⟩
      · exact all g mem
    | some k =>
      obtain ⟨room, joined, more⟩ := Merge.Held.add?_eq.1 j
      obtain ⟨first, rest, rfl, fold⟩ := stands
      obtain ⟨gs, flat, outs, all⟩ := ih k (first :: rest ++ [b])
        ⟨first, rest ++ [b], rfl, by simp [List.foldlM_append, fold, joined]⟩
        (by simp [more, count]) (by omega)
      exact ⟨gs, by simpa using flat, by rw [Merge.Held.run_some j, outs], all⟩

private theorem run_groups (lim : Limits) (records : List ByteArray) :
    ∃ gs : List (List ByteArray × ByteArray), gs.flatMap (·.1) = records ∧ gs.map (·.2) = Merge.run lim records ∧
      ∀ g ∈ gs, Stands lim g.1 g.2 ∧ g.1.length ≤ max 1 lim.eventQueue := by
  cases records with
  | nil => exact ⟨[], rfl, rfl, nofun⟩
  | cons a rest => exact groups lim rest (.start a) [a] ⟨a, [], rfl, rfl⟩ rfl (Nat.le_max_left ..)

private theorem alike_known {lim : Limits} {a b : ByteArray} (h : Alike lim a b) :
    Merge.kind lim a ≠ .other ∧ Merge.kind lim b ≠ .other := by
  unfold Alike at h
  cases ka : Merge.kind lim a <;> cases kb : Merge.kind lim b <;> simp_all

private theorem group_others {lim : Limits} {g : List ByteArray × ByteArray}
    (nonempty : g.1 ≠ []) (h : g.1 = [g.2] ∨ ∀ r ∈ g.1, Alike lim r g.2) :
    g.1.filter (Merge.kind lim · = .other) = [g.2].filter (Merge.kind lim · = .other) := by
  rcases h with one | all
  · rw [one]
  · obtain ⟨r, mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    have out := (alike_known (all r mem)).2
    rw [List.filter_eq_nil_iff.2 fun r mem => by simpa using (alike_known (all r mem)).1]
    simp [out]

/-- By the groups that the fold makes. -/
theorem mac_merge_order : Spec.mac_merge_order := by
  intro lim records
  obtain ⟨gs, flat, outs, all⟩ := run_groups lim records
  have each : ∀ g ∈ gs, Stands lim g.1 g.2 ∧ (g.1 = [g.2] ∨ ∀ r ∈ g.1, Alike lim r g.2) ∧
      ∀ e, Merge.kind lim g.2 = .move e → g.1.getLast? = some g.2 := by
    intro g mem
    obtain ⟨first, rest, eq, fold⟩ := (all g mem).1
    exact ⟨(all g mem).1, eq ▸ group_alike rest first fold, fun e k => eq ▸ group_last k rest first fold⟩
  refine ⟨⟨gs, flat, outs, each⟩, ?_⟩
  rw [← outs, ← flat]
  clear flat outs all
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨⟨_, _, eq, _⟩, alike, _⟩ := each g (by simp)
    rw [List.map_cons, List.flatMap_cons, List.filter_append, group_others (by simp [eq]) alike,
      ← ih fun g mem => each g (by simp [mem])]
    exact List.filter_append (l₁ := [g.2]) _

/-- Every group has a record. -/
theorem mac_merge_bounded : Spec.mac_merge_bounded := by
  intro lim records
  obtain ⟨gs, flat, outs, all⟩ := run_groups lim records
  refine ⟨?_, gs, flat, outs, all⟩
  rw [← outs, ← flat]
  clear flat outs
  induction gs with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨⟨_, _, eq, _⟩, _⟩ := all g (by simp)
    have := ih fun g mem => all g (by simp [mem])
    simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons, eq]
    omega

end LeanGtk.Proofs
