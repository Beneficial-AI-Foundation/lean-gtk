import LeanGtk.Spec.Correctness.MacPresent
import LeanGtk.Proofs.Correctness.PartialPresent
import LeanGtk.Backend.Wayland.Backend

/-! # AppKit layer surfaces with damage (Plan.md §4.10 B-8, §8.4 "present", R-4, R-10)

The lemmas on absorbed damage repeat private ones of `Backend/Wayland/Shm`.
-/

namespace LeanGtk.Proofs
open Mac.Surfaces Spec.MacPresent
open Wayland.Shm (Area Missed absorb areaCap Covers Lacks argb size_argb)

variable {lim : Limits}

/-! ## Damage as whole rows -/

/-- Whole rows of a surface. -/
def Rowed (w h : Nat) (a : Area) : Prop :=
  a.x0 = 0 ∧ a.x1 = w ∧ a.y0 ≤ a.y1 ∧ a.y1 ≤ h

/-- An area is empty if one of its sides is. -/
theorem area_empty_iff (a : Area) : a.isEmpty = true ↔ a.x1 ≤ a.x0 ∨ a.y1 ≤ a.y0 := by
  simp only [Area.isEmpty,Bool.or_eq_true,decide_eq_true_eq]

/-- A band that is not empty consists of whole rows of the surface. -/
theorem band_rowed (w h : Nat) (d : IRect) (ne : (band w h d).isEmpty = false) :
    Rowed w h (band w h d) := by
  unfold band at *
  dsimp only at *
  split at ne
  · simp [Area.isEmpty] at ne
  · rename_i k
    rw [ite_eq_right k]
    rw [area_empty_iff] at k
    simp only [Area.clip,Surface.clipHi,Surface.clipLo] at k ⊢
    refine ⟨rfl,rfl,?_,?_⟩ <;> dsimp only <;> omega

/-- The band contains every pixel of the damage. -/
theorem band_has {w h x y : Nat} {d : IRect} (hx : x < w) (hy : y < h)
    (k : d.contains ⟨x,y⟩) : (band w h d).Has x y := by
  have a := Surface.clip_mem (a := d.x0) (b := d.x1) hx
  have b := Surface.clip_mem (a := d.y0) (b := d.y1) hy
  simp only [GRect.contains] at k
  have ne : ¬ (Area.clip w h d).isEmpty = true := by
    rw [area_empty_iff]
    simp only [Area.clip]
    omega
  unfold band
  dsimp only
  rw [ite_eq_right ne]
  simp only [Area.Has,Area.clip]
  omega

private theorem not_empty {a : Area} {x y : Nat} (h : a.Has x y) : a.isEmpty = false := by
  simp only [Area.Has] at h
  simp only [Area.isEmpty,Bool.or_eq_false_iff,decide_eq_false_iff_not]
  omega

private theorem within_has {a b : Area} {x y : Nat} (h : a.within b = true) (k : a.Has x y) :
    b.Has x y := by
  simp only [Area.within,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [Area.Has] at *
  omega

/-- What is remembered about a surface is short and made of whole rows. -/
private def Short (lim : Limits) (w h : Nat) (m : Missed) : Prop :=
  ∀ ds, m = some ds → ds.length ≤ areaCap lim ∧ ∀ a ∈ ds, Rowed w h a

private theorem absorb_short {w h : Nat} {d : IRect} {m : Missed} (hm : Short lim w h m) :
    Short lim w h (absorb lim w h (band w h d) m) := by
  intro t ht
  cases m with
  | none => simp [absorb] at ht
  | some ds =>
    have old := hm ds rfl
    simp only [absorb] at ht
    split at ht
    · cases ht; exact old
    · rename_i c
      split at ht
      · rename_i ok
        cases ht
        refine ⟨ok.1,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact band_rowed _ _ _ (by
            cases e : (band w h d).isEmpty
            · rfl
            · simp [e] at c)
        · exact old.2 a (List.mem_filter.mp ha).1
      · contradiction

private theorem absorb_has {w h x y : Nat} {d : Area} {ds t : List Area}
    (ok : absorb lim w h d (some ds) = some t) (k : d.Has x y ∨ ∃ a ∈ ds, a.Has x y) :
    ∃ a ∈ t, a.Has x y := by
  simp only [absorb] at ok
  split at ok
  · rename_i c
    cases ok
    rcases k with k|k
    · rw [not_empty k,Bool.false_or,List.any_eq_true] at c
      obtain ⟨b,hb,c⟩ := c
      exact ⟨b,hb,within_has c k⟩
    · exact k
  · split at ok
    · cases ok
      rcases k with k|⟨a,ha,k⟩
      · exact ⟨d,List.mem_cons_self,k⟩
      · cases c : a.within d with
        | true => exact ⟨d,List.mem_cons_self,within_has c k⟩
        | false => exact ⟨a,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨ha,by simp [c]⟩),k⟩
    · contradiction

/-- A byte of the converted frame. -/
theorem rd_argb (s : Surface) {x y k : Nat} (hx : x < s.w) (hy : y < s.h) (hk : k < 4) :
    Buf.rd (argb s) (Surface.off s.w x y + k) = PixelFormat.bgra.encode (s.chanAt x y) k := by
  have fit := Surface.off_add_le (w := s.w) (h := s.h) (x := x) (n := 1) hx hy
  rw [argb,Surface.off,PixelFormat.rd_toServerRow _ _ hk (by
    rw [s.size_eq]; unfold Surface.off at *; omega)]
  congr 1
  funext c
  rw [Surface.chanAt_of_inB (show s.InB x y from ⟨by omega,by omega,by omega,by omega⟩)]
  rfl

/-- The surface still lacks at most the old areas and the new damage. -/
private theorem lacks_absorb {w h : Nat} {m : Missed} {b : ByteArray} {o s : Surface} {d : IRect}
    (ow : o.w = w) (oh : o.h = h) (sw : s.w = w) (sh : s.h = h) (cov : Covers (some o) s d)
    (old : Lacks b 0 o m) : Lacks b 0 s (absorb lim w h (band w h d) m) := by
  subst sw sh
  intro ds eq x y k hx hy hk out
  cases m with
  | none => simp [absorb] at eq
  | some prior =>
    have nd : ¬ d.contains ⟨x,y⟩ := fun h => out (absorb_has eq (.inl (band_has hx hy h)))
    have np : ¬ ∃ a ∈ prior, a.Has x y := fun h => out (absorb_has eq (.inr h))
    have before := old prior rfl x y k (ow ▸ hx) (oh ▸ hy) hk np
    rw [ow] at before
    rw [before,rd_argb s hx hy hk]
    have e := rd_argb o (ow ▸ hx) (oh ▸ hy) hk
    rw [ow] at e
    rw [e]
    have same := cov o rfl ow oh x y hx hy nd
    unfold PixelFormat.encode
    split
    · rename_i c hc
      refine same c ?_
      match k,hk,hc with
      | 0,_,h => cases h; decide
      | 1,_,h => cases h; decide
      | 2,_,h => cases h; decide
      | 3,_,h => cases h; decide
    · rfl

/-! ## Writing rows -/

/-- Converted rows are a contiguous part of the converted frame. -/
theorem rows_spec (s : Surface) (a : Area) (ha : Rowed s.w s.h a) :
    (rows s a).size = 4*s.w*(a.y1-a.y0) ∧
    ∀ n, n < 4*s.w*(a.y1-a.y0) → Buf.rd (rows s a) n = Buf.rd (argb s) (4*s.w*a.y0+n) := by
  have raw := Surface.rectBytes_spec_raw .bgra s a.rect
  simp only [Rowed] at ha
  have ex : Surface.clipLo a.rect.x0 s.w = 0 := by simp only [Area.rect,Surface.clipLo]; omega
  have ey : Surface.clipLo a.rect.y0 s.h = a.y0 := by simp only [Area.rect,Surface.clipLo]; omega
  have fx : Surface.clipHi a.rect.x0 a.rect.x1 s.w = s.w := by
    simp only [Area.rect,Surface.clipHi,Surface.clipLo]; omega
  have fy : Surface.clipHi a.rect.y0 a.rect.y1 s.h = a.y1 := by
    simp only [Area.rect,Surface.clipHi,Surface.clipLo]; omega
  simp only [ex,ey,fx,fy,Nat.sub_zero,Nat.zero_add] at raw
  obtain ⟨size,bytes,_⟩ := raw
  refine ⟨size,fun n hn => ?_⟩
  have pos : 0 < s.w := by
    apply Nat.pos_of_ne_zero
    intro z
    simp [z] at hn
  obtain ⟨p,ep⟩ : ∃ p, p = n/4 := ⟨_,rfl⟩
  obtain ⟨i,ei⟩ : ∃ i, i = p % s.w := ⟨_,rfl⟩
  obtain ⟨j,ej⟩ : ∃ j, j = p / s.w := ⟨_,rfl⟩
  have hi : i < s.w := ei ▸ Nat.mod_lt _ pos
  have hj : j < a.y1-a.y0 := ej ▸ (Nat.div_lt_iff_lt_mul pos).mpr (by
    rw [Nat.mul_assoc,Nat.mul_comm s.w] at hn; omega)
  have hp : j * s.w + i = p := by rw [ei,ej,Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hk : n % 4 < 4 := Nat.mod_lt _ (by decide)
  have hn' : n = 4*(j*s.w+i) + n%4 := by rw [hp]; omega
  have pixel := bytes i j (n%4) hi hj hk
  rw [← hn'] at pixel
  have at' : 4*s.w*a.y0+n = Surface.off s.w i (a.y0+j) + n%4 := by
    simp only [Surface.off,Nat.add_mul]
    rw [Nat.mul_assoc,Nat.mul_comm s.w]
    omega
  rw [at',rd_argb s hi (by omega) hk]
  exact pixel

private theorem put_self {n : Native} {i : Nat} {p : Plane} (h : n.surfaces i = some p) :
    n.put i p = n := by
  unfold Native.put
  congr 1
  funext j
  split
  · rename_i e; rw [e,h]
  · rfl

private theorem put_put (n : Native) (i : Nat) (p q : Plane) : (n.put i p).put i q = n.put i q := by
  unfold Native.put
  congr 1
  funext j
  dsimp only
  split <;> rfl

private theorem put_at (n : Native) (i : Nat) (p : Plane) : (n.put i p).surfaces i = some p := by
  simp [Native.put]

private theorem run_bind {α β : Type} {x : StateM Native α} {f : α → StateM Native β}
    {n r : Native} {a : α} (h : x.run n = (a,r)) : (x >>= f).run n = (f a).run r := by
  show (x.run n |> fun q => (f q.1).run q.2) = _
  rw [h]

private theorem small (n : Nat) (h : n < 2^32) : n.toUInt32.toNat = n := by
  rw [Nat.toUInt32_eq,UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

/-- Writing areas changes one surface only, raises no fault, and on success
leaves the new frame's bytes wherever they were already or were written. -/
private theorem upload_spec (s : Surface) (hh : s.h < 2^32) {i : Nat} (hi : i < 2^32)
    (as : List Area) (ha : ∀ a ∈ as, Rowed s.w s.h a) (n : Native) (b : ByteArray)
    (at' : n.surfaces i = some ⟨s.w,s.h,b⟩) (size : b.size = 4*s.w*s.h)
    (idle : n.held i = false) (off : n.showing i = false) :
    ∃ ok c, (upload native i s as).run n = (ok,n.put i ⟨s.w,s.h,c⟩) ∧ c.size = 4*s.w*s.h ∧
      (ok = true → ∀ x y k, x < s.w → y < s.h → k < 4 →
        (Buf.rd b (Surface.off s.w x y + k) = Buf.rd (argb s) (Surface.off s.w x y + k) ∨
          ∃ a ∈ as, a.Has x y) →
        Buf.rd c (Surface.off s.w x y + k) = Buf.rd (argb s) (Surface.off s.w x y + k)) := by
  induction as generalizing n b with
  | nil =>
    refine ⟨true,b,?_,size,fun _ x y k _ _ _ h => ?_⟩
    · rw [put_self at']; rfl
    · rcases h with h|⟨_,h,_⟩
      · exact h
      · contradiction
  | cons a as ih =>
    have ra := ha a List.mem_cons_self
    obtain ⟨rs,rb⟩ := rows_spec s a ra
    simp only [Rowed] at ra
    have total : 4*s.w*a.y0 + (rows s a).size ≤ 4*s.w*s.h := by
      rw [rs,← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    have whole : (rows s a).size % (4*s.w) = 0 := by rw [rs]; exact Nat.mul_mod_right ..
    obtain ⟨code,ec⟩ : ∃ code, code = n.answers.write a.y0.toUInt32 (rows s a) := ⟨_,rfl⟩
    have call : (native.write i.toUInt32 a.y0.toUInt32 (rows s a)).run n =
        if code = 0 then (0,n.put i ⟨s.w,s.h,(rows s a).copySlice 0 b (4*s.w*a.y0) (rows s a).size⟩)
        else (code,n.put i ⟨s.w,s.h,Buf.build (4*s.w*s.h) (Buf.rd n.answers.torn)⟩) := by
      show n.write i.toUInt32.toNat a.y0.toUInt32.toNat _ _ = _
      rw [small _ hi,small _ (by omega),← ec]
      unfold Native.write
      rw [at']
      dsimp only
      rw [Buf.ite_neg (by rw [idle,off,whole]; simp; omega)]
    by_cases zero : code = 0
    · rw [Buf.ite_pos zero] at call
      have csize := Buf.size_copySlice (rows s a) b 0 (4*s.w*a.y0) (rows s a).size (by omega)
      obtain ⟨ok,c,run,cs,good⟩ := ih (fun a h => ha a (List.mem_cons_of_mem _ h))
        (n.put i ⟨s.w,s.h,(rows s a).copySlice 0 b (4*s.w*a.y0) (rows s a).size⟩) _
        (put_at ..) (csize.trans size) idle off
      refine ⟨ok,c,?_,cs,fun h x y k hx hy hk has => good h x y k hx hy hk ?_⟩
      · rw [put_put] at run
        rw [← run,upload,run_bind call]
        rfl
      · have copied := Buf.rd_copySlice (rows s a) b 0 (4*s.w*a.y0) (rows s a).size (by omega)
          (by omega) (Surface.off s.w x y + k)
        have here : a.Has x y → Buf.rd ((rows s a).copySlice 0 b (4*s.w*a.y0) (rows s a).size)
            (Surface.off s.w x y + k) = Buf.rd (argb s) (Surface.off s.w x y + k) := by
          intro h
          simp only [Area.Has] at h
          have lo := Nat.mul_le_mul_right s.w h.2.2.1
          have hi := Nat.mul_le_mul_right s.w (Nat.succ_le_of_lt h.2.2.2)
          have e : a.y0 * s.w + (a.y1-a.y0) * s.w = a.y1 * s.w := by
            rw [← Nat.add_mul]; congr 1; omega
          rw [Nat.succ_mul] at hi
          have e0 : 4*s.w*a.y0 = 4*(a.y0*s.w) := by rw [Nat.mul_assoc,Nat.mul_comm s.w]
          have e1 : 4*s.w*(a.y1-a.y0) = 4*((a.y1-a.y0)*s.w) := by rw [Nat.mul_assoc,Nat.mul_comm s.w]
          have inn : 4*s.w*a.y0 ≤ Surface.off s.w x y + k ∧
              Surface.off s.w x y + k < 4*s.w*a.y0 + (rows s a).size := by
            rw [rs,e0,e1]; unfold Surface.off; omega
          rw [copied,Buf.ite_pos inn,Nat.zero_add,rb _ (by omega)]
          congr 1
          omega
        rcases has with h|⟨q,hq,h⟩
        · left
          rw [copied]
          split
          · rename_i inn
            rw [Nat.zero_add,rb _ (by omega)]
            congr 1
            omega
          · exact h
        · rcases List.mem_cons.mp hq with rfl|hq
          · exact .inl (here h)
          · exact .inr ⟨q,hq,h⟩
    · rw [Buf.ite_neg zero] at call
      refine ⟨false,_,?_,(Buf.build_spec _ (Buf.rd n.answers.torn)).1,fun h => by contradiction⟩
      rw [upload,run_bind call,Buf.ite_neg zero]
      rfl

/-! ## The invariant between native calls -/

/-- What the backend knows is true of the shim. -/
private structure Good (lim : Limits) (p : Pool) (n : Native) (shown : Option Surface) : Prop where
  fault : n.fault = false
  count : p.slots.length ≤ cap
  planes : ∀ i, i < p.slots.length → ∃ b, n.surfaces i = some ⟨p.width,p.height,b⟩ ∧
    b.size = 4*p.width*p.height
  free : ∀ i, p.slots.length ≤ i → n.surfaces i = none
  front : ∀ i, n.layer = .slot i → p.shown = some i ∧ i < p.slots.length
  short : ∀ m ∈ p.slots, Short lim p.width p.height m
  known : ∀ i ds b, p.slots[i]? = some (some ds) → n.surfaces i = some ⟨p.width,p.height,b⟩ →
    ∃ o, shown = some o ∧ o.w = p.width ∧ o.h = p.height ∧ Lacks b 0 o (some ds)

/-- Every surface misses the damage of the new frame. -/
private theorem absorbed {p : Pool} {n : Native} {shown : Option Surface} (g : Good lim p n shown)
    {s : Surface} {d : IRect} (sw : s.w = p.width) (sh : s.h = p.height) (cov : Covers shown s d)
    {i : Nat} {ds : List Area} {b : ByteArray} {m : Missed} (at' : p.slots[i]? = some m)
    (plane : n.surfaces i = some ⟨p.width,p.height,b⟩)
    (eq : absorb lim p.width p.height (band p.width p.height d) m = some ds) :
    Lacks b 0 s (some ds) := by
  cases m with
  | none => simp [absorb] at eq
  | some prior =>
    obtain ⟨o,rfl,ow,oh,old⟩ := g.known i prior b at' plane
    rw [← eq]
    exact lacks_absorb ow oh sw sh cov old

private theorem image_good {p : Pool} {n : Native} {shown : Option Surface} (g : Good lim p n shown)
    {s : Surface} {d : IRect} (sw : s.w = p.width) (sh : s.h = p.height) (cov : Covers shown s d)
    (w h : Nat) (b : ByteArray) :
    Good lim (p.advance lim d none) {n with layer := .image w h b} (some s) := by
  refine ⟨g.fault,?_,?_,?_,fun i h => by contradiction,?_,?_⟩
  · simpa [Pool.advance] using g.count
  · simpa [Pool.advance] using g.planes
  · simpa [Pool.advance] using g.free
  · intro m hm
    simp only [Pool.advance,List.mem_map] at hm
    obtain ⟨m,hm,rfl⟩ := hm
    exact absorb_short (g.short m hm)
  · intro i ds b at' plane
    simp only [Pool.advance,List.getElem?_map,Option.map_eq_some_iff] at at'
    obtain ⟨m,at',eq⟩ := at'
    exact ⟨s,rfl,sw,sh,absorbed g sw sh cov at' plane eq⟩

private theorem slot_good {p : Pool} {n : Native} {shown : Option Surface} (g : Good lim p n shown)
    {s : Surface} {d : IRect} (sw : s.w = p.width) (sh : s.h = p.height) (cov : Covers shown s d)
    {t : Nat} (full : n.surfaces t = some ⟨p.width,p.height,argb s⟩) :
    Good lim (p.advance lim d (some t)) {n with layer := .slot t} (some s) := by
  have base := image_good g sw sh cov 0 0 .empty
  refine ⟨g.fault,?_,?_,?_,fun i h => ?_,?_,?_⟩
  · simpa [Pool.advance] using g.count
  · simpa [Pool.advance] using g.planes
  · simpa [Pool.advance] using g.free
  · cases h
    refine ⟨rfl,?_⟩
    simp only [Pool.advance,List.length_set,List.length_map]
    apply Nat.lt_of_not_le
    intro k
    rw [g.free t k] at full
    contradiction
  · intro m hm
    simp only [Pool.advance] at hm
    rcases List.mem_or_eq_of_mem_set hm with hm|rfl
    · exact base.short m hm
    · intro ds h; cases h; simp
  · intro i ds b at' plane
    simp only [Pool.advance,List.getElem?_set] at at'
    split at at'
    · rename_i e
      split at at'
      · cases at'
        subst e
        rw [show n.surfaces t = _ from full] at plane
        cases plane
        refine ⟨s,rfl,sw,sh,fun _ _ x y k _ _ _ _ => ?_⟩
        rw [Nat.zero_add]
      · contradiction
    · exact base.known i ds b at' plane

private theorem forget_good {p : Pool} {n : Native} {shown : Option Surface}
    (g : Good lim p n shown) {i : Nat} (hi : i < p.slots.length) {c : ByteArray}
    (size : c.size = 4*p.width*p.height) :
    Good lim (p.forget i) (n.put i ⟨p.width,p.height,c⟩) shown := by
  refine ⟨g.fault,?_,?_,?_,fun j h => by simpa [Pool.forget] using g.front j h,?_,?_⟩
  · simpa [Pool.forget] using g.count
  · intro j hj
    simp only [Pool.forget,List.length_set] at hj
    simp only [Native.put]
    split
    · exact ⟨c,rfl,size⟩
    · exact g.planes j hj
  · intro j hj
    simp only [Pool.forget,List.length_set] at hj
    simp only [Native.put]
    rw [ite_eq_right (by omega)]
    exact g.free j hj
  · intro m hm
    rcases List.mem_or_eq_of_mem_set hm with hm|rfl
    · exact g.short m hm
    · intro ds h; contradiction
  · intro j ds b at' plane
    simp only [Pool.forget,List.getElem?_set] at at'
    split at at'
    · simp at at'
    · rename_i ne
      simp only [Native.put] at plane
      rw [ite_eq_right (fun h => ne h.symm)] at plane
      exact g.known j ds b at' plane

private theorem forget_advance (p : Pool) (i : Nat) (d : IRect) :
    (p.forget i).advance lim d (some i) = p.advance lim d (some i) := by
  simp only [Pool.advance,Pool.forget,List.map_set,List.set_set]

/-- The rows to write are in the surface and make up for all it missed. -/
private theorem areas_cover {p : Pool} {n : Native} {shown : Option Surface}
    (g : Good lim p n shown) {s : Surface} {d : IRect} (sw : s.w = p.width) (sh : s.h = p.height)
    (cov : Covers shown s d) {i : Nat} (hi : i < p.slots.length) {b : ByteArray}
    (plane : n.surfaces i = some ⟨p.width,p.height,b⟩) :
    (∀ a ∈ p.areas lim i d, Rowed p.width p.height a) ∧
    ∀ x y k, x < s.w → y < s.h → k < 4 →
      Buf.rd b (Surface.off s.w x y + k) = Buf.rd (argb s) (Surface.off s.w x y + k) ∨
        ∃ a ∈ p.areas lim i d, a.Has x y := by
  have at' : p.slots[i]? = some p.slots[i] := List.getElem?_eq_getElem hi
  have short := absorb_short (d := d) (g.short _ (List.getElem_mem hi))
  unfold Pool.areas
  rw [at',Option.getD_some]
  cases e : absorb lim p.width p.height (band p.width p.height d) p.slots[i] with
  | none =>
    rw [Option.getD_none]
    refine ⟨fun a ha => ?_,fun x y k hx hy _ => .inr ⟨_,List.mem_singleton_self _,?_⟩⟩
    · rw [List.mem_singleton] at ha
      subst ha
      exact ⟨rfl,rfl,Nat.zero_le _,Nat.le_refl _⟩
    · simp only [Area.Has]; omega
  | some ds =>
    rw [Option.getD_some]
    refine ⟨(short ds e).2,fun x y k hx hy hk => ?_⟩
    by_cases has : ∃ a ∈ ds, a.Has x y
    · exact .inr has
    · left
      have := absorbed g sw sh cov at' plane e ds rfl x y k hx hy hk has
      rwa [Nat.zero_add] at this

/-- Pixels determine all bytes. -/
private theorem whole_eq (s : Surface) {c : ByteArray} (size : c.size = 4*s.w*s.h)
    (h : ∀ x y k, x < s.w → y < s.h → k < 4 →
      Buf.rd c (Surface.off s.w x y + k) = Buf.rd (argb s) (Surface.off s.w x y + k)) :
    c = argb s := by
  apply Buf.ext_rd (size.trans (size_argb s).symm)
  intro n hn
  rw [size] at hn
  have pos : 0 < s.w := by
    apply Nat.pos_of_ne_zero
    intro z
    simp [z] at hn
  obtain ⟨p,ep⟩ : ∃ p, p = n/4 := ⟨_,rfl⟩
  have hp : p / s.w * s.w + p % s.w = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have := h (p % s.w) (p / s.w) (n%4) (Nat.mod_lt _ pos)
    ((Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.mul_assoc,Nat.mul_comm s.w] at hn; omega))
    (Nat.mod_lt _ (by decide))
  unfold Surface.off at this
  rw [hp,show 4*p+n%4 = n by omega] at this
  exact this

/-! ## One frame -/

private theorem resize_good {p : Pool} {n : Native} {shown : Option Surface}
    (g : Good lim p n shown) (w h : Nat) :
    ∃ q r, (resize native p w h).run n = (q,r) ∧ Good lim q r shown ∧ q.width = w ∧ q.height = h ∧
      r.answers = n.answers ∧ r.held = n.held ∧
      (p.width = w → p.height = h → q = p ∧ r = n) := by
  unfold resize
  by_cases e : p.width = w ∧ p.height = h
  · rw [ite_eq_left e]
    exact ⟨p,n,rfl,g,e.1,e.2,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩
  · rw [ite_eq_right e]
    refine ⟨{width := w,height := h},n.clear,rfl,?_,rfl,rfl,rfl,rfl,fun a b => absurd ⟨a,b⟩ e⟩
    refine ⟨g.fault,Nat.zero_le _,fun i h => absurd h (Nat.not_lt_zero _),fun _ _ => rfl,?_,
      fun m h => by contradiction,fun i ds b h => by simp at h⟩
    intro i h
    unfold Native.clear at h
    dsimp only at h
    split at h
    · split at h <;> contradiction
    · rename_i ne
      exact absurd h (ne i)

private theorem pick_some {p : Pool} {busy : UInt32} {i : Nat} (h : p.pick busy = some i) :
    i < p.slots.length ∧ p.shown ≠ some i ∧ busy.toNat.testBit i = false := by
  unfold Pool.pick at h
  have mem := List.mem_of_find?_eq_some h
  have ok := List.find?_some h
  simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,Bool.not_eq_true'] at ok
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
  exact ⟨Nat.mod_lt _ (by rw [List.mem_range] at hk; omega),ok⟩

private theorem reserve_good {p : Pool} {n : Native} {shown : Option Surface}
    (g : Good lim p n shown) (hw : p.width < 2^32) (hh : p.height < 2^32)
    (held : ∀ i, n.held i = n.answers.busy.toNat.testBit i) :
    ∃ q t r, (reserve native p).run n = ((q,t),r) ∧ Good lim q r shown ∧ q.width = p.width ∧
      q.height = p.height ∧ (∀ i, t = some i →
        i < q.slots.length ∧ r.held i = false ∧ r.showing i = false) ∧
      ∀ i a, n.surfaces i = some a → r.surfaces i = some a ∧ r.held i = n.held i := by
  obtain ⟨busy,run,known⟩ : ∃ busy, ((if p.slots.isEmpty then pure 0 else native.inUse :
      StateM Native UInt32).run n) = (busy,n) ∧
      ∀ i, i < p.slots.length → busy.toNat.testBit i = n.held i := by
    by_cases e : p.slots.isEmpty
    · refine ⟨0,by rw [ite_eq_left e]; rfl,fun i hi => ?_⟩
      rw [List.isEmpty_iff] at e
      simp [e] at hi
    · exact ⟨n.answers.busy,by rw [ite_eq_right e]; rfl,fun i _ => (held i).symm⟩
  have unfolded : (reserve native p).run n = (match p.pick busy with
      | some i => pure (p,some i)
      | none => if p.slots.length < cap then do
          let code ← native.create p.slots.length.toUInt32 p.width.toUInt32 p.height.toUInt32
          if code = 0 then pure ({p with slots := p.slots ++ [none]},some p.slots.length)
          else pure (p,none)
        else pure (p,none) : StateM Native (Pool × Option Nat)).run n := by
    unfold reserve
    by_cases e : p.slots.isEmpty
    · rw [ite_eq_left e] at run
      have : busy = 0 := (congrArg Prod.fst run).symm
      subst this
      dsimp only
      rw [ite_eq_left e]
      rfl
    · rw [ite_eq_right e] at run
      dsimp only
      rw [ite_eq_right e,run_bind run]
      rfl
  rw [unfolded]
  cases e : p.pick busy with
  | some i =>
    obtain ⟨hi,ns,idle⟩ := pick_some e
    refine ⟨p,some i,n,rfl,g,rfl,rfl,?_,fun _ _ h => ⟨h,rfl⟩⟩
    rintro _ ⟨⟩
    refine ⟨hi,(known i hi).symm.trans idle,?_⟩
    unfold Native.showing
    split
    · rename_i j l
      have := (g.front j l).1
      simp only [beq_eq_false_iff_ne,ne_eq]
      rintro rfl
      exact ns this
    · rfl
  | none =>
    dsimp only
    split
    · rename_i lt
      have lt' : p.slots.length < 2^32 := Nat.lt_trans lt (by decide)
      have empty := g.free _ (Nat.le_refl _)
      have call : (native.create p.slots.length.toUInt32 p.width.toUInt32 p.height.toUInt32).run n =
          n.create p.slots.length p.width p.height := by
        show n.create _ _ _ = _
        rw [small _ lt',small _ hw,small _ hh]
      unfold Native.create at call
      rw [ite_eq_right (by rw [empty]; simp; omega)] at call
      by_cases zero : n.answers.create = 0
      · rw [ite_eq_left zero] at call
        refine ⟨{p with slots := p.slots ++ [none]},some p.slots.length,_,by
          rw [run_bind call]; rfl,?_,rfl,rfl,?_,?_⟩
        · refine ⟨g.fault,?_,?_,?_,fun i h => ⟨(g.front i h).1,by
            have := (g.front i h).2
            simp only [List.length_append]; omega⟩,?_,?_⟩
          · simp only [List.length_append,List.length_singleton]; omega
          · intro i hi
            simp only [List.length_append,List.length_singleton] at hi
            simp only [Native.put]
            split
            · exact ⟨_,rfl,(Buf.build_spec _ _).1⟩
            · exact g.planes i (by omega)
          · intro i hi
            simp only [List.length_append,List.length_singleton] at hi
            simp only [Native.put]
            rw [ite_eq_right (by omega)]
            exact g.free i (by omega)
          · intro m hm
            rcases List.mem_append.mp hm with hm|hm
            · exact g.short m hm
            · rw [List.mem_singleton] at hm
              subst hm
              intro ds h; contradiction
          · intro i ds b at' plane
            by_cases hi : i < p.slots.length
            · simp only [List.getElem?_append_left hi] at at'
              simp only [Native.put] at plane
              rw [ite_eq_right (by omega)] at plane
              exact g.known i ds b at' plane
            · simp only [List.getElem?_append_right (Nat.le_of_not_lt hi)] at at'
              rw [List.getElem?_singleton] at at'
              split at at' <;> simp at at'
        · rintro _ ⟨⟩
          refine ⟨by simp,by simp,?_⟩
          unfold Native.showing
          simp only [Native.put]
          split
          · rename_i j l
            simp only [beq_eq_false_iff_ne,ne_eq]
            rintro rfl
            exact absurd (g.front _ l).2 (Nat.lt_irrefl _)
          · rfl
        · intro i a h
          have : i ≠ p.slots.length := by rintro rfl; rw [empty] at h; contradiction
          simp only [Native.put]
          rw [ite_eq_right this,ite_eq_right this]
          exact ⟨h,rfl⟩
      · rw [ite_eq_right zero] at call
        refine ⟨p,none,n,by
          rw [run_bind call]
          rw [ite_eq_right zero]; rfl,g,rfl,rfl,fun _ h => by contradiction,fun _ _ h => ⟨h,rfl⟩⟩
    · exact ⟨p,none,n,rfl,g,rfl,rfl,fun _ h => by contradiction,fun _ _ h => ⟨h,rfl⟩⟩

private theorem size_argb' {s : Surface} {w h : Nat} (sw : s.w = w) (sh : s.h = h) :
    (argb s).size = 4*w*h := by rw [size_argb,sw,sh]

/-- Whether the backend knows what kind of contents the layer has. -/
private def Kind (p : Pool) (n : Native) : Prop :=
  match n.layer with
  | .empty => p.shown = none
  | .image .. => p.shown = none
  | .slot _ => p.shown.isSome = true
  | .kept _ => False

private theorem present_good {p : Pool} {n : Native} {shown : Option Surface}
    (g : Good lim p n shown) (held : ∀ i, n.held i = n.answers.busy.toNat.testBit i)
    {s : Surface} {d : IRect} (hw : s.w < 2^32) (hh : s.h < 2^32) (cov : Covers shown s d) :
    ∃ q o r, (present lim native Spec.MacPresent.image p s d).run n = ((q,o),r) ∧
      Good lim q r (some s) ∧ r.Shows s ∧ Kind q r ∧
      (p.width = s.w → p.height = s.h → ∀ i a, n.surfaces i = some a → n.held i = true →
        r.surfaces i = some a) := by
  obtain ⟨p1,n1,run1,g1,w1,h1,ans,hel,same⟩ := resize_good g s.w s.h
  have held1 : ∀ i, n1.held i = n1.answers.busy.toNat.testBit i := by rw [ans,hel]; exact held
  obtain ⟨p2,t,n2,run2,g2,w2,h2,idle,keep⟩ := reserve_good g1 (w1 ▸ hw) (h1 ▸ hh) held1
  have sw : s.w = p2.width := by rw [w2,w1]
  have sh : s.h = p2.height := by rw [h2,h1]
  have old : p.width = s.w → p.height = s.h → ∀ i a, n.surfaces i = some a → n.held i = true →
      n2.surfaces i = some a ∧ n2.held i = true := by
    intro a b i x plane busy
    obtain ⟨rfl,rfl⟩ := same a b
    have k := keep i x plane
    exact ⟨k.1,k.2.trans busy⟩
  -- The image path, from any state in which the backend knows the truth.
  have fall : ∀ (q : Pool) (r : Native), Good lim q r shown → s.w = q.width → s.h = q.height →
      ∃ z, ((do Spec.MacPresent.image s.w.toUInt32 s.h.toUInt32 s.bytes
                pure (q.advance lim d none,Outcome.image) : StateM Native _).run r) =
          ((q.advance lim d none,Outcome.image),z) ∧ Good lim (q.advance lim d none) z (some s) ∧
        z.Shows s ∧ Kind (q.advance lim d none) z ∧ z.surfaces = r.surfaces := by
    intro q r gq qw qh
    refine ⟨_,rfl,image_good gq qw qh cov _ _ _,?_,rfl,rfl⟩
    exact ⟨small _ hw,small _ hh,rfl⟩
  unfold present
  rw [run_bind run1]
  dsimp only
  rw [run_bind run2]
  dsimp only
  cases t with
  | none =>
    obtain ⟨z,run,gz,sz,kz,eq⟩ := fall p2 n2 g2 sw sh
    exact ⟨_,_,z,run,gz,sz,kz,fun a b i x plane busy => by
      rw [eq]; exact (old a b i x plane busy).1⟩
  | some i =>
    obtain ⟨hi,free,off⟩ := idle i rfl
    obtain ⟨b,plane,size⟩ := g2.planes i hi
    obtain ⟨rowed,cover⟩ := areas_cover g2 sw sh cov hi plane
    rw [← sw,← sh] at plane rowed size
    have small' : i < 2^32 := Nat.lt_trans (Nat.lt_of_lt_of_le hi g2.count) (by decide)
    obtain ⟨ok,c,run3,csize,good⟩ := upload_spec s hh small' _ rowed n2 b plane size free off
    have others : p.width = s.w → p.height = s.h → ∀ j a, n.surfaces j = some a →
        n.held j = true → (n2.put i ⟨s.w,s.h,c⟩).surfaces j = some a := by
      intro x y j a pl busy
      have k := old x y j a pl busy
      simp only [Native.put]
      rw [ite_eq_right (by rintro rfl; rw [free] at k; exact absurd k.2 (by decide))]
      exact k.1
    have forgot : Good lim (p2.forget i) (n2.put i ⟨s.w,s.h,c⟩) shown := by
      have := forget_good g2 hi (c := c) (by rw [csize,sw,sh])
      rwa [← sw,← sh] at this
    have failed := fall _ _ forgot sw sh
    dsimp only
    rw [run_bind run3]
    cases ok with
    | false =>
      obtain ⟨z,run,gz,sz,kz,eq⟩ := failed
      exact ⟨_,_,z,run,gz,sz,kz,fun a b j x pl busy => by rw [eq]; exact others a b j x pl busy⟩
    | true =>
      have full : c = argb s := whole_eq s csize fun x y k hx hy hk =>
        good rfl x y k hx hy hk (cover x y k hx hy hk)
      subst full
      have call : (native.assign i.toUInt32).run (n2.put i ⟨s.w,s.h,argb s⟩) =
          if n2.answers.assign = 0 then
            (0,{n2.put i ⟨s.w,s.h,argb s⟩ with layer := .slot i})
          else (n2.answers.assign,n2.put i ⟨s.w,s.h,argb s⟩) := by
        show Native.assign _ i.toUInt32.toNat = _
        rw [small _ small']
        unfold Native.assign
        rw [ite_eq_right (by rw [put_at]; simp)]
        rfl
      rw [ite_eq_left rfl]
      by_cases zero : n2.answers.assign = 0
      · rw [ite_eq_left zero] at call
        rw [run_bind call,ite_eq_left rfl]
        refine ⟨_,_,_,rfl,?_,put_at ..,rfl,others⟩
        rw [← forget_advance]
        exact slot_good forgot sw sh cov ((put_at ..).trans (by rw [sw,sh]; rfl))
      · rw [ite_eq_right zero] at call
        rw [run_bind call,ite_eq_right zero]
        obtain ⟨z,run,gz,sz,kz,eq⟩ := failed
        exact ⟨_,_,z,run,gz,sz,kz,fun a b j x pl busy => by rw [eq]; exact others a b j x pl busy⟩

/-! ## Histories -/

private structure Sound (lim : Limits) (w : World) : Prop where
  good : Good lim w.pool w.native w.shown
  shows : ∀ s, w.shown = some s → w.native.Shows s
  kind : Kind w.pool w.native

private theorem step_sound {w : World} (g : Sound lim w) {f : Spec.MacPresent.Frame}
    (h : Honest w f) : Sound lim (w.step lim f) ∧ (w.step lim f).native.Shows f.image ∧
      (w.pool.width = f.image.w → w.pool.height = f.image.h → ∀ i a,
        w.native.surfaces i = some a → f.answers.busy.toNat.testBit i = true →
        (w.step lim f).native.surfaces i = some a) := by
  have start : Good lim w.pool {w.native with
      answers := f.answers,held := fun i => f.answers.busy.toNat.testBit i} w.shown :=
    ⟨g.good.fault,g.good.count,g.good.planes,g.good.free,g.good.front,g.good.short,g.good.known⟩
  obtain ⟨q,o,r,run,gr,sr,kr,keep⟩ := present_good start (fun _ => rfl) h.1 h.2.1 h.2.2
  have eq : w.step lim f = {pool := q,native := r,shown := some f.image} := by
    unfold World.step
    dsimp only
    rw [run]
  rw [eq]
  exact ⟨⟨gr,fun s e => by cases e; exact sr,kr⟩,sr,keep⟩

private theorem reachable {w : World} (h : Spec.MacPresent.Reachable lim w) : Sound lim w := by
  induction h with
  | start =>
    exact ⟨⟨rfl,Nat.zero_le _,fun i h => absurd h (Nat.not_lt_zero _),fun _ _ => rfl,
      fun i h => by contradiction,fun m h => by contradiction,fun i ds b h => by simp at h⟩,
      fun s h => by contradiction,rfl⟩
  | step f _ honest ih => exact (step_sound ih honest).1

/-- The layer always shows the whole current frame. -/
theorem mac_present_contents : Spec.mac_present_contents :=
  fun _ _ h _ honest => (step_sound (reachable h) honest).2.1

/-- Surfaces in use are left alone. -/
theorem mac_present_busy : Spec.mac_present_busy :=
  fun _ _ h => ⟨(reachable h).good.fault,fun _ honest => (step_sound (reachable h) honest).2.2⟩

/-- Three surfaces and sixteen areas each. -/
theorem mac_present_bounds : Spec.mac_present_bounds := by
  intro lim w h
  have g := (reachable h).good
  refine ⟨g.count,fun i => ?_,fun i p e => ?_,fun ds hm => ?_⟩
  · by_cases k : i < w.pool.slots.length
    · obtain ⟨b,e,_⟩ := g.planes i k
      simp [e,k]
    · simp [g.free i (Nat.le_of_not_lt k),k]
  · by_cases k : i < w.pool.slots.length
    · obtain ⟨b,e',size⟩ := g.planes i k
      rw [e] at e'
      cases e'
      exact ⟨rfl,rfl,size⟩
    · rw [g.free i (Nat.le_of_not_lt k)] at e; contradiction
  · have s := g.short _ hm ds rfl
    refine ⟨s.1,fun a ha => ?_⟩
    have r := s.2 a ha
    simp only [Rowed] at r
    simp only [Area.Inside]
    omega

private theorem bgra_back (b : ByteArray) (h : b.size % 4 = 0) :
    PixelFormat.bgra.fromServerRow (PixelFormat.bgra.toServerRow b) = b ∧
    PixelFormat.bgra.toServerRow (PixelFormat.bgra.fromServerRow b) = b := by
  constructor <;>
  · apply Buf.ext_rd (by simp only [PixelFormat.size_fromServerRow,PixelFormat.size_toServerRow])
    intro j hj
    simp only [PixelFormat.size_fromServerRow,PixelFormat.size_toServerRow] at hj
    have e : j = 4*(j/4) + j%4 := by omega
    have k : j%4 = 0 ∨ j%4 = 1 ∨ j%4 = 2 ∨ j%4 = 3 := by omega
    rw [e]
    rcases k with k|k|k|k <;> rw [k] <;>
      simp only [PixelFormat.rd_fromServerRow,PixelFormat.rd_toServerRow,PixelFormat.encode,
        PixelFormat.decode,PixelFormat.src,PixelFormat.dst,PixelFormat.size_toServerRow,
        PixelFormat.size_fromServerRow,show 4*(j/4)+0 < b.size by omega,
        show 4*(j/4)+1 < b.size by omega,show 4*(j/4)+2 < b.size by omega,
        show 4*(j/4)+3 < b.size by omega,show 0 < 4 by decide,show 1 < 4 by decide,
        show 2 < 4 by decide,show 3 < 4 by decide]

private theorem decode_iff (p : Pool) (s : Surface) (raw : ByteArray) : p.decode raw = s.bytes ↔
    raw = if p.shown.isSome then PixelFormat.bgra.toServerRow s.bytes else s.bytes := by
  unfold Pool.decode
  split
  · have four : s.bytes.size % 4 = 0 := by rw [s.size_eq,Nat.mul_assoc]; omega
    constructor
    · intro h
      have : raw.size % 4 = 0 := by rw [← h,PixelFormat.size_fromServerRow] at four; exact four
      rw [← h,(bgra_back raw this).2]
    · rintro rfl
      exact (bgra_back _ four).1
  · exact Iff.rfl

/-- The byte order of the readback follows from what was presented. -/
theorem mac_present_readback : Spec.mac_present_readback := by
  refine ⟨fun lim w h s e => ?_,decode_iff⟩
  have g := reachable h
  have shows := g.shows s e
  have kind := g.kind
  unfold Native.Shows at shows
  unfold Kind at kind
  unfold Native.raw
  split at shows
  · contradiction
  · rename_i l
    rw [l] at kind
    exact ⟨_,rfl,(decode_iff ..).mpr (by rw [show w.pool.shown = none from kind]; exact shows.2.2)⟩
  · rename_i l
    rw [l] at kind
    dsimp only at kind
    exact ⟨_,by rw [shows]; rfl,(decode_iff ..).mpr (by rw [ite_eq_left kind])⟩
  · rename_i l
    rw [l] at kind
    exact kind.elim

private theorem fresh_premul (t : LeanGtk.Presentation.Target) (d : DisplayList) :
    (LeanGtk.Presentation.fresh t d).Premul :=
  render_premul _ _ (Image.ofFn_premul _ _ _)

/-- Input leaves the previous front alone until the new one is published. -/
private theorem staged_front {σ μ ε ρ : Type} (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (s : Runtime.State σ μ lim) (e : HostInput μ ρ) (cs : List (Cmd μ ε)) :
    (Runtime.update mode p s (Runtime.receiveInput p s e) cs e).state.front = s.front := by
  have held : ∀ (es : List Event) (t : Runtime.State Unit μ lim),
      (es.foldl Runtime.window t).front = t.front := by
    intro es
    induction es with
    | nil => exact fun _ => rfl
    | cons x xs ih =>
      intro t
      rw [List.foldl_cons,ih]
      unfold Runtime.window
      split <;> rfl
  exact held _ _

/-- Equal colours have equal bytes in premultiplied fronts. -/
theorem mac_present_runtime : Spec.mac_present_runtime := by
  intro σ μ ε ρ lim mode p s e cs pub
  obtain ⟨b,d,front,fresh,_,all⟩ := partial_present_live mode p s e cs pub
  refine ⟨b,front,?_⟩
  intro shown last bw bh o was ow oh x y hx hy out k hk
  have inb : b.surface.InB x y := ⟨by omega,by omega,by omega,by omega⟩
  unfold Mac.Surfaces.damage at out
  cases old : s.front with
  | none => rw [old] at out; exact absurd inb out
  | some c =>
    rw [old] at out
    dsimp only [Option.map] at out
    split at out
    · rename_i size
      have := last c old (by omega) (by omega)
      rw [was] at this
      cases this
      have eq : c.surface.get x y = b.surface.get x y := by
        apply Decidable.byContradiction
        intro ne
        obtain ⟨op,mem,has,_⟩ := all c.toFront (by
          rw [staged_front,old]; rfl) x y inb ne
        exact out (Wayland.Backend.changed_covers mem _ has)
      have p1 : c.surface.Premul := by rw [c.correct]; exact fresh_premul _ _
      have p2 : b.surface.Premul := by rw [fresh]; exact fresh_premul _ _
      rw [← Surface.get_chan_of_premul p1 x y hk,← Surface.get_chan_of_premul p2 x y hk,eq]
    · exact absurd inb out

end LeanGtk.Proofs
