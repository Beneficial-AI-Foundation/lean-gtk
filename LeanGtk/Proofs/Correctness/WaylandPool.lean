import LeanGtk.Spec.Correctness.WaylandPool
import LeanGtk.Proofs.Correctness.PartialPresent

/-! # Wayland buffer reuse with damage (Plan.md §4.10 B-8, §8.4 "present", R-4, R-10) -/

namespace LeanGtk.Proofs
open Wayland Wayland.Shm Spec.WaylandPool

variable {lim : Limits}

private theorem rd_extract (b : ByteArray) (i n j : Nat) (hj : j < n) (hn : i + n ≤ b.size) :
    Buf.rd (b.extract i (i+n)) j = Buf.rd b (i+j) := by
  have size : (b.extract i (i+n)).size = n := by rw [ByteArray.size_extract]; omega
  unfold Buf.rd
  rw [dite_eq_left (show j < _ by omega),dite_eq_left (show i+j < b.size by omega)]
  exact ByteArray.getElem_extract ..

private theorem extract_eq {b c : ByteArray} {i n : Nat} (hb : i + n ≤ b.size) (hc : c.size = n)
    (h : ∀ j, j < n → Buf.rd b (i+j) = Buf.rd c j) : b.extract i (i+n) = c := by
  have size : (b.extract i (i+n)).size = n := by rw [ByteArray.size_extract]; omega
  apply Buf.ext_rd (size.trans hc.symm)
  intro j hj
  rw [rd_extract _ _ _ _ (by omega) hb]
  exact h j (by omega)

private def half (p : Pool lim) := 4 * p.width * p.height

private theorem size_eq (p : Pool lim) : p.size = half p + half p := Nat.two_mul _

private def Holds (w : World lim) (base : Nat) (m : Option Surface) : Prop :=
  ∀ s, m = some s → s.w = w.pool.width ∧ s.h = w.pool.height ∧
    ∀ n, n < half w.pool → Buf.rd w.memory (base+n) = Buf.rd (argb s) n

private structure Good (w : World lim) : Prop where
  coherent : Coherent w.pool w.history w.memory w.shown
  first : Holds w 0 w.first
  second : Holds w (half w.pool) w.second

private theorem good_fresh (p : Pool lim) (c : ByteArray) (shown : Option Surface) :
    Good (.fresh p c shown) :=
  ⟨.fresh (Buf.build_spec _ _).1 _,fun _ h => by contradiction,fun _ h => by contradiction⟩

private theorem present_eq {w : World lim} {r : Registry.State lim}
    {surface : Registry.Handle "wl_surface"} {s : Surface} {d : IRect} {q : Refresh lim}
    (ok : w.pool.refresh w.history r surface s d = .ok q) :
    w.step (.present r surface s d) =
      if w.pool.first.busy then ⟨q.pool,q.history,written w.memory q.patches,some s,w.first,some s⟩
      else ⟨q.pool,q.history,written w.memory q.patches,some s,some s,w.second⟩ := by
  simp only [World.step,ok]

private theorem present_error {w : World lim} {r : Registry.State lim}
    {surface : Registry.Handle "wl_surface"} {s : Surface} {d : IRect} {e : Error}
    (bad : w.pool.refresh w.history r surface s d = .error e) :
    w.step (.present r surface s d) = w := by
  simp only [World.step,bad]

private theorem good_step {w : World lim} (g : Good w) (e : PoolEvent lim)
    (honest : ∀ r surface image damage, e = .present r surface image damage →
      Covers w.shown image damage) : Good (w.step e) := by
  cases e with
  | replace p c => exact good_fresh ..
  | release r f =>
    simp only [World.step]
    split
    · exact g
    · rename_i p ok
      have dims : p.width = w.pool.width ∧ p.height = w.pool.height := by
        rcases release_ok ok with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact ⟨rfl,rfl⟩
      obtain ⟨⟨size,b1,b2,known⟩,h1,h2⟩ := g
      refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
      · rw [size]; unfold Pool.size; rw [dims.1,dims.2]
      · exact dims.1 ▸ dims.2 ▸ b1
      · exact dims.1 ▸ dims.2 ▸ b2
      · simpa only [dims.1,dims.2] using known
      · simpa only [Holds,half,dims.1,dims.2] using h1
      · simpa only [Holds,half,dims.1,dims.2] using h2
  | present r surface s d =>
    have cov := honest _ _ _ _ rfl
    cases ok : w.pool.refresh w.history r surface s d with
    | error => rw [present_error ok]; exact g
    | ok q =>
      obtain ⟨hw,hh,nw,nh,_,_,same,coh⟩ := refresh_ok g.coherent cov ok
      have ⟨_,frame,image⟩ := copied g.coherent.size hw hh
      rw [← same] at frame image
      rw [present_eq ok]
      cases b : w.pool.first.busy <;>
        simp only [Pool.base,b,Bool.false_eq_true,↓reduceIte,Nat.zero_add] at frame image ⊢
      · refine ⟨coh,?_,?_⟩
        · intro _ e
          cases e
          refine ⟨hw.trans nw.symm,hh.trans nh.symm,fun n hn => ?_⟩
          rw [Nat.zero_add]
          exact image n (by simpa only [half,nw,nh] using hn)
        · intro o e
          have ⟨ow,oh,old⟩ := g.second o e
          refine ⟨ow.trans nw.symm,oh.trans nh.symm,fun n hn => ?_⟩
          simp only [half,nw,nh] at hn ⊢
          exact (frame _ (.inr (by omega))).trans (old n hn)
      · refine ⟨coh,?_,?_⟩
        · intro o e
          have ⟨ow,oh,old⟩ := g.first o e
          refine ⟨ow.trans nw.symm,oh.trans nh.symm,fun n hn => ?_⟩
          simp only [half,nw,nh] at hn ⊢
          exact (frame _ (.inl (by omega))).trans (old n hn)
        · intro _ e
          cases e
          refine ⟨hw.trans nw.symm,hh.trans nh.symm,fun n hn => ?_⟩
          simp only [half,nw,nh] at hn ⊢
          exact image n hn

private theorem good_run (es : List (PoolEvent lim)) (w : World lim) (g : Good w)
    (h : Honest w es) : Good (es.foldl World.step w) := by
  induction es generalizing w with
  | nil => exact g
  | cons e es ih => exact ih _ (good_step g e h.1) h.2

private theorem reachable {w : World lim} (h : Reachable w) : Good w := by
  obtain ⟨p,c,es,honest,rfl⟩ := h
  exact good_run es _ (good_fresh ..) honest

private theorem slot_first {w : World lim} (g : Good w) (s : Surface) (h : w.first = some s) :
    w.slot false = argb s := by
  have ⟨a,b,c⟩ := g.first s h
  have := extract_eq (b := w.memory) (c := argb s) (i := 0) (n := half w.pool)
    (by rw [g.coherent.size,size_eq]; omega) (by rw [size_argb,a,b]; rfl) c
  rwa [Nat.zero_add] at this

private theorem slot_second {w : World lim} (g : Good w) (s : Surface) (h : w.second = some s) :
    w.slot true = argb s := by
  have ⟨a,b,c⟩ := g.second s h
  exact extract_eq (by rw [g.coherent.size,size_eq]; exact Nat.le_refl _)
    (by rw [size_argb,a,b]) c

/-- Reusing a stale buffer reproduces the entire image. -/
theorem wayland_pool_contents : Spec.wayland_pool_contents := by
  intro lim w h
  have g := reachable h
  refine ⟨slot_first g,slot_second g,?_⟩
  intro r surface s d q cov ok
  have next := good_step g (.present r surface s d) (by rintro _ _ _ _ ⟨⟩; exact cov)
  rw [present_eq ok] at next ⊢
  cases b : w.pool.first.busy <;> simp only [b,Bool.false_eq_true,↓reduceIte] at next ⊢
  · exact slot_first next s rfl
  · exact slot_second next s rfl

/-- Reservation never touches the other half of the mapping. -/
theorem wayland_pool_busy : Spec.wayland_pool_busy := by
  intro lim w h
  have g := reachable h
  refine ⟨?_,fun r event q ok => by
    rcases release_ok ok with ⟨b,rfl⟩|⟨b,rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,.inl ⟨b,rfl,rfl⟩⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,.inr ⟨b,rfl,rfl⟩⟩⟩
  intro r surface s d cov
  dsimp only
  cases ok : w.pool.refresh w.history r surface s d with
  | error e => rw [present_error ok]; exact ⟨fun _ => rfl,fun _ => rfl,fun _ _ => ⟨e,rfl⟩⟩
  | ok q =>
    obtain ⟨hw,hh,nw,nh,slot,_,same,_⟩ := refresh_ok g.coherent cov ok
    have ⟨size,frame,_⟩ := copied g.coherent.size hw hh
    rw [← same] at frame size
    have total := g.coherent.size
    rw [size_eq] at total
    rw [present_eq ok]
    cases b : w.pool.first.busy <;>
      simp only [Pool.base,b,Bool.false_eq_true,↓reduceIte,Nat.zero_add] at frame slot ⊢
    · refine ⟨fun h => h.elim,fun _ => ?_,fun h => h.elim⟩
      simp only [World.slot,nw,nh,↓reduceIte]
      change _ = w.memory.extract (half w.pool) (half w.pool + half w.pool)
      apply extract_eq (n := half w.pool)
      · exact Nat.le_of_eq (total.symm.trans size.symm)
      · rw [ByteArray.size_extract]; omega
      · intro j hj
        rw [rd_extract _ _ _ _ hj (by omega)]
        exact frame _ (.inr (Nat.le_add_right _ _))
    · refine ⟨fun _ => ?_,fun h => ?_,fun _ h => ?_⟩
      · simp only [World.slot,nw,nh,Bool.false_eq_true,↓reduceIte]
        change _ = w.memory.extract 0 (half w.pool)
        have := extract_eq (b := written w.memory q.patches) (i := 0) (n := half w.pool)
          (c := w.memory.extract 0 (half w.pool)) (by omega)
          (by rw [ByteArray.size_extract]; omega) (by
            intro j hj
            have e := rd_extract w.memory 0 (half w.pool) j hj (by omega)
            rw [Nat.zero_add] at e
            rw [e]
            exact frame _ (.inl (by unfold half at hj; omega)))
        rwa [Nat.zero_add] at this
      · rw [slot.1] at h; contradiction
      · rw [slot.1] at h; contradiction

/-- P-1 for the presentation path. -/
theorem wayland_pool_reference : Spec.wayland_pool_reference := by
  intro lim w h s c width height image damage cov
  exact s.refresh_agrees c width height (reachable h).coherent cov

/-- Cropped damage is exact enough for the compositor. -/
theorem wayland_pool_damage : Spec.wayland_pool_damage := by
  intro lim p t shown image damage cov hw hh
  have h := sent_covers (p := p) (t := t) cov hw hh
  exact ⟨h.1,h.2,rfl⟩

/-- Resource bounds follow from the history alone. -/
theorem wayland_pool_bounds : Spec.wayland_pool_bounds := by
  intro lim w h
  have g := (reachable h).coherent
  constructor
  · intro m hm ds e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl
    · exact ⟨(g.first ds e).1,(g.first ds e).2.1⟩
    · exact ⟨(g.second ds e).1,(g.second ds e).2.1⟩
  · intro r surface image damage q cov ok
    obtain ⟨hw,hh,_,_,_,ps,_⟩ := refresh_ok g cov ok
    rw [ps]
    exact patches_bounded hw hh g.first g.second damage

private theorem fresh_premul (t : LeanGtk.Presentation.Target) (d : DisplayList) :
    (LeanGtk.Presentation.fresh t d).Premul :=
  render_premul _ _ (Image.ofFn_premul _ _ _)

/-- Premultiplied fronts have equal bytes wherever their colours agree. -/
theorem wayland_pool_runtime : Spec.wayland_pool_runtime := by
  intro σ μ ε ρ lim mode p s e cs staged pub
  obtain ⟨b,d,front,fresh,_,all⟩ := partial_present_live mode p s e cs pub
  refine ⟨b,front,?_⟩
  intro o was _ _ x y hx hy out k hk
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp was
  have eq : c.surface.get x y = b.surface.get x y := by
    apply Decidable.byContradiction
    intro ne
    obtain ⟨op,mem,has,_⟩ := all c.toFront (by
      show Option.map _ staged.front = _
      rw [hc]; rfl) x y ⟨by omega,by omega,by omega,by omega⟩ ne
    exact out (Wayland.Backend.changed_covers mem _ has)
  have old : c.surface.Premul := by rw [c.correct]; exact fresh_premul _ _
  have new : b.surface.Premul := by rw [fresh]; exact fresh_premul _ _
  rw [← Surface.get_chan_of_premul old x y hk,← Surface.get_chan_of_premul new x y hk,eq]

end LeanGtk.Proofs
