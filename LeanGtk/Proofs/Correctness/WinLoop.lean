import LeanGtk.Spec.Correctness.WinLoop
import LeanGtk.Proofs.Correctness.MacPresent

/-! # The Win32 loop (Plan.md §3.4, §4.7 V-10, §4.10 B-8, B-9, §4.11 C-1)

The lemmas about whole rows come from `MacPresent`. What concerns the private state of the
scheduler is proved next to it, in `Backend/Win/Loop.lean`.
-/

namespace LeanGtk.Proofs
open Win.Loop

/-- A waiting frame is shown next. -/
theorem win_frame_first : Spec.win_frame_first :=
  fun _ _ _ _ _ _ s t f h => s.plan_owed t f h

/-- Nothing is left at the end. -/
theorem win_end_shown : Spec.win_end_shown :=
  fun _ _ _ _ _ _ s t stats h => s.plan_done t stats h

private theorem no_failures (rs : List Error) : Commands.failures [] rs = [] :=
  List.eq_nil_of_sublist_nil (Commands.failures_sublist [] rs)

/-- The other checks of an installation do not look at commands or errors. -/
theorem win_refusals_harmless : Spec.win_refusals_harmless := by
  intro σ μ ε ρ τ lim s b o out one
  have single : o.outputs.toList = [out] := by rw [one]
  constructor
  · intro e rest h
    simp only [State.install, single, h]
    rfl
  · intro h
    have clear : ({ out with records := [], errors := [], refused := [] } : HostOutput μ ε).failures = [] :=
      no_failures _
    simp only [State.install, single, h, clear, bind, Except.bind, pure, Except.pure]
    constructor
    · repeat' split
      all_goals simp_all [Except.map]
    · intro next ok
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; simp only [Stats.refuse, List.length_append, Nat.add_assoc])

/-- A waiting frame or comparison comes first, and it is neither a wait nor the end. -/
theorem win_settings_followed : Spec.win_settings_followed := by
  intro σ μ ε ρ τ lim s
  refine ⟨fun b o out n one h => s.install_asks n b o out one h,
    fun t => ⟨fun w h o u => s.plan_unset t w h o u, fun h => ?_⟩⟩
  cases k : s.unset with
  | none => rfl
  | some w =>
    exfalso
    have no : (∃ g r, s.plan t = .ok (.readback g r)) ∨ (∃ f r, s.plan t = .ok (.present f r)) ∨
        ∃ v n, s.plan t = .ok (.configure v n) := by
      cases o : s.owed with
      | some f =>
        have p := s.plan_owed t f o
        cases u : s.unchecked with
        | some g => obtain ⟨r, e, _⟩ := p.1 g u; exact .inl ⟨g, r, e⟩
        | none => obtain ⟨r, e, _⟩ := p.2 u; exact .inr (.inl ⟨f, r, e⟩)
      | none =>
        cases u : s.unchecked with
        | some g => obtain ⟨r, e⟩ := s.plan_unchecked t g u; exact .inl ⟨g, r, e⟩
        | none => obtain ⟨n, e, _⟩ := s.plan_unset t w k o u; exact .inr (.inr ⟨w, _, e⟩)
    rcases no with ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ <;>
      rw [e] at h <;> cases h

private theorem whole_eq (s : Surface) (d : IRect) :
    (Win.Loop.Frame.mk s d).whole = Wayland.Shm.argb s := by
  have h := rows_spec s ⟨0, 0, s.w, s.h⟩ ⟨rfl, rfl, Nat.zero_le _, Nat.le_refl _⟩
  have e : (Win.Loop.Frame.mk s d).whole = Mac.Surfaces.rows s ⟨0, 0, s.w, s.h⟩ := rfl
  rw [e]
  refine Buf.ext_rd (by rw [h.1, Wayland.Shm.size_argb]; rfl) fun n hn => ?_
  rw [h.1] at hn
  rw [h.2 n hn]
  simp

private theorem band_empty (w h : Nat) (d : IRect)
    (e : (Mac.Surfaces.band w h d).isEmpty = true) : Mac.Surfaces.band w h d = ⟨0, 0, 0, 0⟩ := by
  unfold Mac.Surfaces.band at e ⊢
  dsimp only at e ⊢
  by_cases k : (Wayland.Shm.Area.clip w h d).isEmpty = true
  · rw [ite_eq_left k]
  · rw [ite_eq_right k, area_empty_iff] at e
    rw [area_empty_iff] at k
    simp only [Wayland.Shm.Area.clip, Surface.clipHi, Surface.clipLo] at k e
    omega

/-- The written rows are new, and outside them nothing changed. -/
theorem win_rows_rebuild : Spec.win_rows_rebuild := by
  intro f old fresh hf ho kind
  obtain ⟨s, d⟩ := f
  dsimp only at hf ho kind ⊢
  rw [whole_eq]
  simp only [Spec.Section.present, Win.Loop.Frame.row, Win.Loop.Frame.rows, Win.Loop.Frame.band]
  congr 1
  obtain ⟨base, eb⟩ : ∃ base, base = if old.w = s.w ∧ old.h = s.h then old.bytes else fresh := ⟨_, rfl⟩
  have hb : base.size = 4 * s.w * s.h := by
    rw [eb]; split
    · rename_i h; exact ho h
    · exact hf
  -- Outside the band the base already has the bytes of the new picture.
  have keep : ∀ x y k, x < s.w → y < s.h → k < 4 → ¬ (Mac.Surfaces.band s.w s.h d).Has x y →
      Buf.rd base (Surface.off s.w x y + k) =
        Buf.rd (Wayland.Shm.argb s) (Surface.off s.w x y + k) := by
    intro x y k hx hy hk out
    have nd : ¬ d.contains ⟨x, y⟩ := fun h => out (band_has hx hy h)
    rcases kind with ⟨shown, sw, sh, eo, cov⟩ | full
    · have same : base = Wayland.Shm.argb shown := by
        rw [eb, eo, ite_eq_left ⟨sw, sh⟩, whole_eq]
      have px : ∀ c, c < 4 → shown.chanAt x y c = s.chanAt x y c :=
        cov shown rfl sw sh x y hx hy nd
      have a := rd_argb shown (sw ▸ hx) (sh ▸ hy) hk
      rw [sw] at a
      rw [same, a, rd_argb s hx hy hk]
      match k, hk with
      | 0, _ => exact px 2 (by decide)
      | 1, _ => exact px 1 (by decide)
      | 2, _ => exact px 0 (by decide)
      | 3, _ => exact px 3 (by decide)
    · refine absurd ?_ nd
      rw [full]
      simp only [GRect.contains, Surface.bounds]
      omega
  rw [← eb]
  obtain ⟨a, ea⟩ : ∃ a, a = Mac.Surfaces.band s.w s.h d := ⟨_, rfl⟩
  rw [← ea] at keep ⊢
  -- The rows are a part of the new picture, perhaps an empty one.
  have part : a.y0 ≤ a.y1 ∧ a.y1 ≤ s.h ∧ (Mac.Surfaces.rows s a).size = 4 * s.w * (a.y1 - a.y0) ∧
      (∀ n, n < 4 * s.w * (a.y1 - a.y0) → Buf.rd (Mac.Surfaces.rows s a) n =
        Buf.rd (Wayland.Shm.argb s) (4 * s.w * a.y0 + n)) ∧
      ∀ x y, a.Has x y → a.y0 ≤ y ∧ y < a.y1 := by
    cases e : a.isEmpty with
    | false =>
      have r := band_rowed s.w s.h d (ea ▸ e)
      rw [← ea] at r
      have q := rows_spec s a r
      exact ⟨r.2.2.1, r.2.2.2, q.1, q.2, fun _ _ h => ⟨h.2.2.1, h.2.2.2⟩⟩
    | true =>
      have z : a = ⟨0, 0, 0, 0⟩ := by
        exact ea.trans (band_empty _ _ _ (ea ▸ e))
      subst z
      have raw := (Surface.rectBytes_spec_raw .bgra s (Wayland.Shm.Area.rect ⟨0, 0, 0, 0⟩)).1
      refine ⟨Nat.le_refl _, Nat.zero_le _, ?_, fun n hn => by simp at hn, fun _ _ h => ?_⟩
      · simpa [Mac.Surfaces.rows, Wayland.Shm.Area.rect, Surface.clipHi, Surface.clipLo] using raw
      · simp only [Wayland.Shm.Area.Has] at h; omega
  obtain ⟨le, top, size, bytes, inside⟩ := part
  have total : 4 * s.w * a.y0 + (Mac.Surfaces.rows s a).size ≤ base.size := by
    rw [size, hb, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have csize := Buf.size_copySlice (Mac.Surfaces.rows s a) base 0 (4 * s.w * a.y0)
    (Mac.Surfaces.rows s a).size total
  refine Buf.ext_rd (by rw [csize, hb, Wayland.Shm.size_argb]) fun n hn => ?_
  rw [csize, hb] at hn
  rw [Buf.rd_copySlice _ _ _ _ _ (by omega) total]
  split
  · rename_i inn
    rw [Nat.zero_add, bytes _ (by omega)]
    congr 1
    omega
  · rename_i out
    have pos : 0 < s.w := by
      apply Nat.pos_of_ne_zero; intro z; simp [z] at hn
    have hp : n / 4 < s.w * s.h := by rw [Nat.mul_assoc] at hn; omega
    have hx : n / 4 % s.w < s.w := Nat.mod_lt _ pos
    have hy : n / 4 / s.w < s.h := Nat.div_lt_of_lt_mul hp
    have at' : n = Surface.off s.w (n / 4 % s.w) (n / 4 / s.w) + n % 4 := by
      have := Nat.div_add_mod (n / 4) s.w
      rw [Nat.mul_comm] at this
      unfold Surface.off
      omega
    rw [at']
    refine keep _ _ _ hx hy (Nat.mod_lt _ (by decide)) fun has => out ?_
    obtain ⟨lo, hi⟩ := inside _ _ has
    have l := Nat.mul_le_mul_left s.w lo
    have h := Nat.mul_le_mul_left s.w (Nat.succ_le_of_lt hi)
    have dm := Nat.div_add_mod (n / 4) s.w
    rw [Nat.mul_succ] at h
    have e : s.w * a.y0 + s.w * (a.y1 - a.y0) = s.w * a.y1 := by
      rw [← Nat.mul_add]; congr 1; omega
    rw [size, Nat.mul_assoc, Nat.mul_assoc]
    omega

/-- Both bounds are far below the largest number of 64 bits. -/
theorem win_wait_exact : Spec.win_wait_exact := by
  refine ⟨fun _ => rfl, fun now t => ?_⟩
  have exact : (timeout now (some t)).toNat = min longest (t - now) := by
    show (min longest (t - now)).toUInt64.toNat = _
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_left ..) ?_)
    unfold longest; decide
  have big : longest < forever.toNat := by unfold longest forever; decide
  have some' : 0 < longest := by unfold longest; decide
  have zero : ∀ l a b : Nat, 0 < l → (min l (b - a) = 0 ↔ b ≤ a) := by omega
  refine ⟨fun h => ?_, exact, ?_⟩
  · rw [h] at exact
    exact absurd (exact ▸ big) (Nat.not_lt.mpr (Nat.min_le_left ..))
  · rw [exact]
    exact zero _ _ _ some'

private theorem cancels {κ μ ε ρ τ : Type} {lim : Limits} (s : Backend.Jobs.State κ μ ρ τ lim)
    (ops : Backend.Jobs.Ops (EStateM Error Nat) μ ε ρ τ)
    (quiet : ∀ task k, match (ops.cancel task).run k with | .ok _ j | .error _ j => j = k) (n : Nat) :
    match (s.cleanup ops).run n with | .ok _ j | .error _ j => j = n := by
  obtain ⟨l, e⟩ := s.cleanup_eq ops
  rw [e]
  clear e
  induction l with
  | nil => rfl
  | cons a l ih =>
    have q := quiet a.2 n
    simp only [List.forIn_cons, bind_assoc, pure_bind] at ih ⊢
    simp only [EStateM.run, bind, EStateM.bind] at q ih ⊢
    split at q
    · rename_i e; rw [e]; subst q; exact ih
    · rename_i e; rw [e]; exact q

/-- `tryFinally` runs its second part once on both ways out of the first. -/
theorem win_closes_once : Spec.win_closes_once := by
  intro σ μ ε ρ τ lim s ops n close quiet
  obtain ⟨jobs, e⟩ := cleanup_eq ops s
  rw [e]
  have c := cancels jobs ops.jobs quiet n
  have k : ∀ j, match (if s.opened then ops.closeWindow else pure ()).run j with
      | .ok _ i | .error _ i => i = j + if s.opened then 1 else 0 := by
    intro j
    cases s.opened with
    | true => exact close j
    | false => rfl
  generalize (if s.opened = true then ops.closeWindow else pure ()) = last at k ⊢
  generalize jobs.cleanup ops.jobs = first at c ⊢
  have kn := k n
  simp only [tryFinally, tryFinally', EStateM.run, Functor.map, EStateM.map] at c kn ⊢
  cases h : first n <;> rw [h] at c <;> dsimp only at c ⊢ <;> subst c <;>
    cases g : last _ <;> rw [g] at kn <;> exact kn

end LeanGtk.Proofs
