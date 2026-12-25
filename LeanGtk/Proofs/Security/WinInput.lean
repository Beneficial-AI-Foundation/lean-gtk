import LeanGtk.Spec.Security.WinInput

/-! # Text of input methods on Windows (Plan.md §4.6 H-10) -/

namespace LeanGtk.Proofs
open Win.Ime

private theorem focused_some {σ μ : Type} {lim : Limits} (w : Runtime.State σ μ lim)
    (t : HitTarget μ lim) (owner : Lifecycle.Owner) (h : focused w = some (t, owner)) :
    Route.focused w.host.route = some t ∧
      Lifecycle.owner? w.host.route.session t.id = some owner ∧
      (∀ n ∈ t.path, closed (Host.routing w.cfg.host w.subscriptions) n = false) ∧
      ∀ ed, w.host.route.editor = some ed → ed.owner = owner ∧ ed.input.secret = false := by
  have pass : ∀ {c : Bool} {u : Unit}, (guard (c = true) : Option Unit) = some u → c = true := by
    intro c u; cases c <;> simp [guard, failure, Alternative.failure]
  simp only [focused, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, _, t', a, o', b, _, c, _, d, rfl, rfl⟩ := h
  refine ⟨a, b, ?_, ?_⟩
  · simpa [List.any_eq_true] using pass c
  · intro ed e
    simpa [writable, e] using pass d

/-- An input method never sees a secret. -/
theorem win_input_public : Spec.win_input_public := by
  intro σ μ ε ρ τ lim s t ask next h on
  obtain ⟨b, run, ⟨target, owner⟩, f, e⟩ := s.plan_ime t ask next h on
  obtain ⟨a, c, d, g⟩ := focused_some _ _ _ f
  exact ⟨b, target, owner, run, e, a, c, d, g⟩

/-- Text goes to the editor that it was typed for. -/
theorem win_input_same_editor : Spec.win_input_same_editor := by
  constructor
  · intro lim s n p refused h
    simp only [State.take, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; simp_all)
  · intro σ μ ε ρ lim b owner text
    unfold deliver
    cases f : focused b.runtime with
    | none => simp
    | some x => obtain ⟨t, o⟩ := x; by_cases e : o = owner <;> simp [e]

private theorem push_size (b : ByteArray) (u : UInt16) :
    (Win.Clipboard.push b u).size = b.size + 2 := by
  simp [Win.Clipboard.push, ByteArray.size_push]

private theorem pushes_size (us : List UInt16) (b : ByteArray) :
    (us.foldl Win.Clipboard.push b).size = b.size + 2 * us.length := by
  induction us generalizing b with
  | nil => simp
  | cons u us ih => simp only [List.foldl_cons, ih, push_size, List.length_cons]; omega

/-- What is kept after some units. -/
private def kept (lim : Limits) (us : List UInt16) : Option ByteArray :=
  if 2 * us.length ≤ lim.paragraphBytes then some (us.foldl Win.Clipboard.push .empty) else none

private theorem kept_append (lim : Limits) (us vs : List UInt16) :
    ((kept lim us).bind fun b => if b.size + 2 * vs.length ≤ lim.paragraphBytes then
      some (vs.foldl Win.Clipboard.push b) else none) = kept lim (us ++ vs) := by
  unfold kept
  by_cases fits : 2 * us.length ≤ lim.paragraphBytes
  · simp only [fits, ↓reduceIte, Option.bind_some, pushes_size, ByteArray.size_empty, Nat.zero_add,
      List.length_append, List.foldl_append, Nat.mul_add]
  · have : ¬ 2 * (us ++ vs).length ≤ lim.paragraphBytes := by
      simp only [List.length_append]; omega
    simp only [fits, this, ↓reduceIte, Option.bind_none]

private theorem whole (lim : Limits) (kind : Kind) (cursor : Nat) (ps : List Piece) (s : Pieces)
    (before : List UInt16) (f : Spec.Follow kind cursor s.count ps) (held : s.bytes = kept lim before) :
    ∃ n answer, Spec.takeAll lim s ps = .ok (n, some answer) ∧ n.count = 0 ∧ n.bytes = some .empty ∧
      answer = match kept lim (before ++ ps.flatMap (·.units)) with
        | some b => .ok (event kind cursor b)
        | none => .error (.limitExceeded .paragraphBytes (lim.paragraphBytes + 1) lim.paragraphBytes) := by
  induction ps generalizing s before with
  | nil => exact absurd f (by simp [Spec.Follow])
  | cons p ps ih =>
    cases ps with
    | nil =>
      obtain ⟨start, last, rfl, rfl⟩ := f
      simp only [Spec.takeAll, Pieces.take, start, ne_eq, not_true_eq_false, ↓reduceIte, last, held,
        kept_append, pure, Except.pure, Bool.false_eq_true, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      exact ⟨_, _, rfl, rfl, rfl, rfl⟩
    | cons q qs =>
      obtain ⟨start, more, rest⟩ := f
      have := ih { bytes := kept lim (before ++ p.units), count := s.count + p.units.length }
        (before ++ p.units) rest rfl
      simp only [Spec.takeAll, Pieces.take, start, ne_eq, not_true_eq_false, ↓reduceIte, more, held,
        kept_append, bind, Except.bind, pure, Except.pure]
      simpa only [List.flatMap_cons, List.append_assoc] using this

/-- Pieces give the whole text. -/
theorem win_input_whole : Spec.win_input_whole := by
  intro lim kind cursor ps f
  obtain ⟨n, answer, h, a, b, e⟩ := whole lim kind cursor ps {} [] f (by simp [kept])
  refine ⟨n, answer, h, a, b, ?_⟩
  subst e
  rw [List.nil_append, kept]
  by_cases fits : 2 * (ps.flatMap (·.units)).length ≤ lim.paragraphBytes <;>
    simp only [fits, ↓reduceIte]

end LeanGtk.Proofs
