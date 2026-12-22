import LeanGtk.Proofs.Correctness.X11Present
import LeanGtk.Spec.Correctness.PartialPresent

/-! # Live X11 partial uploads (Plan.md §4.10 B-8, §8.4 R-4, R-10) -/

namespace LeanGtk.Proofs

open X11.Present X11.Wire

private theorem single (lim : Limits) (t : Target) (pending : Nat) (op : PresentOp)
    (rs : List GraphicsRequest) (h : X11.Session.frameRequests lim t pending #[op] = .ok rs) :
    ∃ cs, encode lim t op = .ok cs ∧ rs = cs.toList.map (·.request t) := by
  unfold X11.Session.frameRequests at h
  simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil] at h
  simp [Array.isEmpty] at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat first | contradiction | split at h
  cases enc : encode lim t op with
  | error e => rw [enc] at h; contradiction
  | ok cs => rw [enc] at h; exact ⟨cs,rfl,(Except.ok.inj h).symm⟩

/-- The session removes its reverse accumulator before submitting the requests. -/
theorem partial_present_requests : Spec.partial_present_requests := by
  intro lim t pending fmt s delta rs
  unfold Presentation.upload
  dsimp only
  split
  · intro h
    simp [X11.Session.frameRequests] at h
    simp
    cases check : lim.check .eventQueue 0 with
    | error e => rw [check] at h; contradiction
    | ok v => rw [check] at h; exact (Except.ok.inj h).symm
  · intro h
    obtain ⟨cs,enc,eq⟩ := single _ _ _ _ _ h
    simp only [Array.mem_singleton]
    refine ⟨by simp, ?_⟩
    rintro op rfl
    exact ⟨cs,x11_present _ _ _ _ enc,eq,(encode_covers _ _ _ _ enc).2.offset⟩

/-- Link the staged runtime cache to the fresh display list used by publication. -/
theorem partial_present_live : Spec.partial_present_live := by
  intro σ μ ε ρ lim mode p s e cs staged t prev pub
  let out := (Runtime.stepWith mode p s e cs).2
  obtain ⟨_,f,a,_,_,_,_,_,_,_,_,_,b,front,_,fresh,ops⟩ :=
    Runtime.step_snapshot mode p s e cs pub
  let d := (a.frame staged).displayList
  refine ⟨b,d,front,fresh,ops,?_⟩
  intro old was x y hin diff
  change out.present = Presentation.upload t.format b.surface (Presentation.dirty t prev d) at ops
  change ∃ op ∈ out.present, _
  rw [ops,was]
  apply Presentation.upload_covers _ _ _ _ _ hin
  apply Presentation.changed_dirty
  · rw [← fresh]; exact hin
  · rw [← fresh]; exact diff

/-- Window invalidation overrides any previous match. -/
theorem partial_present_fallback : Spec.partial_present_fallback := by
  constructor
  · intro σ μ lim s e h
    rcases h with h|h <;> simp [Runtime.window,h]
  intro t prev d h
  cases prev with
  | none => rfl
  | some b =>
    have invalid : ¬ Presentation.reusable t b := by
      rcases h with force|bad
      · intro ok
        exact Bool.noConfusion (force.symm.trans ok.1)
      · exact bad b rfl
    simp [Presentation.dirty,invalid]

end LeanGtk.Proofs
