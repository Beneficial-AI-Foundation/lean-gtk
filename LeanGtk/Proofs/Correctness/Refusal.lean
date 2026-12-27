import LeanGtk.Spec.Correctness.Refusal

/-! # Proofs of `LeanGtk.Spec.Correctness.Refusal` -/

namespace LeanGtk.Proofs

private theorem failures_none (rs : List Error) : Commands.failures [] rs = [] :=
  List.eq_nil_of_sublist_nil (Commands.failures_sublist [] rs)

private theorem mem_failures (e : Error) (es rs : List Error) :
    e ∈ Commands.failures es rs ↔ rs.count e < es.count e := by
  rw [← List.count_pos_iff,Commands.count_failures]
  omega

private theorem denied_mem {μ ε : Type} {records : List (Commands.Receipt μ ε)}
    {r : Commands.Receipt μ ε} (h : r ∈ records) {reason : Error}
    (denied : r.request = .denied reason) : reason ∈ Commands.denials records :=
  List.mem_filterMap.mpr ⟨r,h,by rw [denied]⟩

/-- Every refusal of a step is one of its errors, and the failures are what is left. -/
theorem refusals_and_failures : Spec.refusals_and_failures := by
  intro σ μ ε ρ lim mode p s input commands out
  constructor
  · let incoming := Runtime.receiveInput p s input
    let w := Runtime.update mode p s incoming commands input
    have sub : (incoming.refused ++ (w.issued.errors ++ w.refused)).Sublist out.errors :=
      ((Runtime.receiveInput_refused p s input).append
        (Runtime.update_refused mode p s incoming commands input .grid)).trans (List.sublist_append_left _ _)
    have none (ts : List Nat) : Commands.denials (ts.map (.paste (μ := μ) (ε := ε))) = [] := by
      induction ts with
      | nil => rfl
      | cons _ _ ih => exact ih
    have same : out.refusals = w.issued.errors ++ (incoming.refused ++ w.refused) := by
      show Commands.denials (w.issued.records ++ _) ++ (incoming.refused ++ w.refused) = _
      rw [Commands.denials,List.filterMap_append]
      show Commands.denials w.issued.records ++ Commands.denials _ ++ _ = _
      rw [none,List.append_nil]
      rfl
    rw [List.perm_iff_count]
    intro e
    rw [List.count_append,HostOutput.failures,Commands.count_failures]
    have := sub.count_le e
    rw [same]
    simp only [List.count_append] at this ⊢
    omega
  · intro r hr reason denied
    exact List.mem_append_left _ (denied_mem hr denied)

/-- Both kinds of output use the same count. -/
theorem failures_exact : Spec.failures_exact :=
  ⟨fun _ _ _ e => mem_failures e _ _,fun _ _ _ e => mem_failures e _ _⟩

/-- The other checks of an installation, of the frame and of the window's settings, do not look at
commands or errors. -/
theorem mac_refusals_harmless : Spec.mac_refusals_harmless := by
  intro σ μ ε ρ τ lim s b o out one
  have single : o.outputs.toList = [out] := by rw [one]
  constructor
  · intro e rest h
    simp only [Mac.Loop.State.install,single,h]
    rfl
  · intro h
    have clear : ({out with records := [],errors := [],refused := []} : HostOutput μ ε).failures = [] :=
      failures_none _
    simp only [Mac.Loop.State.install,single,h,clear,bind,Except.bind,pure,Except.pure]
    constructor
    · repeat' split
      all_goals simp_all [Except.map]
    · intro next ok
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; simp only [Mac.Loop.Stats.refuse,List.length_append,Nat.add_assoc])

/-- The only other check of an installation is that of the shared memory. -/
theorem wayland_refusals_harmless : Spec.wayland_refusals_harmless := by
  intro σ μ ε ρ τ δ lim s b o
  constructor
  · intro e rest h
    simp only [Wayland.Loop.State.install,h]
    rfl
  · intro clean
    have h : o.outputs.toList.flatMap (·.failures) = [] :=
      List.flatMap_eq_nil_iff.mpr fun out hm => clean out (Array.mem_toList_iff.mp hm)
    have clear : (o.outputs.map fun out =>
        ({out with records := [],errors := [],refused := []} : HostOutput μ ε)).toList.flatMap
          (·.failures) = [] := by
      rw [List.flatMap_eq_nil_iff,Array.toList_map]
      intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact failures_none _
    simp only [Wayland.Loop.State.install,h,clear,bind,Except.bind,pure,Except.pure]
    constructor
    · split <;> simp_all [Except.map]
    · intro next ok
      split at ok
      · contradiction
      · cases ok
        rfl

/-- An output without failures is only its work. -/
theorem x11_refusals_harmless : Spec.x11_refusals_harmless := by
  intro m _ _ φ μ ε ρ τ ops clean
  induction clean with
  | nil =>
    intro _
    refine ⟨rfl,fun out later e rest h => ?_⟩
    simp only [List.nil_append,Driver.XHost.commands,h,pure_bind]
  | cons o os ih =>
    intro all
    have ho := all o List.mem_cons_self
    obtain ⟨same,fail⟩ := ih fun x hx => all x (List.mem_cons_of_mem _ hx)
    have clear : ({o with errors := #[],refused := #[]} : Windows.Output μ ε).failures = [] :=
      failures_none _
    constructor
    · simp only [List.map_cons,Driver.XHost.commands,ho,clear,same]
      rfl
    · intro out later e rest h
      simp only [List.cons_append,Driver.XHost.commands,ho,bind_assoc]
      rw [fail out later e rest h]

end LeanGtk.Proofs
