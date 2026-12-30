import LeanGtk.Spec.Correctness.Modal
import LeanGtk.Proofs.Security.SecureActions

/-! # Modal focus and host press guarantees (Plan.md §4.6 H-5, H-8) -/

namespace LeanGtk.Proofs

private theorem modal_mem {μ : Type} {lim : Limits} (root : LaidOut μ lim)
    (accept : Retained μ → Bool) (id : NodeId) :
    id ∈ (Sheet.scope root accept).order ↔
    id ∈ (ModalScope.panel (Sheet.front root) accept).order := by
  refine ⟨ModalScope.confined _ _ _ _,?_⟩
  intro h
  apply (Focus.Scope.mem_ofTree root (Sheet.focusable root accept) id).mpr
  cases front : Sheet.front root with
  | none =>
    rw [front,Focus.Scope.exactOrder] at h
    simp [ModalScope.panel,Focus.Scope.ofEntries] at h
  | some panel =>
    have mem : panel ∈ root.children := Array.mem_of_getElem? front
    have inside := h
    rw [front] at inside
    obtain ⟨t,ht,eq,v,c,d,_⟩ := (Focus.Scope.mem_ofTree panel accept id).mp inside
    refine ⟨t,?_,eq,v,c,d,?_⟩
    · rw [Focus.nodes,A11y.nodes_eq,A11y.preorder,List.mem_cons]
      right
      rw [Focus.nodes,A11y.nodes_eq] at ht
      exact List.mem_flatMap.mpr ⟨⟨panel,mem⟩,by simp [mem],ht⟩
    · apply decide_eq_true
      change t.id ∈ (ModalScope.panel (Sheet.front root) accept).order
      exact eq.symm ▸ h

private theorem run_valid (s : Focus.Scope) (x : Focus.State) (actions : List ModalScope.Action) :
    s.Valid (ModalScope.run s x actions) := by
  have aux (xs : List ModalScope.Action) (start : Focus.State) (h : s.Valid start) :
      s.Valid (xs.foldl (ModalScope.step s) start) := by
    induction xs generalizing start with
    | nil => exact h
    | cons a tail ih => exact ih _ (ModalScope.valid_step s start a)
  exact aux actions _ (ModalScope.valid_step s x .repair)

/-- The window and panel have the same eligible identities. Apply cyclic
reachability and transfer validity from each state transition. -/
theorem modal_focus : Spec.modal_focus := by
  intro μ lim root accept
  let s := Sheet.scope root accept
  have mem := modal_mem root accept
  refine ⟨mem,fun a ha b hb => s.reaches a b ((mem a).mpr ha) ((mem b).mpr hb),?_⟩
  intro owner
  constructor
  · intro id h
    apply (mem id).mp
    change ModalScope.restore s owner = some id at h
    unfold ModalScope.restore at h
    cases eq : s.repair owner with
    | none => rw [eq] at h; exact s.valid_next none id h
    | some i =>
      rw [eq] at h
      exact ((s.repair_some owner id).mp (eq.trans h)).2
  · intro actions id h
    exact (mem id).mp (run_valid s owner actions id h)

/-- Installation repairs against the new restricted order. -/
theorem modal_present : Spec.modal_present := by
  intro μ α lim root cfg s time fresh policy id h
  rw [Route.present_focus] at h
  exact (modal_mem root cfg.focusable id).mp
    (((Sheet.scope root cfg.focusable).repair_some s.focus id).mp h).2

/-- Host routing always recognizes the reserved button identity. Its press
permission is the secure trace monitor, even under a custom host policy. -/
theorem alert_secure : Spec.alert_secure := by
  intro μ lim cfg subs a path xs ctx s target p id trace allowed
  have secure : (Host.routing cfg subs).secure target.id = true := by
    rw [id]
    rfl
  have permission := (Route.allowed_press _ _ _ _ _ allowed).2 secure
  change SecureAction.permit s.gate ctx s.activation.now target p = true at permission
  rw [trace] at permission
  exact secure_press μ lim xs ctx s.activation.now target p permission

end LeanGtk.Proofs
