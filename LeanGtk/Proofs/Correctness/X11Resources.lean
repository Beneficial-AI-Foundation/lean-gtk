import LeanGtk.Spec.Correctness.X11Resources

/-! # Resource safety of emitted operations (Plan.md §4.10 B-4, B-5) -/

namespace LeanGtk.Proofs
open X11 X11.Ids X11.Resources

private theorem effect {lim : Limits} {info : Wire.Setup.Info} {s : Ids.State lim}
    {n : Nat} {auth : List Handle} {a : Action} {u : Update lim}
    (applied : Applied info s n auth a u) :
    s.Trace u.ids ∧ u.ids.last = n ∧ Spec.X11Effect info s n auth u a := by
  cases applied with
  | @use t ok =>
    obtain ⟨_,last,_,uses⟩ := s.use_ok t n auth ok
    exact ⟨.use (.start s) ok,last,rfl,fun h hm => (uses h hm).2.2⟩
  | @create t h k p parent hp ok =>
    obtain ⟨_,_,last,kind,birth,grant,fresh,live,held,refs⟩ := s.create_ok t n k auth p h ok
    exact ⟨.create (.start s) ok,last,h,p,rfl,hp,rfl,kind,birth,grant,fresh,live,held,
      fun x hm => (refs x hm).2.2⟩
  | @destroy t h owns ok =>
    obtain ⟨_,_,last,live,grant,dead,held,children⟩ := s.destroy_ok t n h ok
    exact ⟨.destroy (.start s) ok,last,rfl,h,owns,rfl,rfl,live,grant,dead,held,children⟩

/-- Connect the queued packet and its real operands to the table transition. -/
theorem x11_resources : Spec.x11_resources := by
  intro lim info s seq caps op auth tag out ok
  obtain ⟨_,serial,wire,h⟩ := Resources.issue_ok _ _ _ _ _ _ _ _ ok
  refine ⟨serial,wire,?_,out.ids.distinct,?_⟩
  · split at h
    · rw [h.1]
      exact .start s
    · obtain ⟨_,_,_,_,_,applied⟩ := h
      exact (effect applied).1
  · split at h
    · rename_i sync
      rw [ite_eq_left sync]
      exact h
    · rename_i normal
      rw [ite_eq_right normal]
      obtain ⟨d,inspect,authz,applied⟩ := h.2.2
      obtain ⟨_,last,act⟩ := effect applied
      exact ⟨h,last,d,inspect,authz,act⟩

/-- Trace composition preserves quarantine and permanently excludes stale handles. -/
theorem x11_resources_lifetime : Spec.x11_resources_lifetime := by
  intro lim info s t seq caps op auth tag out trace ok normal
  obtain ⟨_,_,_,_,submitted⟩ := x11_resources lim info t seq caps op auth tag out ok
  simp only [normal,Bool.false_eq_true,↓reduceIte] at submitted
  obtain ⟨checked,_,d,_,_,act⟩ := submitted
  constructor
  · intro h dead mem
    exact (trace.follows.dead h dead).2 (checked.2.1 h mem)
  · intro id n h held waiting created
    obtain ⟨_,r,hr,eq,_⟩ := trace.follows.held id n held waiting
    unfold Spec.X11Effect at act
    split at act
    · rw [act.1] at created
      contradiction
    · obtain ⟨x,_,hx,_,xid,_,_,_,fresh,_⟩ := act
      rw [hx] at created
      cases created
      intro same
      exact fresh (List.mem_map.mpr ⟨r,hr,eq.trans (same.symm.trans xid)⟩)
    · rw [act.1] at created
      contradiction

end LeanGtk.Proofs
