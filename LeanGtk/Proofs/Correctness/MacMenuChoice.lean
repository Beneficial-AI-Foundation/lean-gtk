import LeanGtk.Spec.Correctness.MacMenuChoice

/-! # Choices of an older macOS menu (Plan.md §4.6 H-7, §4.10 S-7, §4.11 C-1; docs/menu-choice-plan.md §5.3) -/

namespace LeanGtk.Proofs
open Mac.Menu

/-- A frame with the same rows keeps the revision and sends nothing (S-7, H-7). -/
theorem menu_same_rows : Spec.menu_same_rows := by
  intro μ lim s table title
  refine ⟨fun e h => by simp only [Snapshot.update,h],fun next packet h => ?_⟩
  by_cases c : s.revision ≠ 0 ∧ next.groups = s.groups
  · obtain ⟨out,eq,groups,rev,shown,target⟩ := Snapshot.update_same h c.1 c.2
    exact ⟨out,none,eq,groups,target,fun _ _ => ⟨rev,rfl,shown⟩,
      fun new => (new.elim c.1 (· c.2)).elim⟩
  · have new : s.revision = 0 ∨ next.groups ≠ s.groups := by
      by_cases z : s.revision = 0
      · exact .inl z
      · exact .inr fun e => c ⟨z,e⟩
    exact ⟨next,some packet,Snapshot.update_new h new,rfl,fun _ => rfl,
      fun a b => (c ⟨a,b⟩).elim,fun _ => ⟨rfl,rfl⟩⟩

/-- Few older menus are remembered, the replaced one among them (S-7). -/
theorem menu_older_bounded : Spec.menu_older_bounded := by
  intro μ lim s next table title
  refine ⟨fun packet h => (Snapshot.publish_shown h).1,fun h => ⟨next.shown_bounded,?_⟩⟩
  have published : ∀ packet, s.publish table title = .ok (next,packet) →
      (next.revision ≠ s.revision → s.revision ≠ 0 → next.shown s.revision = some s.groups) ∧
      ∀ revision groups, revision ≠ next.revision → next.shown revision = some groups →
        s.shown revision = some groups :=
    fun packet h => ⟨fun _ => (Snapshot.publish_shown h).2.1,(Snapshot.publish_shown h).2.2⟩
  rcases h with ⟨packet,h⟩ | ⟨sent,h⟩
  · exact published packet h
  · cases p : s.publish table title with
    | error e => rw [(menu_same_rows μ lim s table title).1 e p] at h; exact nomatch h
    | ok made =>
      obtain ⟨new,packet⟩ := made
      obtain ⟨out,sent',eq,_,_,same,other⟩ := (menu_same_rows μ lim s table title).2 new packet p
      rw [eq] at h
      cases Except.ok.inj h
      by_cases c : s.revision = 0 ∨ new.groups ≠ s.groups
      · obtain ⟨rfl,_⟩ := other c
        exact published packet p
      · have c := not_or.mp c
        obtain ⟨rev,_,shown⟩ := same c.1 (Decidable.not_not.mp c.2)
        exact ⟨fun ne => (ne rev).elim,fun r g _ h => (shown r).symm.trans h⟩

/-- A choice of an older menu reaches the same row of now, or nothing (S-7, C-1, H-7). -/
theorem menu_choice_late : Spec.menu_choice_late := by
  intro μ lim s ledger revision tag cause
  refine ⟨fun e => e ▸ s.late_current ledger tag cause,fun ne => ⟨fun out h => ?_,?_⟩⟩
  · obtain ⟨groups,known,g,hg,old,ho,t,now,hn,k,row,hr,same,eq⟩ := Snapshot.late_some ne h
    simp only [Item.same,Bool.and_eq_true,beq_iff_eq] at same
    obtain ⟨⟨⟨⟨was,is⟩,key⟩,title⟩,hint⟩ := same
    exact ⟨groups,known,g,hg,old,ho,t,was,now,hn,k,row,hr,key,title,hint,is,eq⟩
  · rintro groups known g hg old ho rfl was rows first h
    have eq : old.same = fun row => decide (row.key = old.key ∧ row.title = old.title ∧
        row.hint = old.hint ∧ row.enabled = true) := by
      funext row
      rw [Bool.eq_iff_iff]
      simp only [Item.same,was,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,true_and]
      exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨b,c,d,a⟩,fun ⟨b,c,d,a⟩ => ⟨⟨⟨a,b⟩,c⟩,d⟩⟩
    have := Snapshot.late_first ledger cause ne known hg ho (row := first) (by rw [eq]; exact h)
    exact ⟨this.2,this.1⟩

end LeanGtk.Proofs
