import LeanGtk.Spec.Security.DialogTypes
import LeanGtk.Proofs.Security.Grants

/-! # File types of a dialog (Plan.md §4.11 C-1 and C-3) -/

namespace LeanGtk.Proofs

private theorem valid_types {d : DialogRequest} (h : d.validTypes = true) :
    d.types.length ≤ 16 ∧ ∀ t ∈ d.types,
      t ≠ "" ∧ t.utf8ByteSize ≤ 16 ∧ ∀ c ∈ t.toList, c.isAlphanum = true := by
  simp only [DialogRequest.validTypes,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨h.1,fun t mem => ?_⟩
  have ok := h.2 t mem
  simp only [DialogRequest.fileType,Bool.and_eq_true,decide_eq_true_eq,String.all_bool_eq,
    List.all_eq_true] at ok
  exact ⟨by simpa using ok.1.1,ok.1.2,ok.2⟩

/-- The check stands between the gate and the host (C-1, C-3). -/
theorem dialog_types_checked : Spec.dialog_types_checked := by
  intro μ ε lim a session owner
  refine ⟨fun s cmds r mem token d request => ?_,fun s token d bad => ?_,fun d h => ?_⟩
  · obtain ⟨u,v,issued⟩ := (Commands.transcript a session owner s cmds).2.2.1 r mem
    rw [request] at issued
    have guarded := (Cmd.execute_checked _ _ _ _ _
      (Commands.issued_guard a session owner _ _ _ _ _ issued)).1
    have checked := Commands.issued_check a session owner _ _ _ _ _ issued
    rw [guarded] at checked
    exact valid_types (Cmd.check_dialog checked)
  · by_cases ok : a.accepts lim token = true
    · exact ⟨.invalidArgument "file types of a dialog",rfl,by
        simp [Commands.issue,Cmd.check,DialogRequest.checkTypes,Cmd.execute,ok,bad]⟩
    · exact ⟨Cmd.denied,rfl,by
        simp [Commands.issue,Cmd.check,DialogRequest.checkTypes,Cmd.execute,ok,bad]⟩
  · simp [DialogRequest.validTypes,h]

/-- Two texts without the separator, each followed by nothing or a separator, are equal piece by piece. -/
private theorem split_eq {α : Type} {z : α} {a b r s : List α} (ha : z ∉ a) (hb : z ∉ b)
    (hr : r = [] ∨ ∃ t, r = z :: t) (hs : s = [] ∨ ∃ t, s = z :: t) (h : a ++ r = b ++ s) :
    a = b ∧ r = s := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,h⟩
    | cons x b =>
      rcases hr with rfl | ⟨t,rfl⟩
      · simp at h
      · simp only [List.nil_append,List.cons_append,List.cons.injEq] at h
        exact absurd (h.1 ▸ List.mem_cons_self) hb
  | cons x a ih =>
    cases b with
    | nil =>
      rcases hs with rfl | ⟨t,rfl⟩
      · simp at h
      · simp only [List.nil_append,List.cons_append,List.cons.injEq] at h
        exact absurd (h.1 ▸ List.mem_cons_self) ha
    | cons y b =>
      simp only [List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,rfl⟩ := ih (fun m => ha (.tail _ m)) (fun m => hb (.tail _ m)) h.2
      exact ⟨by rw [h.1],rfl⟩

private abbrev tail (types : List String) : List Char := types.flatMap fun t => '\x00' :: t.toList

private theorem tail_start (types : List String) :
    tail types = [] ∨ ∃ t, tail types = '\x00' :: t := by
  cases types with
  | nil => exact .inl rfl
  | cons t rest => exact .inr ⟨t.toList ++ tail rest,rfl⟩

private theorem tail_inj {a b : List String} (ha : ∀ t ∈ a, '\x00' ∉ t.toList)
    (hb : ∀ t ∈ b, '\x00' ∉ t.toList) (h : tail a = tail b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | simp [tail] at h
  | cons t a ih =>
    cases b with
    | nil => simp [tail] at h
    | cons u b =>
      simp only [tail,List.flatMap_cons,List.cons_append,List.cons.injEq,true_and] at h
      obtain ⟨eq,rest⟩ := split_eq (ha t (by simp)) (hb u (by simp)) (tail_start a) (tail_start b) h
      rw [String.toList_inj.mp eq,
        ih (fun t m => ha t (.tail _ m)) (fun t m => hb t (.tail _ m)) rest]

private theorem no_zero {d : DialogRequest} (h : d.validTypes = true) : ∀ t ∈ d.types, '\x00' ∉ t.toList :=
  fun t mem zero => absurd (((valid_types h).2 t mem).2.2 _ zero) (by decide)

/-- The payload is determined by the request, and determines its title and types (C-3). -/
theorem dialog_types_packet : Spec.dialog_types_packet := by
  refine ⟨fun μ ε lim s next c r p ok => ?_,fun d e md me vd ve td te eq => ?_,fun d h => ?_⟩
  · obtain ⟨_,d,_,rest⟩ := Mac.Panels.State.dispatch_types ok
    exact ⟨d,rest⟩
  · have eq := String.toByteArray_inj.mp eq
    simp only [Mac.Transfer.panelText,beq_iff_eq,md,me,ite_false] at eq
    have eq := String.ofList_injective eq
    have title (s : String) (h : s.contains '\x00' = false) : '\x00' ∉ s.toList := by
      simpa using h
    obtain ⟨same,types⟩ := split_eq (title _ td) (title _ te) (tail_start _) (tail_start _) eq
    exact ⟨String.toList_inj.mp same,tail_inj (no_zero vd) (no_zero ve) types⟩
  · rcases h with h | h <;> simp [Mac.Transfer.panelText,h]

/-- Every way to a grant checks the path against the request (C-3). -/
theorem dialog_types_grant : Spec.dialog_types_grant := by
  refine ⟨fun g source mode types => g.dialog.allows_extension g.path ?_ mode types,fun d path h => ?_⟩
  · rcases source with ⟨_,_,_,_,ok⟩ | ⟨_,_,_,ok⟩ | ⟨s,i,ok⟩
    · exact Mac.Panels.State.grant_allows _ _ _ _ ok
    · exact Win.Dialog.selection_allows _ _ _ _ ok
    · obtain ⟨_,chosen,dialog⟩ := (chooser_grant.1 s i g).mp ok
      rw [dialog]
      exact s.candidate_allows _ chosen
  · rcases h with h | h <;> simp [DialogRequest.allows,h]

end LeanGtk.Proofs
