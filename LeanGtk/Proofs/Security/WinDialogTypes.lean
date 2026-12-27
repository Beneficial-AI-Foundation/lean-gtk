import LeanGtk.Spec.Security.WinDialogTypes
import LeanGtk.Proofs.Security.DialogTypes

/-! # The filter of a Win32 file dialog (Plan.md §4.11 C-1 and C-3) -/

namespace LeanGtk.Proofs

private theorem alnum {d : DialogRequest} (h : d.validTypes = true) :
    ∀ t ∈ d.types, ∀ c ∈ t.toList, c.isAlphanum = true := by
  simp only [DialogRequest.validTypes,DialogRequest.fileType,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,String.all_bool_eq] at h
  exact fun t mem => (h.2 t mem).2

private theorem utf8_length (cs : List Char) : cs.length ≤ (String.ofList cs).utf8ByteSize := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have split : String.ofList (c :: cs) = String.ofList [c] ++ String.ofList cs := by
      apply String.toList_inj.mp
      simp
    have one : (String.ofList [c]).utf8ByteSize = c.utf8Size := by
      rw [show String.ofList [c] = "".push c from String.toList_inj.mp (by simp),String.utf8ByteSize_push]
      simp
    have := c.utf8Size_pos
    rw [split,String.utf8ByteSize_append,one,List.length_cons]
    omega

private theorem short {d : DialogRequest} (h : d.validTypes = true) :
    d.types.length ≤ 16 ∧ ∀ t ∈ d.types, t.toList.length ≤ 16 := by
  simp only [DialogRequest.validTypes,DialogRequest.fileType,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true] at h
  exact ⟨h.1,fun t mem => Nat.le_trans
    (by simpa using utf8_length t.toList) (h.2 t mem).1.2⟩

private theorem joined (types : List String) :
    (";".intercalate (types.map ("*." ++ ·))).toList =
      [';'].intercalate (types.map fun t => '*' :: '.' :: t.toList) := by
  simp [String.toList_intercalate,Function.comp_def]

private theorem joined_cons (t u : String) (rest : List String) :
    [';'].intercalate ((t :: u :: rest).map fun t => '*' :: '.' :: t.toList) =
      '*' :: '.' :: t.toList ++ [';'] ++ [';'].intercalate ((u :: rest).map fun t => '*' :: '.' :: t.toList) :=
  List.intercalate_cons_cons

private theorem joined_chars (types : List String) (ok : ∀ t ∈ types, ∀ c ∈ t.toList, c.isAlphanum = true) :
    ∀ c ∈ [';'].intercalate (types.map fun t => '*' :: '.' :: t.toList),
      c.isAlphanum = true ∨ c = '*' ∨ c = '.' ∨ c = ';' := by
  induction types with
  | nil => simp
  | cons t rest ih =>
    have ih := ih fun u mem => ok u (.tail _ mem)
    have own := ok t (by simp)
    intro c mem
    cases rest with
    | nil =>
      simp at mem
      rcases mem with h | h | h <;> simp_all
    | cons u rest =>
      rw [joined_cons] at mem
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with ((h | h | h) | h) | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inl (own c h)
      · exact .inr (.inr (.inr h))
      · exact ih c h

private theorem joined_length (types : List String) (ok : ∀ t ∈ types, t.toList.length ≤ 16) :
    ([';'].intercalate (types.map fun t => '*' :: '.' :: t.toList)).length ≤ 19 * types.length - 1 := by
  induction types with
  | nil => simp
  | cons t rest ih =>
    have ih := ih fun u mem => ok u (.tail _ mem)
    have own := ok t (by simp)
    cases rest with
    | nil => simp only [List.map_cons,List.map_nil,List.intercalate_singleton,List.length_cons,List.length_nil]; omega
    | cons u rest =>
      rw [joined_cons]
      simp only [List.length_append,List.length_cons,List.length_nil] at ih ⊢
      omega

/-- Every character and piece comes from a type or is a separator (C-3). -/
theorem win_dialog_filter : Spec.win_dialog_filter := by
  refine ⟨fun d valid mode types => ?_,fun d valid => ?_,fun d t rest h => ?_,fun d h => ?_⟩
  · have pieces := String.toList_split_intercalate (c := ';') (l := d.types.map ("*." ++ ·)) (by
      intro s mem
      obtain ⟨t,own,rfl⟩ := List.mem_map.mp mem
      intro bad
      simp only [String.toList_append,List.mem_append] at bad
      rcases bad with bad | bad
      · exact absurd bad (by decide)
      · exact absurd (alnum valid t own _ bad) (by decide))
    rw [Win.Dialog.pattern,ite_eq_right mode]
    simpa [types] using pieces
  · refine ⟨?_,?_,alnum valid,?_⟩
    · unfold Win.Dialog.pattern
      split
      · simp
      · rw [joined]
        have := joined_length d.types (short valid).2
        have := (short valid).1
        omega
    · unfold Win.Dialog.pattern
      split
      · simp
      · rw [joined]
        exact joined_chars d.types (alnum valid)
    · unfold Win.Dialog.extension
      split
      · cases e : d.types with
        | nil => simp
        | cons t rest => exact alnum valid t (by simp [e])
      · simp
  · simp [Win.Dialog.extension,h]
  · rcases h with h | h <;> simp [Win.Dialog.pattern,Win.Dialog.extension,h]

/-- The request was checked before the dialog, and its path after it (C-1, C-3). -/
theorem win_dialog_typed : Spec.win_dialog_typed := by
  intro σ μ ε ρ τ lim s t
  refine ⟨fun serial d deadline next h => ?_,fun resume h => ?_⟩
  · obtain ⟨_,r,_,c,act,_,_,_,_,p,_⟩ := (s.plan_transfer t).2.2 _ _ _ _ h
    exact Win.Dialog.prepare_types c r act d _ p
  · obtain ⟨serial,d,asked,all⟩ := s.plan_chosen t resume h
    refine ⟨serial,d,asked,fun bytes => ?_⟩
    obtain ⟨n,answer,ok,free,answers,rest⟩ := all bytes
    refine ⟨n,answer,ok,free,answers,?_⟩
    rcases rest with ⟨b,g,_,sel,same,count⟩ | ⟨none',same,count⟩
    · have dialog := (Win.Dialog.selection_ok lim d b g sel).1
      refine .inl ⟨g,same,dialog,count,fun mode types => ?_⟩
      have allows := Win.Dialog.selection_allows lim d b g sel
      rw [dialog] at allows
      exact d.allows_extension g.path allows mode types
    · exact .inr ⟨same,count,fun b eq g => none' b g eq⟩

end LeanGtk.Proofs
