import LeanGtk.Text.Unicode.LineBreak

/-!
# Simple hard-line boundaries (Plan.md §4.4 T-4, §8.3 S5, §8.4 P-1)

Cache the ASCII AL and LF classifications from the pinned Unicode table.
Each accepted scalar resolves the preceding LF immediately. Count only
accepted scalars so a single miss discards the whole tentative array.
-/

namespace LeanGtk.Unicode.LineBreak

private def kinds : Thunk (Array (Option Bool)) :=
  ⟨fun _ => Array.ofFn (n := 128) fun i =>
    let k := lineBreak i.val
    if k = "AL" ∨ k = "LF" then some (k == "LF") else none⟩

@[inline] private def classify (c : Char) : Option Bool :=
  if h : c.toNat < 128 then kinds.get[c.toNat]'(by simpa [kinds,Thunk.get] using h) else none

private theorem hit {c : Char} {lf : Bool} (h : classify c = some lf) :
    (lineBreak c.toNat = "AL" ∨ lineBreak c.toNat = "LF") ∧ lf = (lineBreak c.toNat == "LF") := by
  unfold classify at h
  split at h
  · simp only [kinds, Thunk.get, Array.getElem_ofFn] at h
    split at h
    · cases h
      exact ⟨by assumption,rfl⟩
    · contradiction
  · contradiction

private abbrev State := Nat × Bool × Array Bool

@[inline] private def advance (s : State) (c : Char) : State :=
  match classify c with
  | none => s
  | some lf => (s.1+1,lf,if s.2.1 then s.2.2.setIfInBounds s.1 true else s.2.2)

private def directStep (s : State) (c : Char) : State :=
  (s.1+1,lineBreak c.toNat == "LF",if s.2.1 then s.2.2.setIfInBounds s.1 true else s.2.2)

private theorem count (cs : List Char) (s : State) :
    (cs.foldl advance s).1 ≤ s.1 + cs.length := by
  induction cs generalizing s with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons,List.length_cons]
    apply Nat.le_trans (ih _)
    unfold advance
    split <;> simp <;> omega

private theorem complete (cs : List Char) (s : State)
    (h : (cs.foldl advance s).1 = s.1 + cs.length) :
    cs.foldl advance s = cs.foldl directStep s ∧
      ∀ c ∈ cs, lineBreak c.toNat = "AL" ∨ lineBreak c.toNat = "LF" := by
  induction cs generalizing s with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons,List.length_cons] at h
    cases hc : classify c with
    | none =>
      simp only [advance,hc] at h
      have := count cs s
      omega
    | some lf =>
      obtain ⟨ok,he⟩ := hit hc
      have eq : advance s c = directStep s c := by simp [advance,hc,he,directStep]
      rw [eq] at h
      obtain ⟨hs,ht⟩ := ih (directStep s c) (by simpa [directStep,Nat.add_assoc,Nat.add_comm,
        Nat.add_left_comm] using h)
      simp only [List.foldl_cons,eq,hs,List.forall_mem_cons]
      exact ⟨True.intro,ok,ht⟩

/-- Scan AL/LF documents in one pass. Other inputs retain all contextual
decisions, including CRLF and breaks on either side of a non-ASCII scalar. -/
def boundariesFast (text : String) : Array Bool :=
  if text.utf8ByteSize != text.length then boundaries text else
  let s := text.foldl advance (0,false,Array.replicate text.length false)
  if s.1 = text.length then s.2.2.push true else boundaries text

/-- Inactive compiler substitution for callers computing full line-break flags. -/
theorem boundaries_eq_fast : boundaries = boundariesFast := by
  funext text
  unfold boundariesFast
  split
  · rfl
  dsimp only
  split
  · rename_i h
    obtain ⟨eq,all⟩ := complete text.toList (0,false,Array.replicate text.length false)
      (by simpa [String.foldl_eq_foldl_toList,String.length_toList] using h)
    rw [boundaries_simple text all,String.foldl_eq_foldl_toList,eq]
    rfl
  · rfl

end LeanGtk.Unicode.LineBreak
