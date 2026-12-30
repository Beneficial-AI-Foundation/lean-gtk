import LeanGtk.Text.History
import LeanGtk.Text.Unicode.LineEnds
import LeanGtk.Tree.Field

/-! # Texts without a line end (Plan.md §4.3 T-3, §4.6 H-10, review/PLAN.md §4b.line)

A field of one line takes the line ends out of every text before it inserts it (`Field.singleLine`). Here it is
shown that this is enough: no edit, undo or redo brings a line end into such a text, and `Field.singleLine` leaves
such a text as it is. So what a field tells its program is exactly the text that it holds.

The two lemmas about `Field.singleLine` need a fact about the tables of Unicode, `Unicode.LineEndsAlone`. It is proved in
`Text/Unicode/TableFacts.lean`. No running code uses this module.
-/

namespace LeanGtk

open Unicode

/-- The text has no character that ends a line. -/
def Lined (text : String) : Prop := ∀ c ∈ text.toList, ¬LineEnd c

namespace Lined

theorem empty : Lined "" := fun _ mem => by simp at mem

theorem append {a b : String} (h : Lined a) (k : Lined b) : Lined (a ++ b) := by
  intro c mem
  rw [String.toList_append] at mem
  exact (List.mem_append.mp mem).elim (h c) (k c)

theorem join {gs : List String} (h : ∀ g ∈ gs, Lined g) : Lined (String.join gs) := by
  induction gs with
  | nil => simpa using empty
  | cons g gs ih =>
    rw [String.join_cons]
    exact (h g (.head _)).append (ih fun x mem => h x (.tail _ mem))

theorem of_join {gs : List String} (h : Lined (String.join gs)) : ∀ g ∈ gs, Lined g := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [String.join_cons] at h
    have h' (c : Char) (mem : c ∈ g.toList ∨ c ∈ (String.join gs).toList) : ¬LineEnd c :=
      h c (by rw [String.toList_append]; exact List.mem_append.mpr mem)
    exact List.forall_mem_cons.mpr ⟨fun c mem => h' c (.inl mem),ih fun c mem => h' c (.inr mem)⟩

/-- A part between two characters of the text. -/
theorem slice {lim : Limits} {b : TextBuffer lim} (h : Lined b.text) (first last : Nat) : Lined (b.slice first last) := by
  have all : ∀ g ∈ b.clusters.toList, Lined g := of_join (by rw [b.segmented,(Grapheme.partition _).1]; exact h)
  refine join fun g mem => all g ?_
  rw [Array.toList_extract,List.extract_eq_take_drop] at mem
  exact List.mem_of_mem_drop (List.mem_of_mem_take mem)

/-- **The field for one line leaves such a text as it is.** -/
theorem singleLine {text : String} (h : Lined text) : Field.singleLine text = text := by
  have keep : ∀ c ∈ LineBreak.measureText (fun _ => 0) text, LineBreak.mandatory [c] [] = false := by
    intro c m
    simp only [LineBreak.measureText,List.mem_map] at m
    obtain ⟨g,mem,rfl⟩ := m
    rw [Bool.eq_false_iff]
    intro ends
    obtain ⟨d,first,cls⟩ := (LineBreak.mandatory_single _ _).mp ends
    refine of_join (gs := (Grapheme.clusters text).toList) (by rw [(Grapheme.partition _).1]; exact h) g mem d
      (List.mem_of_mem_head? first) ?_
    simpa [LineEnd] using cls
  unfold Field.singleLine
  rw [List.map_congr_left (g := LineBreak.Cluster.text) fun c m => by rw [keep c m]; rfl]
  exact LineBreak.measureText_join _ _

/-- **What it gives has no line end.** -/
theorem of_singleLine [alone : LineEndsAlone] (text : String) : Lined (Field.singleLine text) := by
  refine join fun x piece => ?_
  obtain ⟨c,mem,rfl⟩ := List.mem_map.mp piece
  clear piece
  simp only [LineBreak.measureText,List.mem_map] at mem
  obtain ⟨g,mem,made⟩ := mem
  have made := congrArg LineBreak.Cluster.text made
  split
  · intro d mem
    have : d = ' ' := by simpa using mem
    exact this ▸ fun ends => absurd (alone.only _ ends) (by decide)
  · rename_i no
    obtain ⟨r,rest,text,inside⟩ := Grapheme.clusters_inner _ g (Array.mem_toList_iff.mp mem)
    dsimp only at made
    subst made
    have head : ¬LineEnd r := fun ends =>
      no ((LineBreak.mandatory_single _ _).mpr ⟨r,by simp [text],by simpa [LineEnd] using ends⟩)
    intro d mem ends
    rw [text] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact head ends
    · exact head (alone.cr r (inside d mem (alone.control d ends)))

/-- **An edit brings no line end into the text**, unless one is inserted. -/
theorem apply {lim : Limits} {b next : TextBuffer lim} {e : Edit} (h : Lined b.text) (new : ∀ s, e = .insert s → Lined s)
    (ok : b.apply e = .ok next) : Lined next.text := by
  rw [TextBuffer.apply_text ok]
  cases does : b.replaced e with
  | none => exact h
  | some r =>
    obtain ⟨first,last,s⟩ := r
    refine ((h.slice _ _).append ?_).append (h.slice _ _)
    cases e <;> simp only [TextBuffer.replaced] at does
    · cases does; exact new _ rfl
    all_goals first
      | contradiction
      | (split at does
         · cases does; exact empty
         · split at does <;> cases does
           exact empty)

end Lined

/-- The text now and each step of the undo history have no line end. -/
structure EditHistory.Lined {lim : Limits} (h : EditHistory lim) : Prop where
  current : LeanGtk.Lined h.current.text
  past : ∀ b ∈ h.past, LeanGtk.Lined b.text
  future : ∀ b ∈ h.future, LeanGtk.Lined b.text

namespace EditHistory.Lined
variable {lim : Limits} {h : EditHistory lim}

theorem start {b : TextBuffer lim} (own : LeanGtk.Lined b.text) : (EditHistory.start b).Lined :=
  ⟨own,by simp [EditHistory.start],by simp [EditHistory.start]⟩

theorem record (own : h.Lined) {b : TextBuffer lim} (new : LeanGtk.Lined b.text) : (h.record b).Lined := by
  unfold EditHistory.record
  split
  · exact ⟨new,List.forall_mem_cons.mpr ⟨own.current,fun b mem => own.past b (List.mem_of_mem_take mem)⟩,by simp⟩
  · exact ⟨new,by simp,by simp⟩

theorem apply (own : h.Lined) {e : Edit} (new : ∀ s, e = .insert s → LeanGtk.Lined s) {next : EditHistory lim}
    (ok : h.apply e = .ok next) : next.Lined := by
  unfold EditHistory.apply at ok
  cases done : h.current.apply e with
  | error _ => rw [done] at ok; cases ok
  | ok b => rw [done] at ok; cases ok; exact own.record (own.current.apply new done)

theorem undo (own : h.Lined) : h.undo.Lined := by
  obtain ⟨now,past,future,n,bound⟩ := h
  cases past with
  | nil => exact own
  | cons b rest =>
    exact ⟨own.past b (.head _),fun x mem => own.past x (.tail _ mem),List.forall_mem_cons.mpr ⟨own.current,own.future⟩⟩

theorem redo (own : h.Lined) : h.redo.Lined := by
  obtain ⟨now,past,future,n,bound⟩ := h
  cases future with
  | nil => exact own
  | cons b rest =>
    exact ⟨own.future b (.head _),List.forall_mem_cons.mpr ⟨own.current,own.past⟩,fun x mem => own.future x (.tail _ mem)⟩

/-- Another selection in the present text. -/
theorem select (own : h.Lined) (anchor caret : Nat) :
    ({h with current := h.current.select anchor caret} : EditHistory lim).Lined := ⟨own.current,own.past,own.future⟩

end EditHistory.Lined
end LeanGtk
