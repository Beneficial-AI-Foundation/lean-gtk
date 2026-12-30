import LeanGtk.Text.Buffer

/-!
# Reference editing commands (Plan.md §3.7, §4.4 T-3)

Word motion uses runs of letters, marks, numbers and connector punctuation. Line motion
uses mandatory breaks and counts columns in graphemes. These are logical movements in
the text buffer, independent of soft wrapping, shaping and visual bidi layout.
-/

namespace LeanGtk

/-- The logical unit for an arrow-key movement. -/
inductive MoveUnit where
  | cluster
  | word
  | line
  deriving DecidableEq, Repr

/-- EditDirection in logical text order. For lines these mean up and down. -/
inductive EditDirection where
  | backward
  | forward
  deriving DecidableEq, Repr

/-- Text modification and selection commands. Extending a move keeps the original anchor. -/
inductive Edit where
  | insert (text : String)
  | deleteBackward
  | deleteForward
  | move (unit : MoveUnit) (direction : EditDirection) (extend : Bool := false)
  | select (anchor caret : Nat)
  | selectAll
  deriving DecidableEq, Repr

namespace TextBuffer

variable {lim : Limits}

-- If an edit joins the surrounding clusters, the splice position is inside the new
-- cluster. Choose the boundary immediately after it. No byte slicing is needed.
private def boundaryAtOrAfter (gs : Array String) (offset : Nat) : Nat :=
  let pos := gs.foldl (fun (state : Nat × Nat) g =>
    if state.1 < offset then (state.1 + g.utf8ByteSize, state.2 + 1) else state) (0, 0)
  pos.2

private def replace (b : TextBuffer lim) (first last : Nat) (s : String) :
    Result (TextBuffer lim) := do
  let left := b.slice 0 first
  let right := b.slice last b.length
  let offset := left.utf8ByteSize + s.utf8ByteSize
  -- Reject oversized inserts before constructing the new string or segmenting it.
  lim.check .paragraphBytes (offset + right.utf8ByteSize)
  let next ← ofString lim (left ++ s ++ right)
  let pos := boundaryAtOrAfter next.clusters offset
  return next.select pos pos

private def wordChar (g : String) : Bool :=
  let category := Unicode.generalCategory (g.front.toNat)
  category.startsWith "L" || category.startsWith "M" ||
    category.startsWith "N" || category == "Pc"

private def lineContent (g : String) : Bool :=
  let cls := Unicode.lineBreak (g.front.toNat)
  !(cls == "BK" || cls == "CR" || cls == "LF" || cls == "NL")

private def leftWhile (gs : Array String) (test : String → Bool) : Nat → Nat
  | 0 => 0
  | n+1 =>
    if h : n < gs.size then
      if test gs[n] then leftWhile gs test n else n+1
    else n+1

private def rightWhile (gs : Array String) (test : String → Bool) (n : Nat) : Nat :=
  if h : n < gs.size then
    if test gs[n] then rightWhile gs test (n+1) else n
  else n
termination_by gs.size - n

private def lineMove (b : TextBuffer lim) (dir : EditDirection) : Nat :=
  let gs := b.clusters
  let first := leftWhile gs lineContent b.caret
  let column := b.caret - first
  match dir with
  | .backward =>
    if first == 0 then 0
    else
      let last := first - 1
      min last (leftWhile gs lineContent last + column)
  | .forward =>
    let after := rightWhile gs lineContent b.caret + 1
    if after > b.length then b.length
    else min (rightWhile gs lineContent after) (after + column)

private def moveTo (b : TextBuffer lim) (unit : MoveUnit) (dir : EditDirection)
    (extend : Bool) : Nat :=
  match unit, dir with
  | .cluster, .backward =>
    if !extend && b.start != b.stop then b.start else b.caret - 1
  | .cluster, .forward =>
    if !extend && b.start != b.stop then b.stop else b.caret + 1
  | .word, .backward =>
    leftWhile b.clusters wordChar (leftWhile b.clusters (fun g => !wordChar g) b.caret)
  | .word, .forward =>
    rightWhile b.clusters (fun g => !wordChar g) (rightWhile b.clusters wordChar b.caret)
  | .line, dir => lineMove b dir

/-- Execute one command. Insertion replaces the selection. A deletion removes the
selection or one whole adjacent cluster. Text-changing commands re-segment the result. -/
def apply (b : TextBuffer lim) : Edit → Result (TextBuffer lim)
  | .insert s => replace b b.start b.stop s
  | .deleteBackward =>
    if b.start != b.stop then replace b b.start b.stop ""
    else if b.caret == 0 then .ok b
    else replace b (b.caret - 1) b.caret ""
  | .deleteForward =>
    if b.start != b.stop then replace b b.start b.stop ""
    else if b.caret == b.length then .ok b
    else replace b b.caret (b.caret + 1) ""
  | .move unit dir extend =>
    let pos := b.moveTo unit dir extend
    .ok (b.select (if extend then b.anchor else pos) pos)
  | .select a c => .ok (b.select a c)
  | .selectAll => .ok (b.select 0 b.length)

/-- A successful insertion replaces exactly the selected range, even when
re-segmentation changes the cluster boundaries at the splice. -/
theorem insert_text {b next : TextBuffer lim} {s : String}
    (h : b.apply (.insert s) = .ok next) :
    next.text = b.slice 0 b.start ++ s ++ b.slice b.stop b.length := by
  simp only [apply, replace, bind, Except.bind, ofString] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rename_i heq
  split at heq <;> try contradiction
  cases heq
  rfl

private theorem replace_ok (b : TextBuffer lim) (first last : Nat) (s : String)
    (h : (b.slice 0 first ++ s ++ b.slice last b.length).utf8ByteSize ≤ lim.paragraphBytes) :
    ∃ next, replace b first last s = .ok next := by
  have fit : (b.slice 0 first).utf8ByteSize + s.utf8ByteSize + (b.slice last b.length).utf8ByteSize ≤
      lim.paragraphBytes := by simpa [String.utf8ByteSize_append] using h
  simp [replace,Limits.check,Limits.get,fit,ofString,bind,Except.bind,pure,Except.pure]

/-- An insertion succeeds exactly if the whole new text is within the limit on its bytes. -/
theorem insert_ok_iff (b : TextBuffer lim) (s : String) :
    (∃ next, b.apply (.insert s) = .ok next) ↔
      (b.slice 0 b.start ++ s ++ b.slice b.stop b.length).utf8ByteSize ≤ lim.paragraphBytes := by
  constructor
  · rintro ⟨next,ok⟩
    rw [← insert_text ok]
    exact next.bytes_le
  · exact replace_ok b _ _ s

private theorem cut_le (gs : List String) (a b : Nat) (h : a ≤ b) :
    (String.join (gs.take a)).utf8ByteSize + (String.join (gs.drop b)).utf8ByteSize ≤
      (String.join gs).utf8ByteSize := by
  have split (n : Nat) : (String.join gs).utf8ByteSize =
      (String.join (gs.take n)).utf8ByteSize + (String.join (gs.drop n)).utf8ByteSize := by
    rw [← String.utf8ByteSize_append,← String.join_append,List.take_append_drop]
  have more : (String.join (gs.drop b)).utf8ByteSize ≤ (String.join (gs.drop a)).utf8ByteSize := by
    have : gs.drop a = (gs.drop a).take (b-a) ++ gs.drop b := by
      rw [show gs.drop b = (gs.drop a).drop (b-a) by rw [List.drop_drop]; congr 1; omega,List.take_append_drop]
    rw [this,String.join_append,String.utf8ByteSize_append]
    omega
  have := split a
  omega

private theorem remove_ok (b : TextBuffer lim) (first last : Nat) (h : first ≤ last) :
    ∃ next, replace b first last "" = .ok next := by
  refine replace_ok b first last "" ?_
  have le := cut_le b.clusters.toList first last h
  have all : String.join b.clusters.toList = b.text := by rw [b.segmented]; exact (Grapheme.partition _).1
  rw [all] at le
  have whole := b.bytes_le
  have left : b.slice 0 first = String.join (b.clusters.toList.take first) := by simp [slice]
  have right : b.slice last b.length = String.join (b.clusters.toList.drop last) := by
    simp only [slice,length,Array.toList_extract,List.extract_eq_take_drop]
    rw [List.take_of_length_le (by simp)]
  rw [left,right]
  simp only [String.utf8ByteSize_append,String.append_empty]
  omega

/-- A deletion never fails. -/
theorem delete_ok (b : TextBuffer lim) (e : Edit) (h : e = .deleteBackward ∨ e = .deleteForward) :
    ∃ next, b.apply e = .ok next := by
  have range : b.start ≤ b.stop := by simp only [start,stop]; omega
  rcases h with rfl | rfl <;> simp only [apply] <;> split
  · exact remove_ok b _ _ range
  · split
    · exact ⟨_,rfl⟩
    · exact remove_ok b _ _ (by omega)
  · exact remove_ok b _ _ range
  · split
    · exact ⟨_,rfl⟩
    · exact remove_ok b _ _ (by omega)

/-- A movement by one character, or to the end of the selection. The text does not matter. -/
theorem apply_cluster (b : TextBuffer lim) (dir : EditDirection) (extend : Bool) :
    b.apply (.move .cluster dir extend) =
      let pos := match dir with
        | .backward => if !extend && b.start != b.stop then b.start else b.caret - 1
        | .forward => if !extend && b.start != b.stop then b.stop else b.caret + 1
      .ok (b.select (if extend then b.anchor else pos) pos) := by
  cases dir <;> rfl

/-- What a command puts in the place of what: the clusters from the first number up to the second, and the
new text. `none` for a command that leaves the text, such as a deletion at the end. -/
def replaced (b : TextBuffer lim) : Edit → Option (Nat × Nat × String)
  | .insert s => some (b.start,b.stop,s)
  | .deleteBackward => if b.start != b.stop then some (b.start,b.stop,"")
      else if b.caret == 0 then none else some (b.caret-1,b.caret,"")
  | .deleteForward => if b.start != b.stop then some (b.start,b.stop,"")
      else if b.caret == b.length then none else some (b.caret,b.caret+1,"")
  | _ => none

-- The clusters up to a seam have the bytes up to it, and no cluster is empty.
private theorem boundary_split (l r : List String) (some_text : ∀ g ∈ l, g ≠ "") :
    boundaryAtOrAfter (l ++ r).toArray (String.join l).utf8ByteSize = l.length := by
  have stays (gs : List String) (bytes n offset : Nat) (h : offset ≤ bytes) :
      (gs.foldl (fun (state : Nat × Nat) g =>
        if state.1 < offset then (state.1 + g.utf8ByteSize,state.2 + 1) else state) (bytes,n)).2 = n := by
    induction gs with
    | nil => rfl
    | cons g gs ih => rw [List.foldl_cons]; simp only [show ¬ bytes < offset by omega,↓reduceIte]; exact ih
  have go (l : List String) (some_text : ∀ g ∈ l, g ≠ "") (bytes n : Nat) :
      ((l ++ r).foldl (fun (state : Nat × Nat) g =>
        if state.1 < bytes + (String.join l).utf8ByteSize then (state.1 + g.utf8ByteSize,state.2 + 1) else state)
        (bytes,n)).2 = n + l.length := by
    induction l generalizing bytes n with
    | nil => exact stays r _ _ _ (by simp)
    | cons g gs ih =>
      have pos : 0 < g.utf8ByteSize := by
        have := some_text g (by simp)
        rw [Nat.pos_iff_ne_zero]
        intro zero
        exact this (String.utf8ByteSize_eq_zero_iff.mp zero)
      have more := ih (fun x m => some_text x (by simp [m])) (bytes + g.utf8ByteSize) (n+1)
      rw [String.join_cons,String.utf8ByteSize_append,List.cons_append,List.foldl_cons]
      simp only [show bytes < bytes + (g.utf8ByteSize + (String.join gs).utf8ByteSize) by omega,↓reduceIte]
      rw [← Nat.add_assoc,more,List.length_cons]
      omega
  have := go l some_text 0 0
  simpa [boundaryAtOrAfter,List.foldl_toArray] using this

/-- Where a replacement leaves the caret, if the characters are cut at the end of the new text as they were
before: behind the new text, and nothing is selected. -/
theorem replaced_shape {b next : TextBuffer lim} {e : Edit} {first last : Nat} {s : String}
    (does : b.replaced e = some (first,last,s)) (ok : b.apply e = .ok next)
    (seam : (Grapheme.clusters (b.slice 0 first ++ s ++ b.slice last b.length)).toList =
      (Grapheme.clusters (b.slice 0 first ++ s)).toList ++ (Grapheme.clusters (b.slice last b.length)).toList) :
    next.text = b.slice 0 first ++ s ++ b.slice last b.length ∧
      next.caret = (Grapheme.clusters (b.slice 0 first ++ s)).size ∧ next.anchor = next.caret := by
  have is : replace b first last s = .ok next := by
    cases e <;> simp only [replaced,apply] at does ok
    · cases does; exact ok
    · split at does
      · rename_i h; simp only [h,↓reduceIte] at ok; cases does; exact ok
      · rename_i h
        split at does
        · cases does
        · rename_i h'; simp only [h,h'] at ok; cases does; exact ok
    · split at does
      · rename_i h; simp only [h,↓reduceIte] at ok; cases does; exact ok
      · rename_i h
        split at does
        · cases does
        · rename_i h'; simp only [h,h'] at ok; cases does; exact ok
    all_goals contradiction
  simp only [replace,bind,Except.bind,ofString] at is
  split at is <;> try contradiction
  split at is <;> try contradiction
  rename_i c built
  split at built <;> try contradiction
  cases built
  cases is
  refine ⟨rfl,?_,rfl⟩
  have parts := Grapheme.partition (b.slice 0 first ++ s)
  have at' := boundary_split (Grapheme.clusters (b.slice 0 first ++ s)).toList
    (Grapheme.clusters (b.slice last b.length)).toList (fun g m => parts.2 g (by simpa using m))
  rw [parts.1,← seam,String.utf8ByteSize_append] at at'
  simp only [Array.toArray_toList,Array.length_toList] at at'
  simp only [select]
  rw [at']
  apply Nat.min_eq_left
  have size := congrArg List.length seam
  simp only [List.length_append,Array.length_toList] at size
  show _ ≤ (Grapheme.clusters (b.slice 0 first ++ s ++ b.slice last b.length)).size
  omega

/-- **The text after a command**: the replacement that `replaced` names, and the same text without one. -/
theorem apply_text {b next : TextBuffer lim} {e : Edit} (ok : b.apply e = .ok next) :
    next.text = match b.replaced e with
      | some (first,last,s) => b.slice 0 first ++ s ++ b.slice last b.length
      | none => b.text := by
  have put {first last : Nat} {s : String} (is : replace b first last s = .ok next) :
      next.text = b.slice 0 first ++ s ++ b.slice last b.length := by
    simp only [replace,bind,Except.bind,ofString] at is
    split at is <;> try contradiction
    split at is <;> try contradiction
    rename_i c built
    split at built <;> try contradiction
    cases built
    cases is
    rfl
  cases e <;> simp only [replaced,apply] at ok ⊢
  · exact put ok
  · split at ok
    · rename_i h; simp only [h,↓reduceIte]; exact put ok
    · rename_i h
      split at ok
      · rename_i h'; simp only [h,h',↓reduceIte]; cases ok; rfl
      · rename_i h'; simp only [h,h']; exact put ok
  · split at ok
    · rename_i h; simp only [h,↓reduceIte]; exact put ok
    · rename_i h
      split at ok
      · rename_i h'; simp only [h,h',↓reduceIte]; cases ok; rfl
      · rename_i h'; simp only [h,h']; exact put ok
  all_goals cases ok; rfl

/-- T-3. Every successful command produces a valid buffer. -/
theorem apply_valid {b next : TextBuffer lim} {e : Edit} (_h : b.apply e = .ok next) :
    next.Valid := next.valid

end TextBuffer
end LeanGtk
