import LeanGtk.Text.Edit

/-!
# Persistent piece table (Plan.md §4.4 T-3, §8.4 P-2)

The table stores immutable array slices in reverse document order. Typing at the
end prepends a descriptor. A middle edit scans descriptors from the right,
shares the untouched prefix and splits only the two boundary pieces. Certified
ASCII singletons have one byte and one cluster each. Contextual text uses the
whole-buffer rules, including the boundary after a newly joined cluster.
-/

namespace LeanGtk.Rope

/-- A nonempty range of an immutable source array. -/
structure Piece where
  source : Array Char
  first : Nat
  count : Nat
  pos : 0 < count
  fits : first + count ≤ source.size

/-- Characters denoted by a descriptor. Editing does not evaluate this function. -/
def Piece.chars (p : Piece) : List Char :=
  (p.source.extract p.first (p.first + p.count)).toList

private theorem chars_eq (p : Piece) :
    p.chars = (p.source.toList.drop p.first).take p.count := by
  simp [Piece.chars,List.extract]

private theorem piece_length (p : Piece) : p.chars.length = p.count := by
  have := p.fits
  simp [chars_eq]
  omega

private def front (ps : List Piece) := ps.flatMap Piece.chars

/-- Logical order of a reversed descriptor list. -/
def contents (ps : List Piece) : List Char := front ps.reverse

private theorem contents_cons (p : Piece) (ps : List Piece) :
    contents (p :: ps) = contents ps ++ p.chars := by simp [contents,front]

private def cut (ps : List Piece) (n : Nat) (acc : List Piece) : List Piece × List Piece :=
  if hn : n = 0 then (ps,acc) else
  match ps with
  | [] => ([],acc)
  | p :: rest =>
    if h : n < p.count then
      let left : Piece := ⟨p.source,p.first,p.count - n,by omega,by have := p.fits; omega⟩
      let right : Piece :=
        ⟨p.source,p.first + (p.count - n),n,by omega,by have := p.fits; omega⟩
      (left :: rest,right :: acc)
    else cut rest (n - p.count) (p :: acc)

private theorem cut_eq (ps : List Piece) (n : Nat) (acc : List Piece)
    (h : n ≤ (contents ps).length) :
    let i := (contents ps).length - n
    contents (cut ps n acc).1 = (contents ps).take i ∧
    front (cut ps n acc).2 = (contents ps).drop i ++ front acc := by
  induction ps generalizing n acc with
  | nil =>
    have : n = 0 := by simpa [contents,front] using h
    simp [this,cut,contents,front]
  | cons p ps ih =>
    by_cases hn : n = 0
    · simp [cut,hn]
    simp only [contents_cons,List.length_append,piece_length] at h ⊢
    rw [cut, dite_eq_right hn]
    by_cases hn' : n < p.count
    · have add : (contents ps).length + p.count - n =
          (contents ps).length + (p.count - n) := by omega
      simp only [hn',↓reduceDIte,contents_cons,add,List.take_append,List.drop_append,
        Nat.add_sub_cancel_left,List.take_of_length_le (Nat.le_add_right ..),
        List.drop_of_length_le (Nat.le_add_right ..),List.nil_append]
      simp [front,chars_eq,List.take_take,List.drop_take,List.drop_drop,
        Nat.sub_sub_self (Nat.le_of_lt hn')]
    · have le : n - p.count ≤ (contents ps).length := by omega
      have add : (contents ps).length + p.count - n =
          (contents ps).length - (n - p.count) := by omega
      have sub : (contents ps).length - (n - p.count) - (contents ps).length = 0 := by omega
      simp only [hn',↓reduceDIte,add,List.take_append,List.drop_append,sub,
        List.take_zero,List.drop_zero,List.append_nil]
      simpa [front] using ih _ (p :: acc) le

private def insertPiece (cs : List Char) (ps : List Piece) : List Piece :=
  if h : 0 < cs.length then ⟨cs.toArray,0,cs.length,h,by simp⟩ :: ps else ps

private theorem insertPiece_eq (cs : List Char) (ps : List Piece) :
    contents (insertPiece cs ps) = contents ps ++ cs := by
  unfold insertPiece
  split
  · simp [contents_cons,chars_eq]
  · rename_i h
    have : cs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this]

private def splice (ps : List Piece) (size first last : Nat) (cs : List Char) : List Piece :=
  let (rest,right) := cut ps (size - last) []
  let left := (cut rest (last - first) []).1
  right.reverseAux (insertPiece cs left)

private theorem splice_eq (ps : List Piece) (size first last : Nat) (cs : List Char)
    (hs : (contents ps).length = size) (hl : first ≤ last) (hr : last ≤ size) :
    contents (splice ps size first last cs) =
      (contents ps).take first ++ cs ++ (contents ps).drop last := by
  obtain ⟨rest,right⟩ := cut_eq ps (size - last) [] (by omega)
  rw [hs,Nat.sub_sub_self hr] at rest right
  have len : (contents (cut ps (size - last) []).1).length = last := by
    rw [rest,List.length_take,hs,Nat.min_eq_left hr]
  have left := (cut_eq (cut ps (size - last) []).1 (last - first) [] (by omega)).1
  rw [len,Nat.sub_sub_self hl,rest,List.take_take,Nat.min_eq_left hl] at left
  have rev (xs ys : List Piece) : contents (xs.reverseAux ys) = contents ys ++ front xs := by
    simp [contents,front,List.reverseAux_eq]
  simp only [splice,rev,insertPiece_eq,left,right,show front [] = [] from rfl,List.append_nil]

/-- Every descriptor stands for at least one character, so there are never more of them than characters. -/
theorem pieces_length (ps : List Piece) : ps.length ≤ (contents ps).length := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    rw [contents_cons,List.length_append,piece_length,List.length_cons]
    have := p.pos
    omega

/-- Each character is a certified one-byte singleton that can be juxtaposed
with every other character in this class. CR is deliberately excluded. -/
def Simple (cs : List Char) : Prop := ∀ c ∈ cs, (Grapheme.Fast.singleton? c).isSome = true

private theorem simple_char {c : Char} (h : (Grapheme.Fast.singleton? c).isSome = true) :
    c.utf8Size = 1 ∧ Grapheme.Fast.simple c.toNat = true := by
  rw [Grapheme.Fast.singleton_eq] at h
  split at h
  · rename_i hc
    exact ⟨Char.utf8Size_eq_one_iff.mpr (by exact Nat.le_of_lt_succ hc.1),hc.2⟩
  · contradiction

private theorem bytes {cs : List Char} (h : Simple cs) :
    (String.ofList cs).utf8ByteSize = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [String.ofList_cons,String.utf8ByteSize_append,String.utf8ByteSize_singleton,
      (simple_char (h c List.mem_cons_self)).1, ih (fun x hx => h x (List.mem_cons_of_mem c hx))]
    simp [Nat.add_comm]

private theorem singleton_eq {cs : List Char} (h : Simple cs) :
    (Grapheme.clusters (String.ofList cs)).toList = cs.map String.singleton := by
  rw [Grapheme.clusters_singletons,String.toList_ofList]
  intro c hc
  rw [String.toList_ofList] at hc
  simpa [Grapheme.Fast.simple,or_assoc] using (simple_char (h c hc)).2

variable {lim : Limits}

/-- A shared piece table with certified lengths, character class and endpoints. -/
structure Table (lim : Limits) where
  pieces : List Piece
  size : Nat
  anchor : Nat
  caret : Nat
  count : (contents pieces).length = size
  simple : Simple (contents pieces)
  fits : size ≤ lim.paragraphBytes
  anchor_le : anchor ≤ size
  caret_le : caret ≤ size

/-- Materialise the reference buffer, with no need to run segmentation. -/
def Table.abs (t : Table lim) : TextBuffer lim :=
  ⟨String.ofList (contents t.pieces), ((contents t.pieces).map String.singleton).toArray,
    t.anchor,t.caret,by rw [bytes t.simple,t.count]; exact t.fits,
    by apply Array.ext'; simp [singleton_eq t.simple],
    by simpa [t.count] using t.anchor_le,by simpa [t.count] using t.caret_le⟩

private theorem buffer_eq {a b : TextBuffer lim} (ht : a.text = b.text)
    (ha : a.anchor = b.anchor) (hc : a.caret = b.caret) : a = b := by
  have hg := a.segmented.trans ((congrArg Grapheme.clusters ht).trans b.segmented.symm)
  cases a; cases b
  simp only at ht ha hc hg
  subst_vars
  rfl

/-- The cached scalar count is also the reference cluster count. -/
theorem length_eq (t : Table lim) : t.abs.length = t.size := by
  simp [TextBuffer.length,Table.abs,t.count]

/-- One-byte sources make the same count valid for the paragraph limit. -/
theorem size_eq (t : Table lim) : t.abs.text.utf8ByteSize = t.size :=
  (bytes t.simple).trans t.count

private theorem string_bytes {s : String} (h : Simple s.toList) : s.utf8ByteSize = s.toList.length :=
  by simpa using bytes h

private theorem simple_length (b : TextBuffer lim) (h : Simple b.text.toList) :
    b.clusters.size = b.text.toList.length := by
  rw [b.segmented,← Array.length_toList]
  have eq := singleton_eq h
  rw [String.ofList_toList] at eq
  simp [eq]

/-- The contextual case retains the fully segmented buffer until the text
qualifies for the direct piece operations again. -/
inductive Buffer (lim : Limits) where
  | table (t : Table lim)
  | contextual (b : TextBuffer lim)

/-- Abstraction to the reference state, including both selection endpoints. -/
def Buffer.abs : Buffer lim → TextBuffer lim
  | .table t => t.abs
  | .contextual b => b

private def eligible (cs : List Char) := cs.all fun c => (Grapheme.Fast.singleton? c).isSome

private theorem eligible_eq {cs : List Char} (h : eligible cs) : Simple cs := List.all_eq_true.mp h

/-- Import any valid reference buffer, keeping a single shared source for a
nonempty simple document. -/
def ofBuffer (b : TextBuffer lim) : Buffer lim :=
  if h : eligible b.text.toList then
    let ok := eligible_eq h
    .table ⟨insertPiece b.text.toList [],b.clusters.size,b.anchor,b.caret,
      by rw [insertPiece_eq,simple_length b ok]; rfl,
      by rw [insertPiece_eq]; exact ok,
      by rw [simple_length b ok,← string_bytes ok]; exact b.bytes_le,b.anchor_le,b.caret_le⟩
  else .contextual b

/-- Conversion preserves the exact original snapshot. -/
theorem ofBuffer_eq (b : TextBuffer lim) : (ofBuffer b).abs = b := by
  unfold ofBuffer
  split
  · refine buffer_eq ?_ rfl rfl
    simp [Buffer.abs,Table.abs,insertPiece_eq,show contents [] = [] from rfl]
  · rfl

private theorem fallback_eq (r : Result (TextBuffer lim)) :
    (r.map ofBuffer).map Buffer.abs = r := by
  cases r <;> simp [Except.map,ofBuffer_eq]

private def makeTable (t : Table lim) (first last : Nat) (cs : List Char)
    (hl : first ≤ last) (hr : last ≤ t.size) (ok : Simple cs)
    (fits : first + cs.length + (t.size - last) ≤ lim.paragraphBytes) : Table lim :=
  let ps := splice t.pieces t.size first last cs
  have eq := splice_eq t.pieces t.size first last cs t.count hl hr
  ⟨ps,first + cs.length + (t.size - last),first + cs.length,first + cs.length,
    by simp [ps,eq,t.count,Nat.add_assoc,Nat.min_eq_left (Nat.le_trans hl hr)],
    by
      rw [show contents ps = _ from eq]
      intro c hc
      simp only [List.mem_append] at hc
      rcases hc with (hc|hc)|hc
      · exact t.simple c (List.mem_of_mem_take hc)
      · exact ok c hc
      · exact t.simple c (List.mem_of_mem_drop hc),
    fits, Nat.le_add_right .., Nat.le_add_right ..⟩

private def advance (offset : Nat) (state : Nat × Nat) (g : String) :=
  if state.1 < offset then (state.1 + g.utf8ByteSize, state.2 + 1) else state

-- Definitionally the replacement operation in TextBuffer.apply. The public
-- simulation checks this correspondence for every command using replacement.
private def reference (b : TextBuffer lim) (first last : Nat) (s : String) :
    Result (TextBuffer lim) := do
  let left := b.slice 0 first
  let right := b.slice last b.length
  let offset := left.utf8ByteSize + s.utf8ByteSize
  lim.check .paragraphBytes (offset + right.utf8ByteSize)
  let next ← TextBuffer.ofString lim (left ++ s ++ right)
  let pos := (next.clusters.foldl (advance offset) (0,0)).2
  return next.select pos pos

private def replace (t : Table lim) (first last : Nat) (s : String)
    (hl : first ≤ last) (hr : last ≤ t.size) : Result (Buffer lim) :=
  let total := first + s.utf8ByteSize + (t.size - last)
  if fits : total ≤ lim.paragraphBytes then
    if h : eligible s.toList then
      let ok := eligible_eq h
      .ok (.table (makeTable t first last s.toList hl hr ok (by rw [← string_bytes ok]; exact fits)))
    else (reference t.abs first last s).map ofBuffer
  else .error (.limitExceeded .paragraphBytes total lim.paragraphBytes)

private theorem join_singletons (cs : List Char) :
    String.join (cs.map String.singleton) = String.ofList cs := by
  induction cs <;> simp_all [String.join_nil,String.join_cons,String.ofList_cons]

private theorem slice_eq (t : Table lim) (first last : Nat) :
    t.abs.slice first last =
      String.ofList (((contents t.pieces).drop first).take (last - first)) := by
  simp [TextBuffer.slice,Table.abs,List.extract,← List.map_drop,← List.map_take,join_singletons]

private theorem slices (t : Table lim) (first last : Nat) (hl : first ≤ last)
    (hr : last ≤ t.size) :
    (t.abs.slice 0 first).utf8ByteSize = first ∧
    (t.abs.slice last t.abs.length).utf8ByteSize = t.size - last := by
  rw [slice_eq,slice_eq,length_eq,List.drop_zero,Nat.sub_zero]
  rw [bytes (fun c hc => t.simple c (List.mem_of_mem_take hc)),
    bytes (fun c hc => t.simple c (List.mem_of_mem_drop (List.mem_of_mem_take hc)))]
  simp [t.count,Nat.min_eq_left (Nat.le_trans hl hr)]

private theorem boundary (cs : List Char) (ok : Simple cs) (i off : Nat)
    (h : i ≤ off) (bound : off ≤ i + cs.length) :
    ((cs.map String.singleton).foldl (advance off) (i,i)).2 = off := by
  induction cs generalizing i with
  | nil => simp at bound; exact Nat.le_antisymm h bound
  | cons c cs ih =>
    rw [List.map_cons,List.foldl_cons,advance,String.utf8ByteSize_singleton,
      (simple_char (ok c List.mem_cons_self)).1]
    have rest : Simple cs := fun x hx => ok _ (List.mem_cons_of_mem c hx)
    rw [List.length_cons] at bound
    split <;> apply ih rest <;> omega

private theorem reference_ok (b : TextBuffer lim) (first last : Nat) (s : String) (t : Table lim)
    (txt : String.ofList (contents t.pieces) = b.slice 0 first ++ s ++ b.slice last b.length)
    (ha : t.anchor = (b.slice 0 first).utf8ByteSize + s.utf8ByteSize)
    (hc : t.caret = t.anchor) : reference b first last s = .ok t.abs := by
  have fit := t.abs.bytes_le
  change (String.ofList (contents t.pieces)).utf8ByteSize ≤ _ at fit
  have sum := fit
  rw [txt,String.utf8ByteSize_append,String.utf8ByteSize_append] at sum
  have check := (Limits.check_eq_ok_iff lim .paragraphBytes _).mpr sum
  unfold reference
  simp only [check]
  simp only [Except.bind,Bind.bind,← txt,TextBuffer.ofString,fit,↓reduceDIte,
    Pure.pure,Except.pure,← ha]
  have pos : ((Grapheme.clusters (String.ofList (contents t.pieces))).foldl
      (advance t.anchor) (0,0)).2 = t.anchor := by
    rw [← Array.foldl_toList,singleton_eq t.simple]
    exact boundary _ t.simple _ _ (Nat.zero_le _) (by rw [t.count,Nat.zero_add]; exact t.anchor_le)
  rw [pos]
  apply congrArg Except.ok
  have len : (Grapheme.clusters (String.ofList (contents t.pieces))).size = t.size := by
    rw [← Array.length_toList,singleton_eq t.simple,List.length_map,t.count]
  refine buffer_eq rfl ?_ ?_
  · simp [TextBuffer.select,TextBuffer.length,len,Nat.min_eq_left t.anchor_le,Table.abs]
  · simp [TextBuffer.select,TextBuffer.length,len,Nat.min_eq_left t.anchor_le,Table.abs,hc]

private theorem replace_eq (t : Table lim) (first last : Nat) (s : String)
    (hl : first ≤ last) (hr : last ≤ t.size) :
    (replace t first last s hl hr).map Buffer.abs = reference t.abs first last s := by
  obtain ⟨left,right⟩ := slices t first last hl hr
  unfold replace
  dsimp only
  split
  · split
    · rename_i ok
      symm
      apply reference_ok
      · rw [slice_eq,slice_eq,length_eq,List.drop_zero,Nat.sub_zero]
        have len : ((contents t.pieces).drop last).length = t.size - last := by simp [t.count]
        rw [List.take_of_length_le (Nat.le_of_eq len)]
        simp [makeTable,splice_eq _ _ _ _ _ t.count hl hr,String.ofList_append,String.append_assoc]
      · simp only [makeTable,left,string_bytes (eligible_eq ok)]
      · rfl
    · exact fallback_eq _
  · rename_i over
    simp [reference,left,right,Limits.check,Limits.get,
      over,Bind.bind,Except.bind,Except.map]

private def select (t : Table lim) (a c : Nat) : Table lim :=
  { t with
    anchor := min a t.size, caret := min c t.size
    anchor_le := Nat.min_le_right .., caret_le := Nat.min_le_right .. }

private theorem select_eq (t : Table lim) (a c : Nat) :
    (select t a c).abs = t.abs.select a c := by
  refine buffer_eq rfl ?_ ?_ <;> simp [TextBuffer.select,Table.abs,select,
    TextBuffer.length,t.count]

private def tableEdit (t : Table lim) (e : Edit) : Result (Buffer lim) :=
  let first := min t.anchor t.caret
  let last := max t.anchor t.caret
  have hl : first ≤ last := by unfold first last; omega
  have hr : last ≤ t.size := Nat.max_le.mpr ⟨t.anchor_le,t.caret_le⟩
  match e with
  | .insert s => replace t first last s hl hr
  | .deleteBackward =>
    if first != last then replace t first last "" hl hr
    else if t.caret == 0 then .ok (.table t)
    else replace t (t.caret - 1) t.caret "" (Nat.sub_le ..) t.caret_le
  | .deleteForward =>
    if first != last then replace t first last "" hl hr
    else if h : t.caret == t.size then .ok (.table t)
    else replace t t.caret (t.caret + 1) "" (Nat.le_succ _)
      (by have := t.caret_le; simp at h; omega)
  | .select a c => .ok (.table (select t a c))
  | .selectAll => .ok (.table (select t 0 t.size))
  | .move .cluster d extend =>
    let pos := match d with
      | .backward => if !extend && first != last then first else t.caret - 1
      | .forward => if !extend && first != last then last else t.caret + 1
    .ok (.table (select t (if extend then t.anchor else pos) pos))
  | .move _ _ _ => (t.abs.apply e).map ofBuffer

private theorem tableEdit_eq (t : Table lim) (e : Edit) :
    (tableEdit t e).map Buffer.abs = t.abs.apply e := by
  have a : t.abs.start = min t.anchor t.caret := rfl
  have b : t.abs.stop = max t.anchor t.caret := rfl
  have c : t.abs.caret = t.caret := rfl
  cases e with
  | insert => exact replace_eq ..
  | deleteBackward | deleteForward =>
    simp only [tableEdit,TextBuffer.apply,a,b,c,length_eq]
    split
    · exact replace_eq ..
    · split
      · rfl
      · exact replace_eq ..
  | select =>
    simp only [tableEdit,TextBuffer.apply,Buffer.abs,Except.map,select_eq]
  | selectAll =>
    simp only [tableEdit,TextBuffer.apply,Buffer.abs,Except.map,select_eq,length_eq]
  | move u d e =>
    cases u with
    | word | line => simp only [tableEdit,fallback_eq]
    | cluster =>
      cases d <;> simp only [tableEdit,Except.map,Buffer.abs,select_eq] <;> rfl

/-- Execute every logical editor command. Simple replacements update only
descriptors and the inserted characters. Word and line movement consult the
reference rules. Contextual segmentation checks the entire resulting string. -/
def Buffer.apply (r : Buffer lim) (e : Edit) : Result (Buffer lim) :=
  match r with
  | .table t => tableEdit t e
  | .contextual b => (b.apply e).map ofBuffer

/-- Simulation includes exact errors, text, segmentation and both endpoints. -/
theorem apply_eq (r : Buffer lim) (e : Edit) :
    (r.apply e).map Buffer.abs = r.abs.apply e := by
  cases r with
  | contextual => exact fallback_eq _
  | table => exact tableEdit_eq ..

/-- Start at the last boundary and reject oversized input before classification. -/
def ofString (lim : Limits) (s : String) : Result (Buffer lim) :=
  (TextBuffer.ofString lim s).map ofBuffer

/-- A successful import starts at the reference selection. Rejection is identical. -/
theorem ofString_eq (lim : Limits) (s : String) :
    (ofString lim s).map Buffer.abs = TextBuffer.ofString lim s := fallback_eq _

/-- Reclaim backing arrays kept alive by small slices when no older snapshot
is retained. This explicitly trades a linear rebuild for one contiguous source. -/
def Buffer.compact (r : Buffer lim) : Buffer lim := ofBuffer r.abs

/-- Apply commands without materialising a string between simple edits. -/
def Buffer.applyAll (r : Buffer lim) (edits : List Edit) : Result (Buffer lim) :=
  edits.foldlM Buffer.apply r

/-- First failure or complete result of any finite edit history. -/
theorem applyAll_eq (r : Buffer lim) (edits : List Edit) :
    (r.applyAll edits).map Buffer.abs = edits.foldlM TextBuffer.apply r.abs := by
  unfold Buffer.applyAll
  induction edits generalizing r with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldlM_cons,List.foldlM_cons,← apply_eq]
    cases r.apply e with
    | error => rfl
    | ok next => exact ih next

end LeanGtk.Rope
