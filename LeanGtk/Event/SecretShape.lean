import LeanGtk.Event.SecretInput
import LeanGtk.Tree.Field

/-! # What everybody may see of the text of a secret (Plan.md §4.9 X-6, review/PLAN.md §4b)

Two passwords look the same if they have the same `Shape`: the number of characters and the two ends of the
selection. This is what the bullets, the selection and the caret show. `TextInput.Outline` is the same for a
whole editor, with every step of its undo history.

Two operations say what a new text does to a shape, and both ask the reference editor (`TextBuffer.apply`):

* `Shape.insert`: after an insertion, or `none` if a field for a secret refuses the result.
* `Shape.delete`: after a deletion.

They are what an observer learns from an edit, namely **the number of characters after it**. It does not
follow from the lengths: an accent joins the letter before it, and two letters of a flag that become
neighbours are one character. Everything else that an editor does follows from the outline alone, and the
functions `Outline.record`, `Outline.undo` and `Outline.redo` say how. No running code uses this module.

`Plain` texts are those where every character stands for itself, as in printable ASCII. For them the shapes
after an edit follow from the shapes before and the length of the new text (`insert_plain`, `delete_plain`).
-/

namespace LeanGtk

variable {lim : Limits}

/-- The number of characters and the ends of the selection, all counted in characters. -/
structure Shape where
  count : Nat
  anchor : Nat
  caret : Nat
  deriving DecidableEq, Repr

namespace Shape

/-- The shape of this text with its selection. -/
def of (b : TextBuffer lim) : Shape := ⟨b.length,b.anchor,b.caret⟩

/-- The shape after this text is put in the place of the selection. It is `none` if the result does not fit
into a field for a secret. -/
def insert (b : TextBuffer lim) (text : String) : Option Shape :=
  match b.apply (.insert text) with
  | .ok next => if TextInput.short lim next.clusters then some (of next) else none
  | .error _ => none

/-- The shape after this deletion. -/
def delete (b : TextBuffer lim) (command : Edit) : Option Shape := (b.apply command).toOption.map of

/-- Other ends of the selection, at most the end of the text. -/
def select (s : Shape) (anchor caret : Nat) : Shape := ⟨s.count,min anchor s.count,min caret s.count⟩

/-- A selection shows as one. -/
theorem of_select (b : TextBuffer lim) (anchor caret : Nat) :
    of (b.select anchor caret) = (of b).select anchor caret := rfl

end Shape

/-- What everybody may see of an editor for a secret: the shapes of the text and of every step of its undo
history, the number of steps that were too old to keep, and whether there is unfinished text. -/
structure TextInput.Outline where
  current : Shape
  past : List Shape
  future : List Shape
  evictions : Nat
  composing : Bool
  deriving DecidableEq, Repr

namespace TextInput

/-- The outline of this editor. -/
def outline (s : TextInput lim) : Outline :=
  ⟨.of s.history.current,s.history.past.map .of,s.history.future.map .of,s.history.evictions,s.composition.isSome⟩

namespace Outline

/-- A new step (`EditHistory.record`). -/
def record (lim : Limits) (o : Outline) (next : Shape) : Outline :=
  if 0 < lim.undo then
    ⟨next,o.current :: o.past.take (lim.undo-1),[],
      if o.past.length == lim.undo then o.evictions+1 else o.evictions,false⟩
  else ⟨next,[],[],o.evictions+1,false⟩

/-- One step back (`EditHistory.undo`). -/
def undo (o : Outline) : Outline :=
  match o.past with
  | prev :: rest => ⟨prev,rest,o.current :: o.future,o.evictions,false⟩
  | [] => {o with composing := false}

/-- One step forward (`EditHistory.redo`). -/
def redo (o : Outline) : Outline :=
  match o.future with
  | next :: rest => ⟨next,o.current :: o.past,rest,o.evictions,false⟩
  | [] => {o with composing := false}

end Outline

/-- Two editors of a secret with one outline. -/
structure Alike (s t : TextInput lim) : Prop where
  left : s.secret = true
  right : t.secret = true
  outline : s.outline = t.outline

/-- Two results of an act: the same error, or two editors with one outline. -/
def Agree : Result (TextInput lim) → Result (TextInput lim) → Prop
  | .ok s,.ok t => Alike s t
  | .error e,.error f => e = f
  | _,_ => False

theorem outline_record (s : TextInput lim) (b : TextBuffer lim) (secret : Bool) :
    outline {history := s.history.record b,secret} = s.outline.record lim (.of b) := by
  unfold outline EditHistory.record Outline.record
  dsimp only
  split
  · simp only [List.map_cons,List.map_take,List.map_nil,List.length_map,Option.isSome_none]
  · rfl

theorem outline_undo (s : TextInput lim) (secret : Bool) :
    outline {history := s.history.undo,secret} = s.outline.undo := by
  obtain ⟨⟨now,past,future,dropped,bound⟩,composition,hidden⟩ := s
  cases past <;> rfl

theorem outline_redo (s : TextInput lim) (secret : Bool) :
    outline {history := s.history.redo,secret} = s.outline.redo := by
  obtain ⟨⟨now,past,future,dropped,bound⟩,composition,hidden⟩ := s
  cases future <;> rfl

variable {s t : TextInput lim}

theorem Alike.refl (hidden : s.secret = true) : Alike s s := ⟨hidden,hidden,rfl⟩

/-- Alike editors have equal numbers of characters and equal selections. -/
theorem Alike.shape (same : Alike s t) : Shape.of s.buffer = Shape.of t.buffer := congrArg Outline.current same.outline

theorem Alike.composing (same : Alike s t) : s.composition.isSome = t.composition.isSome :=
  congrArg Outline.composing same.outline

private theorem guarded_same (same : Alike s t) (act : Act) {x y : TextInput lim} (now : Alike x y)
    (fit : (act == .insert || act == .compose) = true → x.fits = y.fits) :
    Agree (s.guarded act (.ok x)) (t.guarded act (.ok y)) := by
  simp only [guarded,same.left,same.right,↓reduceIte]
  cases kind : act == .insert || act == .compose with
  | false => simpa [Agree] using now
  | true =>
    rw [fit kind]
    cases y.fits <;> simp [Agree,now]

/-- An edit of both that gives equal shapes gives alike editors. -/
private theorem edited (same : Alike s t) (act : Act) {c d : Edit} {x y : TextBuffer lim}
    (left : s.buffer.apply c = .ok x) (right : t.buffer.apply d = .ok y) (shape : Shape.of x = Shape.of y)
    (fit : (act == .insert || act == .compose) = true → short lim x.clusters = short lim y.clusters) :
    Agree (s.guarded act (s.edit c)) (t.guarded act (t.edit d)) := by
  have done {u : TextInput lim} {e : Edit} {b : TextBuffer lim} (ok : u.buffer.apply e = .ok b) :
      u.edit e = .ok {history := u.history.record b,secret := u.secret} := by
    unfold edit EditHistory.apply
    rw [show u.history.current.apply e = .ok b from ok]
    rfl
  have now (h : EditHistory lim) (b : TextBuffer lim) : (h.record b).current = b := by
    unfold EditHistory.record; split <;> rfl
  rw [done left,done right]
  refine guarded_same same act ⟨same.left,same.right,?_⟩ fun kind => ?_
  · rw [outline_record,outline_record,shape,same.outline]
  · simp only [fits,buffer,now]
    exact fit kind

/-- **An insertion.** If both texts give the same shape, both editors refuse with the same error or both
take the text and stay alike. -/
theorem Alike.insert (same : Alike s t) (a b : String)
    (shape : Shape.insert s.buffer a = Shape.insert t.buffer b) :
    Agree (s.guarded .insert (s.step (.commit a))) (t.guarded .insert (t.step (.commit b))) := by
  -- What an editor gives for a text that has no shape.
  have none_error {u : TextInput lim} {c : String} (hidden : u.secret = true)
      (no : Shape.insert u.buffer c = none) : u.guarded .insert (u.step (.commit c)) = .error .secretRefused := by
    cases result : u.guarded .insert (u.step (.commit c)) with
    | error e => rw [u.guarded_error _ _ e hidden result]
    | ok next =>
      have plain := u.guarded_ok next _ _ result
      have done := commit_ok plain
      rw [plain] at result
      have fit : next.fits = true := by
        cases h : next.fits with
        | true => rfl
        | false => simp [guarded,hidden,h] at result
      unfold fits at fit
      rw [done.1] at fit
      simp only [Shape.insert,done.2.1] at no
      dsimp only at fit
      rw [fit] at no
      cases no
  cases left : Shape.insert s.buffer a with
  | none => rw [none_error same.left left,none_error same.right (shape ▸ left)]; rfl
  | some x =>
    have right := shape ▸ left
    unfold Shape.insert at left right
    split at left <;> try contradiction
    split at left <;> try contradiction
    split at right <;> try contradiction
    split at right <;> try contradiction
    rename_i b1 ok1 fit1 _ b2 ok2 fit2
    exact edited same .insert ok1 ok2 (Option.some.inj (left.trans right.symm)) fun _ => fit1.trans fit2.symm

/-- **A deletion.** If it gives the same shape in both, the editors stay alike. It is never refused. -/
theorem Alike.delete (same : Alike s t) (command : Edit)
    (deletes : command = .deleteBackward ∨ command = .deleteForward)
    (shape : Shape.delete s.buffer command = Shape.delete t.buffer command) :
    Agree (s.guarded .rewrite (s.edit command)) (t.guarded .rewrite (t.edit command)) := by
  obtain ⟨x,left⟩ := s.buffer.delete_ok command deletes
  obtain ⟨y,right⟩ := t.buffer.delete_ok command deletes
  simp only [Shape.delete,left,right,Except.toOption,Option.map_some,Option.some.injEq] at shape
  exact edited same .rewrite left right shape (by simp)

/-- **The caret and the selection.** Nothing has to be assumed: every movement but the one between words or
lines depends on the shape alone. -/
theorem Alike.select (same : Alike s t) (anchor caret : Nat) :
    Agree (s.guarded .move (s.edit (.select anchor caret))) (t.guarded .move (t.edit (.select anchor caret))) :=
  edited same .move rfl rfl (by rw [Shape.of_select,Shape.of_select,same.shape]) (by simp)

theorem Alike.selectAll (same : Alike s t) :
    Agree (s.guarded .move (s.edit .selectAll)) (t.guarded .move (t.edit .selectAll)) := by
  have count : s.buffer.length = t.buffer.length := congrArg Shape.count same.shape
  exact edited same .move rfl rfl (by rw [Shape.of_select,Shape.of_select,same.shape,count]) (by simp)

theorem Alike.move (same : Alike s t) (direction : EditDirection) (extend : Bool) :
    Agree (s.guarded .move (s.edit (.move .cluster direction extend)))
      (t.guarded .move (t.edit (.move .cluster direction extend))) := by
  have caret : s.buffer.caret = t.buffer.caret := congrArg Shape.caret same.shape
  have anchor : s.buffer.anchor = t.buffer.anchor := congrArg Shape.anchor same.shape
  refine edited same .move (s.buffer.apply_cluster ..) (t.buffer.apply_cluster ..) ?_ (by simp)
  rw [Shape.of_select,Shape.of_select,same.shape]
  simp only [TextBuffer.start,TextBuffer.stop,caret,anchor]
  cases direction <;> rfl

/-- **Undo and redo.** The histories correspond step by step, so nothing has to be assumed. -/
theorem Alike.undo (same : Alike s t) :
    Agree (s.guarded .rewrite (.ok {secret := s.secret,history := s.history.undo}))
      (t.guarded .rewrite (.ok {secret := t.secret,history := t.history.undo})) :=
  guarded_same same _ ⟨same.left,same.right,by rw [outline_undo,outline_undo,same.outline]⟩ (by simp)

theorem Alike.redo (same : Alike s t) :
    Agree (s.guarded .rewrite (.ok {secret := s.secret,history := s.history.redo}))
      (t.guarded .rewrite (.ok {secret := t.secret,history := t.history.redo})) :=
  guarded_same same _ ⟨same.left,same.right,by rw [outline_redo,outline_redo,same.outline]⟩ (by simp)

/-- **The end of a composition.** -/
theorem Alike.cancel (same : Alike s t) : Alike s.cancel t.cancel :=
  ⟨same.left,same.right,by
    have := same.outline
    simp only [TextInput.outline,Outline.mk.injEq,TextInput.cancel] at this ⊢
    exact ⟨this.1,this.2.1,this.2.2.1,this.2.2.2.1,trivial⟩⟩

/-- Whether a field for a secret takes this unfinished text. -/
def takes (lim : Limits) (text : String) : Bool :=
  decide (text.utf8ByteSize ≤ lim.paragraphBytes) && short lim (Grapheme.clusters text)

/-- **Unfinished text.** Nothing of it shows but whether it was taken. -/
theorem Alike.preedit (same : Alike s t) (a b : String) (i j : Nat) (taken : takes lim a = takes lim b) :
    Agree (s.guarded .compose (s.step (.preedit a i))) (t.guarded .compose (t.step (.preedit b j))) := by
  have gives (u : TextInput lim) (hidden : u.secret = true) (text : String) (n : Nat) :
      if takes lim text then ∃ p, u.guarded .compose (u.step (.preedit text n)) = .ok {u with composition := some p}
      else u.guarded .compose (u.step (.preedit text n)) = .error .secretRefused := by
    unfold takes step
    by_cases bytes : text.utf8ByteSize ≤ lim.paragraphBytes
    · cases fit : short lim (Grapheme.clusters text) <;> simp [guarded,hidden,bytes,fits,fit]
    · simp [guarded,hidden,bytes]
  have left := gives s same.left a i
  have right := gives t same.right b j
  rw [taken] at left
  split at left
  · rename_i yes
    rw [ite_eq_left yes] at right
    obtain ⟨p,left⟩ := left
    obtain ⟨q,right⟩ := right
    rw [left,right]
    refine ⟨same.left,same.right,?_⟩
    have := same.outline
    simp only [TextInput.outline,Outline.mk.injEq] at this ⊢
    exact ⟨this.1,this.2.1,this.2.2.1,this.2.2.2.1,rfl⟩
  · rename_i no
    rw [ite_eq_right no] at right
    rw [left,right]
    rfl

end TextInput
/-! ## Texts where every character stands for itself -/

/-- A character that joins no neighbour and ends no line. The printable ASCII characters are such, which
`Tests/Event/SecretShape.lean` computes for all 95 of them. -/
def PlainChar (c : Char) : Prop :=
  Unicode.graphemeBreak c.toNat = "Other" ∧ Unicode.indicConjunctBreak c.toNat = "None" ∧
    Unicode.lineBreak c.toNat ∉ ["BK","CR","LF","NL"]

instance (c : Char) : Decidable (PlainChar c) := by unfold PlainChar; infer_instance

/-- A text of such characters. -/
def Plain (text : String) : Prop := ∀ c ∈ text.toList, PlainChar c

instance (text : String) : Decidable (Plain text) := by unfold Plain; infer_instance

namespace Plain

private theorem join_singles (cs : List Char) : String.join (cs.map String.singleton) = String.ofList cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons,String.join_cons,ih,String.ofList_cons]

/-- Such a text has one character for each scalar. -/
theorem clusters {text : String} (h : Plain text) :
    (Grapheme.clusters text).toList = text.toList.map String.singleton :=
  Grapheme.clusters_singletons text fun c m => ⟨.inl (h c m).1,(h c m).2.1⟩

theorem count {text : String} (h : Plain text) : (Grapheme.clusters text).size = text.toList.length := by
  rw [← Array.length_toList,h.clusters,List.length_map]

theorem append {a b : String} (h : Plain a) (k : Plain b) : Plain (a ++ b) := by
  intro c m
  rw [String.toList_append,List.mem_append] at m
  exact m.elim (h c) (k c)

/-- The field for one line leaves it as it is. -/
theorem singleLine {text : String} (h : Plain text) : Field.singleLine text = text := by
  have keep : ∀ c ∈ LineBreak.measureText (fun _ => 0) text, LineBreak.mandatory [c] [] = false := by
    intro c m
    simp only [LineBreak.measureText,List.mem_map] at m
    obtain ⟨g,mem,rfl⟩ := m
    rw [h.clusters] at mem
    obtain ⟨x,inside,rfl⟩ := List.mem_map.mp mem
    rw [Bool.eq_false_iff]
    intro ends
    obtain ⟨d,first,cls⟩ := (LineBreak.mandatory_single _ _).mp ends
    simp only [String.toList_singleton,List.head?_cons,Option.some.injEq] at first
    subst first
    have := (h x inside).2.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at this
    exact this cls
  unfold Field.singleLine
  rw [List.map_congr_left (g := LineBreak.Cluster.text) fun c m => by rw [keep c m]; rfl]
  exact LineBreak.measureText_join _ _

end Plain

namespace Shape

/-- So many characters in the place of those between two ends. The caret stands behind them. -/
def replace (s : Shape) (first last n : Nat) : Shape := ⟨first + n + (s.count - last),first + n,first + n⟩

private theorem slice_plain {b : TextBuffer lim} (h : Plain b.text) (first last : Nat) :
    b.slice first last = String.ofList ((b.text.toList.take last).drop first) := by
  unfold TextBuffer.slice
  rw [Array.toList_extract,List.extract_eq_take_drop,b.segmented,h.clusters,← List.map_drop,← List.map_take,
    Plain.join_singles,List.drop_take]

/-- The parts of a replacement in a text of plain characters, and their lengths. -/
private theorem parts_plain {b : TextBuffer lim} {s : String} (h : Plain b.text) (k : Plain s) {first last : Nat}
    (order : first ≤ last) (inside : last ≤ b.length) :
    Plain (b.slice 0 first ++ s) ∧ Plain (b.slice last b.length) ∧
      (b.slice 0 first ++ s).toList.length = first + s.toList.length ∧
      (b.slice last b.length).toList.length = b.length - last := by
  have size : b.length = b.text.toList.length := by
    rw [TextBuffer.length,b.segmented]; exact h.count
  have part (x y : Nat) : Plain (b.slice x y) := by
    rw [slice_plain h]
    intro c m
    rw [String.toList_ofList] at m
    exact h c (List.mem_of_mem_take (List.mem_of_mem_drop m))
  refine ⟨(part _ _).append k,part _ _,?_,?_⟩
  · rw [String.toList_append,List.length_append,slice_plain h,String.toList_ofList,List.length_drop,List.length_take]
    omega
  · rw [slice_plain h,String.toList_ofList,List.length_drop,List.length_take]
    omega

/-- What a replacement gives if all characters stand for themselves: numbers alone. -/
private theorem replaced_plain {b next : TextBuffer lim} {e : Edit} {first last : Nat} {s : String}
    (h : Plain b.text) (k : Plain s) (order : first ≤ last) (inside : last ≤ b.length)
    (does : b.replaced e = some (first,last,s)) (ok : b.apply e = .ok next) :
    Plain next.text ∧ of next = (of b).replace first last s.toList.length := by
  obtain ⟨front,right,before,after⟩ := parts_plain h k order inside
  have whole := front.append right
  have seam : (Grapheme.clusters (b.slice 0 first ++ s ++ b.slice last b.length)).toList =
      (Grapheme.clusters (b.slice 0 first ++ s)).toList ++ (Grapheme.clusters (b.slice last b.length)).toList := by
    rw [whole.clusters,front.clusters,right.clusters,String.toList_append (s := b.slice 0 first ++ s),List.map_append]
  obtain ⟨text,caret,anchor⟩ := TextBuffer.replaced_shape does ok seam
  refine ⟨text ▸ whole,?_⟩
  rw [front.count,before] at caret
  have count : next.length = first + s.toList.length + (b.length - last) := by
    rw [TextBuffer.length,next.segmented,text,whole.count,String.toList_append,List.length_append,before,after]
  simp only [of,replace,count,anchor,caret]

private theorem short_plain {text : String} (h : Plain text) (char : 4 ≤ lim.secretCharacterBytes) :
    TextInput.short lim (Grapheme.clusters text) = decide (text.toList.length ≤ lim.secretLength) := by
  have small : ∀ g ∈ Grapheme.clusters text, g.utf8ByteSize ≤ lim.secretCharacterBytes := by
    intro g m
    rw [← Array.mem_toList_iff,h.clusters] at m
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp m
    rw [String.utf8ByteSize_singleton]
    exact Nat.le_trans c.utf8Size_le_four char
  unfold TextInput.short
  rw [Array.all_eq_true_iff_forall_mem.mpr fun g m => decide_eq_true (small g m),Bool.and_true,h.count]

/-- **An insertion of plain text into plain text.** The number of characters, the ends of the selection and
the length of the new text decide everything, also whether the result fits. The limits have to leave room for
every character. The default limits do. -/
theorem insert_plain {b : TextBuffer lim} {s : String} (h : Plain b.text) (k : Plain s)
    (room : lim.secretLength * lim.secretCharacterBytes ≤ lim.paragraphBytes) (char : 4 ≤ lim.secretCharacterBytes) :
    insert b s =
      (let next := (of b).replace (min b.anchor b.caret) (max b.anchor b.caret) s.toList.length
       if next.count ≤ lim.secretLength then some next else none) ∧
    ∀ next, b.apply (.insert s) = .ok next → Plain next.text := by
  have order : b.start ≤ b.stop ∧ b.stop ≤ b.length := ⟨b.valid.2.2.2.2.1,b.valid.2.2.2.2.2⟩
  have result {next} (ok : b.apply (.insert s) = .ok next) := replaced_plain h k order.1 order.2 rfl ok
  change insert b s = (let next := (of b).replace b.start b.stop s.toList.length
       if next.count ≤ lim.secretLength then some next else none) ∧ _
  refine ⟨?_,fun next ok => (result ok).1⟩
  unfold insert
  cases ok : b.apply (.insert s) with
  | ok next =>
    obtain ⟨plain,shape⟩ := result ok
    dsimp only
    have count : (of next).count = next.text.toList.length := by
      show next.clusters.size = _
      rw [next.segmented,plain.count]
    rw [next.segmented,short_plain plain char,← count,shape]
    simp only [decide_eq_true_eq]
  | error e =>
    dsimp only
    rw [ite_eq_right]
    -- A text with few enough characters would be within the limit on its bytes.
    intro few
    obtain ⟨front,right,before,after⟩ := parts_plain h k order.1 order.2
    have short := short_plain (front.append right) char
    rw [String.toList_append,List.length_append,before,after] at short
    obtain ⟨next,yes⟩ := (b.insert_ok_iff s).mpr
      (TextInput.short_bytes room _ (short.trans (decide_eq_true few)))
    rw [ok] at yes
    cases yes

/-- **A deletion in plain text.** The shape before decides the shape after. -/
theorem delete_plain {b : TextBuffer lim} (h : Plain b.text) :
    delete b .deleteBackward = some (
      if b.anchor ≠ b.caret then (of b).replace (min b.anchor b.caret) (max b.anchor b.caret) 0
      else if b.caret = 0 then of b else (of b).replace (b.caret-1) b.caret 0) ∧
    delete b .deleteForward = some (
      if b.anchor ≠ b.caret then (of b).replace (min b.anchor b.caret) (max b.anchor b.caret) 0
      else if b.caret = b.length then of b else (of b).replace b.caret (b.caret+1) 0) ∧
    ∀ e next, e = .deleteBackward ∨ e = .deleteForward → b.apply e = .ok next → Plain next.text := by
  have order : b.start ≤ b.stop ∧ b.stop ≤ b.length := ⟨b.valid.2.2.2.2.1,b.valid.2.2.2.2.2⟩
  have differ : (b.start != b.stop) = decide (b.anchor ≠ b.caret) := by
    unfold TextBuffer.start TextBuffer.stop
    by_cases h : b.anchor = b.caret
    · simp [h]
    · have : min b.anchor b.caret ≠ max b.anchor b.caret := by omega
      simp [h,this]
  have nothing : Plain "" := by intro c m; simp at m
  have gives (e : Edit) (deletes : e = .deleteBackward ∨ e = .deleteForward) :
      ∃ next, b.apply e = .ok next ∧ Plain next.text ∧ of next = match b.replaced e with
        | none => of b
        | some (first,last,_) => (of b).replace first last 0 := by
    obtain ⟨next,ok⟩ := b.delete_ok e deletes
    refine ⟨next,ok,?_⟩
    have caret := b.caret_le
    cases does : b.replaced e with
    | none =>
      have : next = b := by
        rcases deletes with rfl | rfl <;> simp only [TextBuffer.replaced] at does <;> split at does <;>
          try contradiction
        all_goals split at does <;> try contradiction
        all_goals
          rename_i h1 h2
          simp only [TextBuffer.apply,h1,h2,↓reduceIte] at ok
          cases ok; rfl
      subst this
      exact ⟨h,rfl⟩
    | some x =>
      obtain ⟨first,last,s⟩ := x
      have : s = "" ∧ first ≤ last ∧ last ≤ b.length := by
        rcases deletes with rfl | rfl <;> simp only [TextBuffer.replaced] at does <;> split at does
        · cases does; exact ⟨rfl,order⟩
        · split at does
          · cases does
          · cases does; exact ⟨rfl,by omega,caret⟩
        · cases does; exact ⟨rfl,order⟩
        · split at does
          · cases does
          · rename_i no
            cases does
            refine ⟨rfl,by omega,?_⟩
            have : b.caret ≠ b.length := by simpa using no
            have : b.caret ≤ b.length := caret
            omega
      obtain ⟨rfl,le,inside⟩ := this
      exact replaced_plain h nothing le inside does ok
  refine ⟨?_,?_,fun e next deletes ok => ?_⟩
  · obtain ⟨next,ok,_,shape⟩ := gives _ (.inl rfl)
    simp only [delete,ok,Except.toOption,Option.map_some,shape,TextBuffer.replaced,differ,decide_eq_true_eq,beq_iff_eq]
    by_cases x : b.anchor = b.caret
    · by_cases y : b.caret = 0 <;> simp [x,y]
    · simp [x,TextBuffer.start,TextBuffer.stop]
  · obtain ⟨next,ok,_,shape⟩ := gives _ (.inr rfl)
    simp only [delete,ok,Except.toOption,Option.map_some,shape,TextBuffer.replaced,differ,decide_eq_true_eq,beq_iff_eq]
    by_cases x : b.anchor = b.caret
    · by_cases y : b.caret = b.length <;> simp [x,y]
    · simp [x,TextBuffer.start,TextBuffer.stop]
  · obtain ⟨other,ok',plain,_⟩ := gives e deletes
    rw [ok] at ok'
    cases ok'
    exact plain

end Shape
end LeanGtk
