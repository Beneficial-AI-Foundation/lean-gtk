import LeanGtk.Spec.Correctness.TextReplace

/-! # Exchange of text before the caret (Plan.md §4.4 T-3, §4.6 H-10) -/

namespace LeanGtk.Proofs
open Spec.TextReplace

variable {lim : Limits}

private theorem slice_split (b : TextBuffer lim) (i j k : Nat) (h : i ≤ j) (h' : j ≤ k) :
    b.slice i k = b.slice i j ++ b.slice j k := by
  simp only [TextBuffer.slice, ← String.join_append, ← Array.toList_append]
  rw [Array.extract_append_extract]
  congr 3 <;> omega

private theorem slice_all (b : TextBuffer lim) : b.slice 0 b.length = b.text := by
  simp [TextBuffer.slice, TextBuffer.length, b.segmented, (Grapheme.partition b.text).1]

private theorem join_long (xs : List String) (h : ∀ g ∈ xs, g ≠ "") :
    xs.length ≤ (String.join xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := ih fun g m => h g (by simp [m])
    have : x.length ≠ 0 := fun e => h x (by simp) (String.length_eq_zero_iff.mp e)
    simp only [String.join_cons, String.length_append, List.length_cons]
    omega

/-- The last `n` clusters before the caret have at least `n` characters. -/
private theorem slice_long (b : TextBuffer lim) (n : Nat) (h : n ≤ b.caret) :
    n ≤ (b.slice (b.caret - n) b.caret).length := by
  have all := join_long (b.clusters.extract (b.caret - n) b.caret).toList (by
    intro g m
    have := b.segmented ▸ (Grapheme.partition b.text).2
    rw [Array.toList_extract] at m
    exact this g (by simpa using List.mem_of_mem_drop (List.mem_of_mem_take m)))
  have := b.caret_le
  simp only [Array.length_toList, Array.size_extract] at all
  unfold TextBuffer.slice
  omega

private theorem exchange_none (b : TextBuffer lim) (old new : String) (h : ¬ Fits b old new) :
    b.exchange old new = none := by
  unfold TextBuffer.exchange
  split
  next c =>
    rw [List.findSome?_eq_none_iff]
    intro n _
    simp only [ite_eq_right_iff, reduceCtorEq, imp_false]
    intro suffix
    obtain ⟨t, e⟩ := List.isSuffixOf_iff_suffix.mp suffix
    refine h ⟨c.1, ⟨b.slice 0 (b.caret - n) ++ .ofList t, ?_⟩, c.2.2.1, c.2.2.2.1, c.2.2.2.2, c.2.1⟩
    rw [slice_split b 0 (b.caret - n) b.caret (by omega) (by omega), String.append_assoc]
    congr 1
    apply String.toList_inj.mp
    simp [e]
  · rfl

private theorem exchange_some (b : TextBuffer lim) (old new : String) (h : Fits b old new) :
    ∃ first kept, b.exchange old new = some (first, kept ++ new) ∧ first ≤ b.caret ∧
      b.slice 0 b.caret = b.slice 0 first ++ kept ++ old := by
  obtain ⟨same, ⟨pre, e⟩, a, c, d, f⟩ := h
  cases found : b.exchange old new with
  | none =>
    exfalso
    unfold TextBuffer.exchange at found
    rw [ite_eq_left ⟨same, f, a, c, d⟩, List.findSome?_eq_none_iff] at found
    have := found old.length (by simp)
    simp only [ite_eq_right_iff, reduceCtorEq, imp_false] at this
    apply this
    rw [List.isSuffixOf_iff_suffix]
    have whole : old.toList <:+ (b.slice 0 b.caret).toList := ⟨pre.toList, by simp [e]⟩
    by_cases short : b.caret ≤ old.length
    · rwa [show b.caret - old.length = 0 by omega]
    · have long := slice_long b old.length (by omega)
      rw [slice_split b 0 (b.caret - old.length) b.caret (by omega) (by omega),
        String.toList_append] at whole
      exact List.suffix_of_suffix_length_le whole (List.suffix_append ..) (by rw [String.length_toList, String.length_toList]; exact long)
  | some r =>
    unfold TextBuffer.exchange at found
    split at found
    · obtain ⟨n, _, g⟩ := List.exists_of_findSome?_eq_some found
      dsimp only at g
      split at g
      next suffix =>
        cases g
        refine ⟨_, _, rfl, by omega, ?_⟩
        rw [slice_split b 0 (b.caret - n) b.caret (by omega) (by omega), String.append_assoc]
        congr 1
        obtain ⟨t, e⟩ := List.isSuffixOf_iff_suffix.mp suffix
        apply String.toList_inj.mp
        have n' : old.length = old.toList.length := String.length_toList.symm
        rw [String.toList_append, String.toList_ofList, ← e, n', List.length_append,
          Nat.add_sub_cancel, List.take_left]
      · contradiction
    · contradiction

/-! ## The caret after an insertion -/

private def advance (offset : Nat) (state : Nat × Nat) (g : String) :=
  if state.1 < offset then (state.1 + g.utf8ByteSize, state.2 + 1) else state

private theorem advance_done (xs : List String) (offset bytes n : Nat) (h : ¬ bytes < offset) :
    xs.foldl (advance offset) (bytes, n) = (bytes, n) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, advance, ite_eq_right h, ih]

private theorem advance_first (xs : List String) (offset bytes n : Nat)
    (enough : offset ≤ bytes + (String.join xs).utf8ByteSize) :
    ∃ m, (xs.foldl (advance offset) (bytes, n)).2 = n + m ∧ m ≤ xs.length ∧
      offset ≤ bytes + (String.join (xs.take m)).utf8ByteSize ∧
      ∀ i < m, bytes + (String.join (xs.take i)).utf8ByteSize < offset := by
  induction xs generalizing bytes n with
  | nil => exact ⟨0, rfl, Nat.le_refl _, by simpa using enough, by simp⟩
  | cons x xs ih =>
    by_cases h : bytes < offset
    · rw [String.join_cons, String.utf8ByteSize_append] at enough
      obtain ⟨m, a, b, c, d⟩ := ih (bytes + x.utf8ByteSize) (n + 1) (by omega)
      refine ⟨m + 1, ?_, by simp; omega, ?_, ?_⟩
      · rw [List.foldl_cons, advance, ite_eq_left h]; dsimp only; rw [a]; omega
      · simp only [List.take_succ_cons, String.join_cons, String.utf8ByteSize_append]; omega
      · intro i lt
        cases i with
        | zero => simpa [String.join_nil] using h
        | succ i =>
          have := d i (by omega)
          simp only [List.take_succ_cons, String.join_cons, String.utf8ByteSize_append]; omega
    · refine ⟨0, by rw [advance_done _ _ _ _ h]; rfl, by omega, ?_, by simp⟩
      simp only [List.take_zero, String.join_nil, String.utf8ByteSize_empty]; omega

private theorem insert_caret {b next : TextBuffer lim} {s : String}
    (h : b.apply (.insert s) = .ok next) :
    next.anchor = next.caret ∧
      (b.slice 0 b.start ++ s).utf8ByteSize ≤ (next.slice 0 next.caret).utf8ByteSize ∧
      ∀ i < next.caret, (next.slice 0 i).utf8ByteSize < (b.slice 0 b.start ++ s).utf8ByteSize := by
  have text := TextBuffer.insert_text h
  replace h : (do
    let left := b.slice 0 b.start
    let right := b.slice b.stop b.length
    let offset := left.utf8ByteSize + s.utf8ByteSize
    lim.check .paragraphBytes (offset + right.utf8ByteSize)
    let next ← TextBuffer.ofString lim (left ++ s ++ right)
    let pos := (next.clusters.foldl (advance offset) (0,0)).2
    return next.select pos pos) = .ok next := h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · contradiction
  split at h
  · contradiction
  next made ok =>
    cases h
    have made_text : made.text = b.slice 0 b.start ++ s ++ b.slice b.stop b.length := text
    have all := slice_all made
    have full : (String.join made.clusters.toList) = made.text := by
      simpa [TextBuffer.slice, TextBuffer.length] using all
    obtain ⟨m, e, le, reach, least⟩ := advance_first made.clusters.toList
      ((b.slice 0 b.start).utf8ByteSize + s.utf8ByteSize) 0 0 (by
        rw [full, made_text]; simp only [String.utf8ByteSize_append]; omega)
    rw [Array.foldl_toList] at e
    have pos : min (made.clusters.foldl (advance ((b.slice 0 b.start).utf8ByteSize + s.utf8ByteSize))
        (0,0)).2 made.length = m := by
      rw [e]; simp only [Array.length_toList] at le; unfold TextBuffer.length; omega
    have cut (i : Nat) : (made.slice 0 i) = String.join (made.clusters.toList.take i) := by
      simp [TextBuffer.slice, Array.toList_extract]
    simp only [TextBuffer.select, pos, String.utf8ByteSize_append]
    refine ⟨trivial, ?_, fun i lt => ?_⟩
    · show _ ≤ (made.slice 0 m).utf8ByteSize
      rw [cut]; omega
    · show (made.slice 0 i).utf8ByteSize < _
      rw [cut]; have := least i lt; omega

private theorem insert_error {b : TextBuffer lim} {s : String} {e : Error}
    (h : b.apply (.insert s) = .error e) :
    ∃ size, e = .limitExceeded .paragraphBytes size lim.paragraphBytes := by
  replace h : (do
    let left := b.slice 0 b.start
    let right := b.slice b.stop b.length
    let offset := left.utf8ByteSize + s.utf8ByteSize
    lim.check .paragraphBytes (offset + right.utf8ByteSize)
    let next ← TextBuffer.ofString lim (left ++ s ++ right)
    let pos := (next.clusters.foldl (advance offset) (0,0)).2
    return next.select pos pos) = .error e := h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  next err bad =>
    cases h
    unfold Limits.check at bad
    split at bad <;> cases bad
    exact ⟨_, rfl⟩
  split at h
  next err bad =>
    cases h
    unfold TextBuffer.ofString at bad
    split at bad <;> cases bad
    exact ⟨_, rfl⟩
  · contradiction

/-- The splice of `exchange` is the exchange of the letters. -/
private theorem exchanged {b next : TextBuffer lim} {old new kept : String} {first : Nat}
    (none' : b.anchor = b.caret) (le : first ≤ b.caret)
    (e : b.slice 0 b.caret = b.slice 0 first ++ kept ++ old)
    (h : (b.select first b.caret).apply (.insert (kept ++ new)) = .ok next) :
    Exchanged b next old new := by
  have fit := b.caret_le
  have start : (b.select first b.caret).start = first := by
    simp only [TextBuffer.start, TextBuffer.select, TextBuffer.length]; omega
  have stop : (b.select first b.caret).stop = b.caret := by
    simp only [TextBuffer.stop, TextBuffer.select, TextBuffer.length]; omega
  have text := TextBuffer.insert_text h
  obtain ⟨caret, reach, least⟩ := insert_caret h
  rw [start, show (b.select first b.caret).slice 0 first = b.slice 0 first from rfl] at reach least
  rw [start] at text
  rw [stop] at text
  refine ⟨b.slice 0 first ++ kept, b.slice b.caret b.length, e, ?_, ?_, caret, ?_, ?_⟩
  · rw [← e, ← slice_split b 0 b.caret b.length (by omega) fit, slice_all]
  · rw [text]; simp only [String.append_assoc]; rfl
  · simpa only [String.append_assoc] using reach
  · simpa only [String.append_assoc] using least

/-- One step of a field either leaves it alone or exchanges the letters. -/
theorem text_replace_field : Spec.text_replace_field := by
  intro lim s old new
  constructor
  · intro h
    simp only [TextInput.step]
    split
    · rfl
    next free =>
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at free
      have unfit : ¬ Fits s.buffer old new := by simpa [free] using h
      rw [EditHistory.replace, show s.history.current = s.buffer from rfl,
        exchange_none _ _ _ unfit]
      obtain ⟨history, composition, secret⟩ := s
      obtain ⟨open', idle⟩ := free
      cases idle
      rfl
  · intro open' idle fits
    obtain ⟨first, kept, e, le, before⟩ := exchange_some _ _ _ fits
    have step : s.step (.replace old new) =
        ((s.buffer.select first s.buffer.caret).apply (.insert (kept ++ new))).map fun b =>
          { history := s.history.record b, secret := s.secret } := by
      simp only [TextInput.step, open', idle, Option.isSome_none, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, EditHistory.replace, show s.history.current = s.buffer from rfl, e]
      cases (s.buffer.select first s.buffer.caret).apply (.insert (kept ++ new)) <;> rfl
    rw [step]
    cases ran : (s.buffer.select first s.buffer.caret).apply (.insert (kept ++ new)) with
    | error err =>
      exact ⟨fun _ h => by cases h; exact insert_error ran, fun _ h => nomatch h⟩
    | ok b =>
      refine ⟨(fun _ h => nomatch h), fun next h => ?_⟩
      cases h
      have now : (s.history.record b).current = b := by unfold EditHistory.record; split <;> rfl
      refine ⟨?_, rfl, open', fun room => ?_⟩
      · show Exchanged s.buffer (s.history.record b).current old new
        rw [now]
        exact exchanged fits.1 le before ran
      · show (s.history.record b).undo.current = s.history.current
        simp [EditHistory.record, room, EditHistory.undo]

private theorem changed_of {b next : TextBuffer lim} {old new : String}
    (h : Exchanged b next old new) (other : old ≠ new) : next.text ≠ b.text := by
  obtain ⟨before, rest, _, a, c, _⟩ := h
  rw [a, c]
  intro e
  have := congrArg String.toList e
  simp only [String.toList_append, List.append_assoc, List.append_cancel_left_eq,
    List.append_cancel_right_eq] at this
  exact other (String.toList_inj.mp this).symm

/-- An editor treats the exchange as an edit of its own. -/
theorem text_replace_editor : Spec.text_replace_editor := by
  intro lim s now old new
  constructor
  · intro h
    simp only [EditorInput.State.text]
    split
    · rfl
    next free =>
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none, bne_eq_false_iff_eq] at free
      have unfit : ¬ Fits s.buffer old new := by simpa [free] using h
      rw [exchange_none _ _ _ unfit]
  · intro idle rest fits
    obtain ⟨first, kept, e, le, before⟩ := exchange_some _ _ _ fits
    have step : s.text now (.replace old new) =
        s.command (.edit (.replace first s.buffer.caret (kept ++ new))) := by
      simp [EditorInput.State.text, idle, rest, e]
    rw [step]
    constructor
    · intro err h
      cases ran : (s.buffer.select first s.buffer.caret).apply (.insert (kept ++ new)) with
      | error other =>
        simp only [EditorInput.State.command, EditCommands.State.apply, EditCommands.Change.run,
          show s.edits.buffer = s.buffer from rfl, ran, Except.map, Except.error.injEq] at h
        exact h ▸ insert_error ran
      | ok b =>
        simp [EditorInput.State.command, EditCommands.State.apply, EditCommands.Change.run,
          show s.edits.buffer = s.buffer from rfl, ran, Except.map] at h
    · intro next h
      obtain ⟨applied, a, c⟩ := EditorInput.State.command_ok h
      obtain ⟨run, history⟩ := s.edits.edit_ok _ _ applied
      have done := exchanged fits.1 le before run
      refine ⟨done, a, c, ?_⟩
      have differs : s.edits.changed next.edits.buffer = true := by
        have := changed_of done fits.2.2.2.2.2
        have : next.edits.buffer.text ≠ s.edits.buffer.text := this
        simp [EditCommands.State.changed, this]
      rw [ite_eq_left differs] at history
      exact history

/-! ## Streams -/

private theorem step_replay (s mid : TextInput lim) (e : TextEvent) (xs : List TextEvent)
    (h : s.step e = .ok mid) :
    TextBuffer.replay s.secret s.composition.isSome (e :: xs) s.buffer =
      TextBuffer.replay mid.secret mid.composition.isSome xs mid.buffer := by
  have secret := TextInput.step_secret _ _ _ h
  cases e with
  | commit text =>
    obtain ⟨a, b, _⟩ := TextInput.commit_ok h
    simp [TextBuffer.replay, b, a, secret, bind, Except.bind]
  | preedit text cursor =>
    obtain ⟨a, p, b, _⟩ := TextInput.preedit h
    simp [TextBuffer.replay, b, secret, TextInput.buffer, a]
  | cancel => cases h; rfl
  | replace old new =>
    simp only [TextInput.step] at h
    simp only [TextBuffer.replay]
    split at h
    next busy => cases h; rw [ite_eq_left busy]
    next free =>
      rw [ite_eq_right free, show s.buffer = s.history.current from rfl]
      simp only [EditHistory.replace] at h
      cases found : s.history.current.exchange old new with
      | none =>
        simp only [found, Except.map, Except.ok.injEq] at h
        subst h
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at free
        simp [TextInput.buffer, free]
      | some r =>
        cases ran : (s.history.current.select r.1 s.history.current.caret).apply (.insert r.2) with
        | error err => simp [found, ran, Except.map] at h
        | ok b =>
          simp only [found, ran, Except.map, Except.ok.injEq] at h
          subst h
          have now : (s.history.record b).current = b := by unfold EditHistory.record; split <;> rfl
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at free
          simp [ran, bind, Except.bind, TextInput.buffer, now, free]

private theorem text_replay (s mid : EditorInput.State lim) (now : Nat) (e : TextEvent)
    (xs : List TextEvent) (h : s.text now e = .ok mid) :
    TextBuffer.replay false (s.preedit.isSome || s.compose != .idle) (e :: xs) s.buffer =
      TextBuffer.replay false (mid.preedit.isSome || mid.compose != .idle) xs mid.buffer := by
  cases e with
  | commit text =>
    obtain ⟨a, b, c⟩ := EditorInput.State.commit_ok h
    simp [TextBuffer.replay, a, b, c, bind, Except.bind]
  | preedit text cursor =>
    obtain ⟨a, p, b, _⟩ := EditorInput.State.preedit_ok h
    have same : mid.buffer = s.buffer := by
      change mid.reset.buffer = s.reset.buffer
      rw [a]
    simp [TextBuffer.replay, b, same]
  | cancel => cases h; rfl
  | replace old new =>
    simp only [EditorInput.State.text] at h
    simp only [TextBuffer.replay, Bool.false_or]
    split at h
    next busy => cases h; rw [ite_eq_left busy]
    next free =>
      rw [ite_eq_right free]
      cases found : s.buffer.exchange old new with
      | none => simp only [found, Except.ok.injEq] at h; subst h; rfl
      | some r =>
        simp only [found] at h
        obtain ⟨applied, a, c⟩ := EditorInput.State.command_ok h
        have run := (s.edits.edit_ok _ _ applied).1
        have run : (s.buffer.select r.1 s.buffer.caret).apply (.insert r.2) = .ok mid.buffer := run
        simp only [Bool.not_eq_true] at free
        rw [free]
        simp [run, a, c, bind, Except.bind]

/-- Both controls follow the reference, event by event. -/
theorem text_replace_once : Spec.text_replace_once := by
  intro lim xs
  refine ⟨?_, ?_, ?_⟩
  · induction xs with
    | nil => intro s next h; cases h; rfl
    | cons e xs ih =>
      intro s next h
      simp only [TextInput.run, List.foldlM_cons, bind, Except.bind] at h
      split at h
      · contradiction
      next mid step => rw [step_replay s mid e xs step]; exact ih mid next h
  · induction xs with
    | nil => intro s next now h; cases h; rfl
    | cons e xs ih =>
      intro s next now h
      simp only [EditorInput.State.run, List.foldlM_cons, bind, Except.bind] at h
      split at h
      · contradiction
      next mid step => rw [text_replay s mid now e xs step]; exact ih mid next now h
  · induction xs with
    | nil => intro _ _ _ b; rfl
    | cons e xs ih =>
      intro plain secret busy b
      have ih := ih fun e m => plain e (by simp [m])
      cases e with
      | commit text =>
        show _ = (Edit.insert text :: TextInput.commands xs).foldlM _ _
        rw [List.foldlM_cons]
        simp only [TextBuffer.replay, ih]
      | preedit => exact ih ..
      | cancel => exact ih ..
      | replace => exact absurd (plain _ List.mem_cons_self) (by simp [TextEvent.replaces])

private theorem units_encode (cs : List Char) :
    (Utf16.encode cs).length = (cs.map Mac.Ime.width).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have one : (Utf16.encodeChar c).length = Mac.Ime.width c := by
      unfold Utf16.encodeChar Mac.Ime.width; split <;> rfl
    simp [Utf16.encode, one] at ih ⊢
    omega

private theorem clean_part (as bs : List Char)
    (h : Win.Ime.clean (.ofList (as ++ bs)) = .ofList (as ++ bs)) :
    Win.Ime.clean (.ofList bs) = .ofList bs := by
  have h := congrArg String.toList h
  unfold Win.Ime.clean at h ⊢
  simp only [String.toList_ofList, List.map_append, List.filter_append] at h ⊢
  refine congrArg String.ofList (List.append_inj h ?_).2
  have total := congrArg List.length h
  simp only [List.length_append] at total
  have a := Nat.le_trans (List.length_filter_le (fun c => decide (c = '\n' ∨ c = '\t' ∨ (' ' ≤ c ∧
    c ≠ Char.ofNat 127))) (as.map fun c => if c = '\r' then '\n' else c)) (Nat.le_of_eq (List.length_map _))
  have b := Nat.le_trans (List.length_filter_le (fun c => decide (c = '\n' ∨ c = '\t' ∨ (' ' ≤ c ∧
    c ≠ Char.ofNat 127))) (bs.map fun c => if c = '\r' then '\n' else c)) (Nat.le_of_eq (List.length_map _))
  omega

/-- A new kind beside the old ones. -/
theorem text_replace_record : Spec.text_replace_record := by
  intro lim r
  constructor
  · intro other
    constructor
    · unfold Mac.Ime.Record.event
      cases k : r.kind <;> first | exact absurd k other | (dsimp only; try split) <;> rfl
    · simp [Mac.Ime.Record.Fits, Mac.Ime.headerSize, other]
  · intro kind fits
    have some' := fits.2.2.2.2 kind
    unfold Mac.Ime.Record.event
    rw [kind]
    unfold Mac.Ime.Record.exchange? at some' ⊢
    dsimp only at some' ⊢
    split at some'
    next c =>
      rw [ite_eq_left c]
      refine ⟨_, _, rfl, ?_, ?_, ?_⟩
      · rw [← String.ofList_append, List.take_append_drop, String.ofList_toList]
      · rw [String.toList_ofList, units_encode]; exact c.1
      · have clean := c.2.2.2.2
        generalize Mac.Ime.whole r.text.toList r.location.toNat = n at *
        exact clean_part _ _ (by rw [List.take_append_drop, String.ofList_toList]; exact clean)
    · exact absurd some' (by simp)

end LeanGtk.Proofs
