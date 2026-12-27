import LeanGtk.Core.Bytes.Lemmas
import LeanGtk.Spec.Security.MacInput

/-! # Text of input methods on macOS (Plan.md §4.6 H-10, §4.10 B-1, B-6) -/

namespace LeanGtk.Proofs
open Mac.Ime Bytes

private theorem mac_focused {σ μ : Type} {lim : Limits} (w : Runtime.State σ μ lim)
    (t : HitTarget μ lim) (owner : Lifecycle.Owner) (h : Win.Ime.focused w = some (t, owner)) :
    Route.focused w.host.route = some t ∧
      Lifecycle.owner? w.host.route.session t.id = some owner ∧
      (∀ n ∈ t.path, Win.Ime.closed (Host.routing w.cfg.host w.subscriptions) n = false) ∧
      ∀ ed, w.host.route.editor = some ed → ed.owner = owner ∧ ed.input.secret = false := by
  have pass : ∀ {c : Bool} {u : Unit}, (guard (c = true) : Option Unit) = some u → c = true := by
    intro c u; cases c <;> simp [guard, failure, Alternative.failure]
  simp only [Win.Ime.focused, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, _, t', a, o', b, _, c, _, d, rfl, rfl⟩ := h
  refine ⟨a, b, ?_, ?_⟩
  · simpa [List.any_eq_true] using pass c
  · intro ed e
    simpa [Win.Ime.writable, e] using pass d

private theorem release_some {σ μ : Type} {lim : Limits} (w : Runtime.State σ μ lim) (s : State)
    (h : (s.release w).2 ≠ none) :
    ∃ target owner, s.editor = some owner ∧ Win.Ime.focused w = some (target, owner) := by
  unfold State.release at h
  split at h
  · exact absurd rfl h
  · split at h
    next on =>
      obtain ⟨⟨t, o⟩, f, e⟩ := (Option.any_eq_true ..).mp on
      exact ⟨t, o, of_decide_eq_true e, f⟩
    · exact absurd rfl h

private theorem following_ne (n : UInt32) :
    Win.Ime.following n ≠ 0 ∧ Win.Ime.following n ≠ n := by
  unfold Win.Ime.following
  split
  next h =>
    refine ⟨by decide, ?_⟩
    intro e
    rw [← e] at h
    exact absurd h (by decide)
  next h =>
    refine ⟨h, ?_⟩
    intro e
    have := congrArg UInt32.toNat e
    have lt := n.toNat_lt
    simp only [UInt32.toNat_add, UInt32.reduceToNat] at this
    omega

/-- Text goes to the editor that it was composed for. -/
theorem mac_input_same_editor : Spec.mac_input_same_editor := by
  refine ⟨?_, ?_, ?_⟩
  · intro lim s b r d other
    have : s.editor.isNone ∨ r.editor ≠ s.number := other.imp (by simp [·]) id
    simp only [State.take, d, this, ↓reduceIte]
  · intro σ μ lim w s text h
    exact release_some w s (by simp [h])
  · intro σ μ lim w s published
    unfold State.follow
    split
    · intro _; simp
    next t owner _ =>
      split
      next same => split <;> exact fun h => absurd rfl h
      · intro _
        refine ⟨?_, ?_⟩
        · dsimp only
          split <;> simp
        · intro o e
          cases e
          exact ⟨(following_ne _).1, (following_ne _).2, fun c => by simp [c]⟩

/-- An input method never sees a secret. -/
theorem mac_input_public : Spec.mac_input_public := by
  intro σ μ lim w s h
  have : ∃ target owner, s.editor = some owner ∧ Win.Ime.focused w = some (target, owner) := by
    rcases h with h | h
    · unfold State.ask at h
      split at h
      next t o f =>
        split at h
        next e => exact ⟨t, o, e, f⟩
        · exact absurd rfl h
      · exact absurd rfl h
    · exact release_some w s h
  obtain ⟨t, o, e, f⟩ := this
  obtain ⟨a, b, c, d⟩ := mac_focused w t o f
  exact ⟨t, o, e, a, b, c, d⟩

/-! ## The decoder -/

private theorem extract_push (b : ByteArray) (p : Nat) (h : p < b.size) :
    b.extract 0 (p + 1) = (b.extract 0 p).push b[p] := by
  apply ByteArray.ext_getElem
  · simp only [ByteArray.size_extract, ByteArray.size_push]; omega
  · intro i h1 h2
    simp only [ByteArray.size_extract, ByteArray.size_push] at h1 h2
    have last := getElem?_push (b.extract 0 p) b[p] i
    simp only [ByteArray.size_extract] at last
    have here : ((b.extract 0 p).push b[p])[i]? = some b[i] := by
      rw [last]
      by_cases early : i < p
      · have : i < min p b.size := by omega
        simp [this, ByteArray.size_extract, ByteArray.getElem_extract]
      · have : i = p := by omega
        subst this
        have : min i b.size = i := by omega
        simp [this]
    rw [ByteArray.getElem_extract]
    obtain ⟨_, same⟩ := by simpa [getElem?_def] using here
    simp only [Nat.zero_add]
    exact same.symm

/-- What was read is what a writer would have written. -/
private theorem read_word (r r' : Reader) (v : UInt32) (w : Writer) (h : r.u32le = .ok (v, r'))
    (e : r.bytes.extract 0 r.pos = w.bytes) :
    r'.bytes = r.bytes ∧ r'.bytes.extract 0 r'.pos = (w.u32le v).bytes := by
  have step := Reader.u32le_step h
  refine ⟨step.bytes, ?_⟩
  have room := step.remaining.1
  have inside := r.stop_le_size
  unfold Reader.remaining at room
  have fits : r.pos + 4 ≤ r.stop := by have := r.pos_le_stop; omega
  rw [Reader.u32le, Reader.take_pos r 4 _ fits] at h
  cases h
  show r.bytes.extract 0 (r.pos + 4) = _
  rw [extract_push _ (r.pos + 3) (by omega), extract_push _ (r.pos + 2) (by omega),
    extract_push _ (r.pos + 1) (by omega), extract_push _ r.pos (by omega), e]
  simp only [Writer.u32le, Writer.u8, Reader.le32, Reader.byte]
  have b0 := r.bytes[r.pos].toNat_lt
  have b1 := r.bytes[r.pos + 1].toNat_lt
  have b2 := r.bytes[r.pos + 2].toNat_lt
  have b3 := r.bytes[r.pos + 3].toNat_lt
  congr 1
  · congr 1
    · congr 1
      · congr 1
        apply UInt8.toNat.inj
        simp
      · apply UInt8.toNat.inj
        simp [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
          Nat.shiftRight_eq_div_pow]
        omega
    · apply UInt8.toNat.inj
      simp [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
        Nat.shiftRight_eq_div_pow]
      omega
  · apply UInt8.toNat.inj
    simp [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]
    omega

private theorem append_bytes (w : Writer) (b : ByteArray) : (w.append b).bytes = w.bytes ++ b := by
  obtain ⟨size, keeps, adds⟩ := Writer.append_spec w b
  have size : (w.append b).bytes.size = w.bytes.size + b.size := size
  apply ByteArray.ext_getElem
  · rw [size, ByteArray.size_append]
  · intro i h1 h2
    have : (w.append b).bytes[i]? = some ((w.bytes ++ b)[i]) := by
      by_cases early : i < w.bytes.size
      · rw [keeps.2 i early, ByteArray.getElem_append_left early]
        simp [early]
      · have late := adds (i - w.bytes.size) (by omega)
        have at' : w.size + (i - w.bytes.size) = i := by
          show w.bytes.size + _ = _; omega
        rw [at'] at late
        rw [late, ByteArray.getElem_append_right (by omega)]
        have : i - w.bytes.size < b.size := by omega
        simp [this]
    simpa [getElem?_def, h1] using this

private theorem kind_code (k : Kind) : Kind.ofCode? k.code = some k := by cases k <;> rfl

private theorem code_kind (n : UInt32) (k : Kind) (h : Kind.ofCode? n = some k) : k.code = n := by
  unfold Kind.ofCode? at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; simp_all [Kind.code])

private theorem encode_size (r : Record) : r.encode.size = 24 + r.text.utf8ByteSize := by
  unfold Record.encode
  rw [append_bytes, ByteArray.size_append]
  have : ∀ (w : Writer) x, (w.u32le x).bytes.size = w.bytes.size + 4 := Writer.size_u32le
  simp only [this, String.toUTF8_eq_toByteArray, String.size_toByteArray]
  simp only [Writer.empty]
  show 0 + 4 + 4 + 4 + 4 + 4 + 4 + _ = _
  omega

private theorem decode_sound (lim : Limits) (b : ByteArray) (r : Record)
    (h : decode lim b = .ok r) : b = r.encode ∧ r.Fits lim := by
  simp only [decode, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  repeat' split at h
  all_goals try contradiction
  next
    _ v6 h6 _ v5 h5 _ v4 h4 _ v3 h3 _ v2 h2 _ v1 h1 _ v0 h0 tag stop _ kind hk _ text ht fits =>
    cases h
    refine ⟨?_, fits⟩
    let w := Writer.empty (headerSize + text.utf8ByteSize)
    obtain ⟨a6, e6⟩ := read_word _ _ _ w h6 (by
      show b.extract 0 0 = ByteArray.emptyWithCapacity (headerSize + text.utf8ByteSize)
      rw [ByteArray.extract_same]; rfl)
    obtain ⟨a5, e5⟩ := read_word _ _ _ _ h5 e6
    obtain ⟨a4, e4⟩ := read_word _ _ _ _ h4 e5
    obtain ⟨a3, e3⟩ := read_word _ _ _ _ h3 e4
    obtain ⟨a2, e2⟩ := read_word _ _ _ _ h2 e3
    obtain ⟨a1, e1⟩ := read_word _ _ _ _ h1 e2
    have same : v1.2.bytes = b := by rw [a1, a2, a3, a4, a5, a6]; rfl
    have step := Reader.bytesN_step h0
    have body := (Reader.bytesN_ok h0).1
    have content : v0.1 = v1.2.bytes.extract v1.2.pos (v1.2.pos + v1.1.toNat) := by
      have fit : v1.2.pos + v1.1.toNat ≤ v1.2.stop := by
        have := step.remaining.1; have := v1.2.pos_le_stop
        unfold Reader.remaining at *; omega
      rw [Reader.bytesN, Reader.take_pos _ _ _ fit] at h0
      cases h0; rfl
    have tag : v6.1 = magic := Decidable.not_not.mp tag
    have stop : v0.2.pos = b.size := Decidable.not_not.mp stop
    rw [step.pos] at stop
    have utf8 : text.toUTF8 = v0.1 := by
      unfold String.fromUTF8? at ht
      split at ht
      · cases ht; rfl
      · contradiction
    have length : text.utf8ByteSize.toUInt32 = v1.1 := by
      rw [← String.size_toByteArray, ← String.toUTF8_eq_toByteArray, utf8, body]
      simp [Nat.toUInt32]
    have halves : b = b.extract 0 v1.2.pos ++ b.extract v1.2.pos b.size := by
      rw [← ByteArray.extract_eq_extract_append_extract v1.2.pos (by omega) (by omega)]
      simp
    unfold Record.encode
    rw [append_bytes, length, code_kind _ _ hk, utf8, content, stop, same, ← tag]
    rw [same] at e1
    rw [← e1]
    exact halves

private theorem write_word (w : Writer) (x : UInt32) (b : ByteArray) (r : Reader)
    (all : r.bytes = b) (start : r.pos = w.size) (stop : r.stop = b.size)
    (e : (w.u32le x).Extends b) :
    ∃ r', r.u32le = .ok (x, r') ∧ r'.bytes = b ∧ r'.pos = (w.u32le x).size ∧ r'.stop = b.size := by
  subst all
  have room := e.1
  rw [Writer.size_u32le] at room
  exact ⟨_, Reader.u32le_write start (by omega) e, rfl,
    by rw [Writer.size_u32le]; exact congrArg (· + 4) start, stop⟩

private theorem decode_complete (lim : Limits) (r : Record) (fits : r.Fits lim) :
    decode lim r.encode = .ok r := by
  have small : ¬ r.encode.size > most lim := by
    have := fits.2.2.2
    rw [encode_size]; simp only [headerSize] at this; omega
  have short : r.text.utf8ByteSize.toUInt32.toNat = r.text.utf8ByteSize := by
    have := fits.2.2.2
    simp only [headerSize, most] at this
    simp only [Nat.toUInt32, UInt32.toNat_ofNat']; omega
  have size := encode_size r
  have total : r.encode = _ := append_bytes _ _
  generalize whole : r.encode = b at *
  have fromText : String.fromUTF8? r.text.toUTF8 = some r.text := by
    unfold String.fromUTF8?
    split
    · rfl
    next no => exact absurd r.text.isValidUTF8 no
  have e6 := (Writer.append_spec ((((((Writer.empty (headerSize + r.text.utf8ByteSize)).u32le
    magic).u32le r.editor).u32le r.kind.code).u32le r.location).u32le r.length |>.u32le
      r.text.utf8ByteSize.toUInt32) r.text.toUTF8).2.1
  rw [append_bytes, ← total] at e6
  have e5 := (Writer.extends_u32le _ _).trans e6
  have e4 := (Writer.extends_u32le _ _).trans e5
  have e3 := (Writer.extends_u32le _ _).trans e4
  have e2 := (Writer.extends_u32le _ _).trans e3
  have e1 := (Writer.extends_u32le _ _).trans e2
  obtain ⟨r1, d1, b1, p1, s1⟩ := write_word _ _ b (Reader.ofBytes b "AppKit text") rfl rfl rfl e1
  obtain ⟨r2, d2, b2, p2, s2⟩ := write_word _ _ b r1 b1 p1 s1 e2
  obtain ⟨r3, d3, b3, p3, s3⟩ := write_word _ _ b r2 b2 p2 s2 e3
  obtain ⟨r4, d4, b4, p4, s4⟩ := write_word _ _ b r3 b3 p3 s3 e4
  obtain ⟨r5, d5, b5, p5, s5⟩ := write_word _ _ b r4 b4 p4 s4 e5
  obtain ⟨r6, d6, b6, p6, s6⟩ := write_word _ _ b r5 b5 p5 s5 e6
  have place : r6.pos = 24 := by
    rw [p6]; simp only [Writer.size_u32le]; rfl
  have room : r6.pos + r.text.utf8ByteSize ≤ r6.stop := by omega
  have body : r6.bytes.extract r6.pos (r6.pos + r.text.utf8ByteSize) = r.text.toUTF8 := by
    have after : r6.pos + r.text.utf8ByteSize = b.size := by omega
    rw [b6, after, p6, total]
    apply ByteArray.extract_append_eq_right
    · rfl
    · simp [ByteArray.size_append]
  have at' : (r6.advance r.text.utf8ByteSize room).pos = b.size := by
    show r6.pos + r.text.utf8ByteSize = _; omega
  have d7 : r6.bytesN r.text.utf8ByteSize.toUInt32.toNat =
      .ok (r.text.toUTF8, r6.advance r.text.utf8ByteSize room) := by
    rw [short, Reader.bytesN, Reader.take_pos _ _ _ room, body]
  simp only [decode, small, ↓reduceIte, bind, Except.bind, d1, d2, d3, d4, d5, d6, d7, fromText,
    kind_code, at', ne_eq, not_true_eq_false, pure, Except.pure]
  exact ite_eq_left fits

private theorem list_size (cs : List Char) :
    (String.ofList cs).utf8ByteSize = (cs.map Char.utf8Size).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [String.ofList_cons, String.utf8ByteSize_append, ih]

private theorem filter_size (keep : Char → Bool) (f : Char → Char)
    (small : ∀ c, (f c).utf8Size ≤ c.utf8Size) (cs : List Char) :
    (((cs.map f).filter keep).map Char.utf8Size).sum ≤ (cs.map Char.utf8Size).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have := small c
    simp only [List.map_cons, List.filter_cons, List.sum_cons]
    split
    · simp only [List.map_cons, List.sum_cons]; omega
    · omega

private theorem clean_size (text : String) :
    (Win.Ime.clean text).utf8ByteSize ≤ text.utf8ByteSize := by
  have whole : text.utf8ByteSize = (text.toList.map Char.utf8Size).sum := by
    rw [← list_size, String.ofList_toList]
  rw [Win.Ime.clean, list_size, whole]
  refine filter_size _ _ (fun c => ?_) _
  split
  next h => subst h; decide
  next => exact Nat.le_refl _

/-- The decoder accepts the encodings and nothing else. -/
theorem mac_input_decode : Spec.mac_input_decode := by
  intro lim b r
  refine ⟨⟨decode_sound lim b r, fun ⟨e, f⟩ => e ▸ decode_complete lim r f⟩, fun h => ?_⟩
  obtain ⟨e, f⟩ := decode_sound lim b r h
  have size : b.size = 24 + r.text.utf8ByteSize := by rw [e, encode_size]
  have bound := f.2.2.2
  simp only [most, headerSize] at bound
  refine ⟨size, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro text same
    unfold Record.event at same
    dsimp only at same
    repeat' split at same
    all_goals first
      | contradiction
      | (cases same; exact clean_size _)
  · intro text cursor same
    unfold Record.event at same
    dsimp only at same
    repeat' split at same
    all_goals first
      | contradiction
      | (cases same; exact ⟨clean_size _, Nat.min_le_right _ _⟩)
  · constructor
    · intro kind
      obtain ⟨x, e⟩ := Option.isSome_iff_exists.mp (bound.2 kind)
      simp [Record.event, kind, e, TextEvent.replaces]
    · unfold Record.event
      cases k : r.kind <;> dsimp only <;> (try split) <;> simp [TextEvent.replaces]
  · intro old new same
    have parts : r.exchange? = some (old, new) := by
      unfold Record.event at same
      dsimp only at same
      repeat' split at same
      all_goals first
        | contradiction
        | (cases same; assumption)
    unfold Record.exchange? at parts
    dsimp only at parts
    split at parts
    next c =>
      cases parts
      obtain ⟨_, some', few, more, _⟩ := c
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← String.ofList_append, List.take_append_drop, String.ofList_toList]
      · intro e
        have := congrArg String.toList e
        rw [String.toList_ofList] at this
        have := congrArg List.length this
        rw [List.length_take] at this
        simp only [String.toList_empty, List.length_nil] at this
        omega
      · intro e
        have := congrArg String.toList e
        rw [String.toList_ofList] at this
        have := congrArg List.length this
        rw [List.length_drop] at this
        simp only [String.toList_empty, List.length_nil] at this
        omega
      · rw [← String.length_toList, String.toList_ofList, List.length_take]
        omega
    · contradiction

private theorem width_encode (c : Char) : (Utf16.encodeChar c).length = width c := by
  unfold Utf16.encodeChar width; split <;> rfl

private theorem encode_cons (c : Char) (cs : List Char) :
    (Utf16.encode (c :: cs)).length = width c + (Utf16.encode cs).length := by
  simp [Utf16.encode, width_encode]

private theorem whole_count (cs : List Char) (units count : Nat) :
    whole cs units count = whole cs units + count := by
  induction cs generalizing units count with
  | nil => simp [whole]
  | cons c cs ih =>
    unfold whole
    split
    · rw [ih, ih _ (0 + 1)]; omega
    · omega

/-- The caret stands after the characters that fit. -/
theorem mac_input_caret : Spec.mac_input_caret := by
  intro cs
  induction cs with
  | nil => intro units; simp [whole, Utf16.encode]
  | cons c cs ih =>
    intro units
    by_cases fits : width c ≤ units
    · have step : whole (c :: cs) units = whole cs (units - width c) + 1 := by
        rw [whole, ite_eq_left fits, whole_count]
      obtain ⟨a, b, d⟩ := ih (units - width c)
      rw [step]
      simp only [List.take_succ_cons, encode_cons, List.length_cons]
      exact ⟨by omega, by omega, fun h => by have := d (by omega); omega⟩
    · have step : whole (c :: cs) units = 0 := by rw [whole, ite_eq_right fits]
      rw [step]
      simp only [List.take_zero, Nat.zero_add, List.take_succ_cons, encode_cons]
      exact ⟨by omega, by simp [Utf16.encode], fun _ => by omega⟩

private theorem take_good (lim : Limits) (s : State) (b : ByteArray) (r : Record)
    (d : decode lim b = .ok r) (e : s.editor.isSome) (n : r.editor = s.number)
    (room : s.waiting.length < lim.eventQueue) :
    s.take lim b = ({ s with waiting := s.waiting ++ [r.event] }, none) := by
  have some' : ¬ (s.editor.isNone = true ∨ r.editor ≠ s.number) := by
    cases h : s.editor <;> simp_all
  simp only [State.take, d, some', ↓reduceIte, room]

private theorem release_next {σ μ : Type} {lim : Limits} (w : Runtime.State σ μ lim) (s : State)
    (t : HitTarget μ lim) (o : Lifecycle.Owner) (f : Win.Ime.focused w = some (t, o))
    (e : s.editor = some o) :
    (s.release w).2.toList ++ (s.release w).1.waiting = s.waiting ∧
      (s.release w).1.editor = s.editor ∧ (s.release w).1.number = s.number := by
  unfold State.release
  split
  next h => simp [h]
  next h => simp [f, e, h]

/-- Every record gives one text, and every text is written once. -/
theorem mac_input_once : Spec.mac_input_once := by
  constructor
  · intro σ μ lim w s t o steps records f e
    induction steps generalizing s records with
    | nil =>
      intro d _ _
      have : records = [] := by simpa [Spec.MacInput.taken] using d.symm
      simp [Spec.MacInput.run, this]
    | cons step steps ih =>
      intro d numbers room
      cases step with
      | take b =>
        cases records with
        | nil => simp [Spec.MacInput.taken] at d
        | cons r rs =>
          simp only [Spec.MacInput.taken, List.filterMap_cons, List.map_cons, List.cons.injEq] at d
          simp only [List.length_cons] at room
          have good := take_good lim s b r d.1 (by simp [e]) (numbers r (by simp)) (by omega)
          have next := ih { s with waiting := s.waiting ++ [r.event] } rs e d.2
            (fun r h => numbers r (by simp [h])) (by simp; omega)
          simpa [Spec.MacInput.run, good] using next
      | write =>
        obtain ⟨a, b, c⟩ := release_next w s t o f e
        have short : (s.release w).1.waiting.length ≤ s.waiting.length := by
          have := congrArg List.length a
          simp only [List.length_append] at this
          omega
        have next := ih (s.release w).1 records (b.trans e)
          (by simpa [Spec.MacInput.taken] using d) (by rw [c]; exact numbers) (by omega)
        simp only [Spec.MacInput.run, List.append_assoc]
        rw [next, ← List.append_assoc, a]
  · intro editor key h
    simp [keyEvents, typesText, h]

end LeanGtk.Proofs
