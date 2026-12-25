/-! # UTF-16 in pieces (Plan.md §4.10 B-1, B-6; docs/windows.md)

Windows hands out text as 16-bit units and does not promise that surrogates come in pairs. A
character outside the basic plane may even arrive in two key presses. So the decoder keeps at
most one high surrogate between calls. It never fails: a half without its partner is left out
and counted.
-/

namespace LeanGtk.Utf16

/-- The first half of a pair. -/
def isHigh (u : UInt16) : Bool := 0xD800 ≤ u.toNat && u.toNat < 0xDC00

/-- The second half of a pair. -/
def isLow (u : UInt16) : Bool := 0xDC00 ≤ u.toNat && u.toNat < 0xE000

/-- The character of a high and a low surrogate. -/
def pair (high low : UInt16) : Char :=
  Char.ofNat (0x10000 + 1024 * (high.toNat - 0xD800) + (low.toNat - 0xDC00))

/-- What has been read so far. -/
structure State where
  /-- The complete characters. -/
  text : String := ""
  /-- A high surrogate whose partner may still come. -/
  high : Option UInt16 := none
  /-- How many halves had no partner. -/
  dropped : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- 1 if a half is waiting, otherwise 0. -/
def State.waiting (s : State) : Nat := if s.high.isSome then 1 else 0

/-- Read one unit. -/
def step (s : State) (u : UInt16) : State :=
  if isHigh u then {s with high := some u, dropped := s.dropped + s.waiting}
  else if isLow u then
    match s.high with
    | some h => {s with text := s.text.push (pair h u), high := none}
    | none => {s with dropped := s.dropped + 1}
  else {text := s.text.push (Char.ofNat u.toNat), high := none, dropped := s.dropped + s.waiting}

/-- Read units in order. -/
def feed (s : State) (us : List UInt16) : State := us.foldl step s

/-- The units of one character. -/
def encodeChar (c : Char) : List UInt16 :=
  if c.toNat < 0x10000 then [UInt16.ofNat c.toNat]
  else [UInt16.ofNat (0xD800 + (c.toNat - 0x10000) / 1024),
    UInt16.ofNat (0xDC00 + (c.toNat - 0x10000) % 1024)]

/-- The units of a list of characters. -/
def encode (cs : List Char) : List UInt16 := cs.flatMap encodeChar

/-- Cutting the units anywhere changes nothing. -/
theorem feed_append (s : State) (us vs : List UInt16) :
    feed s (us ++ vs) = feed (feed s us) vs := List.foldl_append

private theorem valid (c : Char) : c.toNat < 0xD800 ∨ (0xDFFF < c.toNat ∧ c.toNat < 0x110000) := by
  have h := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at h
  exact h

private theorem step_small (s : State) (c : Char) (h : s.high = none) (small : c.toNat < 0x10000) :
    step s (UInt16.ofNat c.toNat) = {s with text := s.text.push c} := by
  have hv := valid c
  have hn : (UInt16.ofNat c.toNat).toNat = c.toNat := by
    simp only [UInt16.toNat_ofNat']; omega
  generalize UInt16.ofNat c.toNat = u at hn ⊢
  have h1 : isHigh u = false := by
    simp only [isHigh, hn, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have h2 : isLow u = false := by
    simp only [isLow, hn, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  unfold step
  rw [h1, h2, hn, Char.ofNat_toNat]
  cases s
  cases h
  rfl

private theorem step_pair (s : State) (x y : UInt16) (h : s.high = none) (h1 : isHigh x = true)
    (h2 : isHigh y = false) (h3 : isLow y = true) :
    step (step s x) y = {s with text := s.text.push (pair x y)} := by
  cases s
  cases h
  simp [step, h1, h2, h3, State.waiting]

/-- The two halves of a number from 0 to 2²⁰ - 1, as units. -/
private theorem halves (n : Nat) (h : n < 1024 * 1024) :
    (UInt16.ofNat (0xD800 + n / 1024)).toNat = 0xD800 + n / 1024 ∧
      (UInt16.ofNat (0xDC00 + n % 1024)).toNat = 0xDC00 + n % 1024 := by
  simp only [UInt16.toNat_ofNat']; omega

private theorem step_large (s : State) (c : Char) (h : s.high = none) (large : 0x10000 ≤ c.toNat) :
    step (step s (UInt16.ofNat (0xD800 + (c.toNat - 0x10000) / 1024)))
      (UInt16.ofNat (0xDC00 + (c.toNat - 0x10000) % 1024)) = {s with text := s.text.push c} := by
  have hv := valid c
  obtain ⟨a, b⟩ := halves (c.toNat - 0x10000) (by omega)
  generalize UInt16.ofNat (0xD800 + (c.toNat - 0x10000) / 1024) = x at a ⊢
  generalize UInt16.ofNat (0xDC00 + (c.toNat - 0x10000) % 1024) = y at b ⊢
  have h1 : isHigh x = true := by
    simp only [isHigh, a, Bool.and_eq_true, decide_eq_true_eq]; omega
  have h2 : isHigh y = false := by
    simp only [isHigh, b, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have h3 : isLow y = true := by
    simp only [isLow, b, Bool.and_eq_true, decide_eq_true_eq]; omega
  have value : 0x10000 + 1024 * (x.toNat - 0xD800) + (y.toNat - 0xDC00) = c.toNat := by omega
  have whole : pair x y = c := by
    unfold pair
    rw [value, Char.ofNat_toNat]
  rw [step_pair s x y h h1 h2 h3, whole]

private theorem step_char (s : State) (c : Char) (h : s.high = none) :
    feed s (encodeChar c) = {s with text := s.text.push c} := by
  unfold encodeChar feed
  split
  next small => exact step_small s c h small
  next large =>
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil]
    exact step_large s c h (Nat.le_of_not_lt large)

/-- Reading what `encode` wrote gives the characters back and leaves nothing over. -/
theorem feed_encode (s : State) (cs : List Char) (h : s.high = none) :
    feed s (encode cs) = {s with text := cs.foldl String.push s.text} := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [encode, List.flatMap_cons, feed_append, step_char s c h]
    exact ih _ h

private theorem size_push (s : String) (c : Char) :
    (s.push c).utf8ByteSize ≤ s.utf8ByteSize + 4 := by
  have h := Char.utf8Size_le_four c
  simp only [String.utf8ByteSize_push]; omega

private theorem size_push_small (s : String) (n : Nat) (h : n < 0x10000) :
    (s.push (Char.ofNat n)).utf8ByteSize ≤ s.utf8ByteSize + 3 := by
  have small : (Char.ofNat n).utf8Size ≤ 3 := by
    have le : (Char.ofNat n).toNat ≤ 0xFFFF := by
      unfold Char.ofNat
      split
      · simp only [Char.ofNatAux, Char.toNat]
        simp only [UInt32.toNat, BitVec.toNat_ofNatLT]; omega
      · decide
    have le' : (Char.ofNat n).val ≤ 0xFFFF := by
      rw [UInt32.le_iff_toNat_le]; exact le
    unfold Char.utf8Size
    dsimp only
    repeat' split
    all_goals first | omega | exact absurd le' (by assumption)
  rw [String.utf8ByteSize_push]
  exact Nat.add_le_add_left small _

private theorem step_size (s : State) (u : UInt16) :
    (step s u).text.utf8ByteSize + 3 * (step s u).waiting ≤
      s.text.utf8ByteSize + 3 * s.waiting + 3 := by
  unfold step
  split
  · simp only [State.waiting, Option.isSome_some, ↓reduceIte]; omega
  · split
    · split
      next h e =>
        have := size_push s.text (pair h u)
        simp only [State.waiting, e, Option.isSome_some, Option.isSome_none, ↓reduceIte,
          Bool.false_eq_true]; omega
      · simp only [State.waiting]; omega
    · have := size_push_small s.text u.toNat (UInt16.toNat_lt u)
      simp only [State.waiting, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; omega

private theorem push_all (s : String) (cs : List Char) :
    cs.foldl String.push s = s ++ String.ofList cs := by
  induction cs generalizing s with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, ih, ← String.toList_inj]; simp

/-- Text that was encoded and then cut into two pieces anywhere comes back whole. -/
theorem decode_encode (cs : List Char) (us vs : List UInt16) (h : us ++ vs = encode cs) :
    feed (feed {} us) vs = {text := String.ofList cs} := by
  rw [← feed_append, h, feed_encode _ _ rfl, push_all]; simp

/-- The text grows by at most three bytes for each unit, and three for a half that waited. -/
theorem feed_size (s : State) (us : List UInt16) :
    (feed s us).text.utf8ByteSize + 3 * (feed s us).waiting ≤
      s.text.utf8ByteSize + 3 * s.waiting + 3 * us.length := by
  induction us generalizing s with
  | nil => simp [feed]
  | cons u us ih =>
    have a := ih (step s u)
    have b := step_size s u
    simp only [feed, List.foldl, List.length_cons] at a ⊢
    omega

private theorem step_split (s : State) (u : UInt16) :
    (step s u).high = (step {high := s.high} u).high ∧
      (step s u).text = s.text ++ (step {high := s.high} u).text := by
  unfold step
  split
  · simp
  · split
    · cases s.high <;> simp
    · simp

/-- What the units add to the text depends only on the half that waited. So a caller may take the
text away between calls and keep the half. -/
theorem feed_split (s : State) (us : List UInt16) :
    (feed s us).high = (feed {high := s.high} us).high ∧
      (feed s us).text = s.text ++ (feed {high := s.high} us).text := by
  induction us generalizing s with
  | nil => simp [feed]
  | cons u us ih =>
    have a := ih (step s u)
    have b := ih (step {high := s.high} u)
    have c := step_split s u
    simp only [feed, List.foldl_cons] at a b ⊢
    rw [a.1, a.2, b.1, b.2, c.1, c.2, String.append_assoc]
    exact ⟨rfl, rfl⟩

/-- The units in little-endian bytes. A last odd byte is ignored. -/
def unitsLE (b : ByteArray) : List UInt16 :=
  (List.range (b.size / 2)).map fun i =>
    UInt16.ofNat ((b[2 * i]?.getD 0).toNat + 256 * (b[2 * i + 1]?.getD 0).toNat)

/-- One unit for two bytes. -/
theorem unitsLE_length (b : ByteArray) : (unitsLE b).length = b.size / 2 := by
  simp [unitsLE]

end LeanGtk.Utf16
