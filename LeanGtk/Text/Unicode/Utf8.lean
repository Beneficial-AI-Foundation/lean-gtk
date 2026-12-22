import LeanGtk.Core.Error
import LeanGtk.Core.Fold

/-!
# UTF-8 at the trust boundary (Plan.md §3.4, §3.7, T-1)

The byte fold implements the [WHATWG UTF-8 decoder](https://encoding.spec.whatwg.org/#utf-8-decoder)
in replacement mode. A rejected continuation also enters the lead-byte handler in the same
iteration. The decoder preserves U+FEFF, including at the start of a string.
-/

namespace LeanGtk.Utf8

/-- Ordinary UTF-8 encoding of a Lean string. -/
def encode (s : String) : ByteArray := s.toUTF8

/-- Whether the entire input is a well-formed UTF-8 byte sequence. -/
def validate (bytes : ByteArray) : Bool := bytes.validateUTF8

/-- The text emitted so far and, during a sequence, the accumulated code point, the number
of continuations *after* the next one, and the inclusive bounds for the next byte. -/
inductive State where
  | ready (out : String)
  | pending (out : String) (value more lower upper : Nat)

private def lead (out : String) (n : Nat) : State :=
  if n ≤ 0x7F then .ready (out.push (Char.ofNat n))
  else if 0xC2 ≤ n ∧ n ≤ 0xDF then .pending out (n - 0xC0) 0 0x80 0xBF
  else if 0xE0 ≤ n ∧ n ≤ 0xEF then
    .pending out (n - 0xE0) 1 (if n = 0xE0 then 0xA0 else 0x80)
      (if n = 0xED then 0x9F else 0xBF)
  else if 0xF0 ≤ n ∧ n ≤ 0xF4 then
    .pending out (n - 0xF0) 2 (if n = 0xF0 then 0x90 else 0x80)
      (if n = 0xF4 then 0x8F else 0xBF)
  else .ready (out.push '�')

/-- Consume one byte, reprocessing a rejected continuation after emitting U+FFFD. -/
def step (st : State) (b : UInt8) : State :=
  match st with
  | .ready out => lead out b.toNat
  | .pending out value more lower upper =>
    if lower ≤ b.toNat ∧ b.toNat ≤ upper then
      let next := value * 64 + (b.toNat - 0x80)
      match more with
      | 0 => .ready (out.push (Char.ofNat next))
      | m + 1 => .pending out next m 0x80 0xBF
    else lead (out.push '�') b.toNat

/-- Flush a single replacement if the input ended during a multibyte sequence. -/
def finish : State → String
  | .ready out => out
  | .pending out .. => out.push '�'

/-- Consume a chunk without signaling end-of-input. -/
def feed (st : State) (bytes : ByteArray) : State := Fold.bytes bytes st step

/-- Decode arbitrary bytes, preserving valid scalars and replacing each malformed subpart. -/
def decode (bytes : ByteArray) : String := finish (feed (.ready "") bytes)

/-- Enforce the paragraph limit on both the input and the repaired UTF-8 representation. -/
def decodeParagraph (limits : Limits) (bytes : ByteArray) : Result String := do
  limits.check .paragraphBytes bytes.size
  let s := decode bytes
  limits.check .paragraphBytes s.utf8ByteSize
  return s

private theorem step_encodeChar (c : Char) (out : String) :
    (String.utf8EncodeChar c).foldl step (.ready out) = .ready (out.push c) := by
  have hv := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar, Char.toNat_val] at hv
  unfold String.utf8EncodeChar
  simp only [Char.toNat_val]
  split <;> (try split) <;> (try split)
  all_goals
    simp (disch := first | (repeat' split) <;> omega | fail) only [List.foldl_cons, List.foldl_nil,
      step, lead, UInt8.toNat_ofNat', ite_eq_left, ite_eq_right, Nat.mod_eq_of_lt]
    apply congrArg (fun x => State.ready (out.push x))
    apply Eq.trans _ (Char.ofNat_toNat c)
    apply congrArg Char.ofNat
    omega

private theorem feed_list (cs : List Char) (out : String) :
    feed (.ready out) cs.utf8Encode = .ready (out ++ String.ofList cs) := by
  induction cs generalizing out with
  | nil => simp [List.utf8Encode_nil, feed, Fold.bytes_eq_list_foldl]
  | cons c cs ih =>
    rw [List.utf8Encode_cons, List.utf8Encode_singleton]
    simp only [feed, Fold.bytes_eq_list_foldl, ByteArray.data_append, Array.toList_append,
      List.foldl_append, List.toList_data_toByteArray, step_encodeChar] at *
    rw [ih]
    simp only [String.push_eq_append, String.ofList_cons, String.append_assoc]

/-- All encoded strings are preserved, including embedded NUL, BOM and U+FFFD. -/
theorem decode_encode (s : String) : decode (encode s) = s := by
  rw [decode, encode, String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList, feed_list]
  simp [finish]

/-- Validation succeeds exactly when decoding and re-encoding preserves all bytes. -/
theorem validate_iff (b : ByteArray) : validate b = true ↔ encode (decode b) = b := by
  rw [validate, ByteArray.validateUTF8_eq_true_iff]
  constructor
  · rintro ⟨cs, rfl⟩
    rw [decode, feed_list]
    simp [finish, encode]
  · intro h
    rw [← h, encode, String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList]
    exact ByteArray.isValidUTF8_utf8Encode

/-- Proper prefixes of scalar encodings, with the required next byte interval and
the number of bytes still needed after it. The narrow ranges exclude overlong forms,
surrogates and values above U+10FFFF. -/
inductive Prefix : List UInt8 → Nat → Nat → Nat → Prop where
  | two (b : UInt8) (h : 0xC2 ≤ b.toNat ∧ b.toNat ≤ 0xDF) : Prefix [b] 0x80 0xBF 0
  | three (b : UInt8) (h : 0xE0 ≤ b.toNat ∧ b.toNat ≤ 0xEF) :
      Prefix [b] (if b.toNat = 0xE0 then 0xA0 else 0x80)
        (if b.toNat = 0xED then 0x9F else 0xBF) 1
  | four (b : UInt8) (h : 0xF0 ≤ b.toNat ∧ b.toNat ≤ 0xF4) :
      Prefix [b] (if b.toNat = 0xF0 then 0x90 else 0x80)
        (if b.toNat = 0xF4 then 0x8F else 0xBF) 2
  | extend {p lo hi n} (hp : Prefix p lo hi (n+1)) (b : UInt8)
      (h : lo ≤ b.toNat ∧ b.toNat ≤ hi) : Prefix (p ++ [b]) 0x80 0xBF n

/-- A maximal malformed subpart at the head of an input. The rest begins with the
first excluded byte, which must be processed again as a potential lead byte. -/
inductive Malformed : List UInt8 → List UInt8 → Prop where
  | badLead (b : UInt8) (h : (0x80 ≤ b.toNat ∧ b.toNat ≤ 0xC1) ∨ 0xF5 ≤ b.toNat)
      (rest : List UInt8) : Malformed [b] rest
  | truncated {p lo hi n} (hp : Prefix p lo hi n) : Malformed p []
  | rejected {p lo hi n} (hp : Prefix p lo hi n) (b : UInt8)
      (h : b.toNat < lo ∨ hi < b.toNat) (rest : List UInt8) : Malformed p (b :: rest)

private theorem pending_prefix {p lo hi n} (hp : Prefix p lo hi n) (out : String) :
    ∃ v, p.foldl step (.ready out) = .pending out v n lo hi := by
  induction hp with
  | two b h | three b h | four b h =>
    simp (disch := omega) only [List.foldl_cons, List.foldl_nil, step, lead, ite_eq_left,
      ite_eq_right]
    exact ⟨_, rfl⟩
  | extend hp b h ih =>
    obtain ⟨v, hv⟩ := ih
    rw [List.foldl_append, hv]
    simp only [List.foldl_cons, List.foldl_nil, step, h]
    exact ⟨_, rfl⟩

/-- Every maximal malformed subpart has exactly the effect of a single U+FFFD,
with arbitrary text already emitted and arbitrary remaining input. -/
theorem replace_malformed {p rest} (h : Malformed p rest) (out : String) :
    finish ((p ++ rest).foldl step (.ready out)) =
      finish (rest.foldl step (.ready (out.push '�'))) := by
  rw [List.foldl_append]
  cases h with
  | badLead b hb rest =>
    simp (disch := omega) only [List.foldl_cons, List.foldl_nil, step, lead, ite_eq_right]
  | truncated hp =>
    obtain ⟨_, hv⟩ := pending_prefix hp out
    rw [hv]
    rfl
  | rejected hp b hb rest =>
    obtain ⟨_, hv⟩ := pending_prefix hp out
    rw [hv]
    simp (disch := omega) only [List.foldl_cons, step, ite_eq_right]

/-- Malformed bytes following any valid prefix can be replaced with the UTF-8
encoding of U+FFFD without changing the decoder result. -/
theorem decode_malformed (s : String) {p rest} (h : Malformed p rest) :
    decode (encode s ++ (p ++ rest).toByteArray) =
      decode (encode (s.push '�') ++ rest.toByteArray) := by
  have hf (t : String) : t.toByteArray.data.toList.foldl step (.ready "") = .ready t := by
    have hv := feed_list t.toList ""
    simpa [feed, Fold.bytes_eq_list_foldl] using hv
  simp only [decode, feed, Fold.bytes_eq_list_foldl, encode, String.toUTF8_eq_toByteArray,
    ByteArray.data_append, Array.toList_append, List.toList_data_toByteArray, List.foldl_append,
    hf]
  rw [← List.foldl_append]
  exact replace_malformed h s

private theorem lead_size (out : String) (n : Nat) :
    (finish (lead out n)).utf8ByteSize ≤ out.utf8ByteSize + 3 := by
  have hr : '�'.utf8Size = 3 := by decide
  unfold lead
  split
  · have hs : (Char.ofNat n).utf8Size = 1 := by
      have hv : n.isValidChar := by unfold Nat.isValidChar; omega
      rw [Char.utf8Size_eq_one_iff]
      simp [Char.ofNat, Char.ofNatAux, hv, UInt32.le_iff_toNat_le]
      omega
    simp [finish, hs]
  · repeat' split
    all_goals simp [finish, hr]

private theorem step_size (st : State) (b : UInt8) :
    (finish (step st b)).utf8ByteSize ≤ (finish st).utf8ByteSize + 3 := by
  cases st with
  | ready out => exact lead_size out b.toNat
  | pending out v m lo hi =>
    simp only [step]
    split
    · cases m with
      | zero =>
        simp only [finish, String.utf8ByteSize_push, show '�'.utf8Size = 3 by decide]
        have := Char.utf8Size_le_four (Char.ofNat (v * 64 + (b.toNat - 0x80)))
        omega
      | succ => simp [finish]
    · exact lead_size (out.push '�') b.toNat

/-- Even when every input byte is malformed, repair expands the encoding at most threefold. -/
theorem decode_size (b : ByteArray) : (decode b).utf8ByteSize ≤ 3 * b.size := by
  exact Fold.bytes_induction b (fun i st => (finish st).utf8ByteSize ≤ 3*i)
    (.ready "") step (by decide) (by
      intro i h st hi
      have := step_size st b[i]
      omega)

/-- Both original and repaired paragraph fit the configured limit on success. -/
theorem paragraph_size {lim : Limits} {b : ByteArray} {s : String}
    (h : decodeParagraph lim b = .ok s) :
    b.size ≤ lim.paragraphBytes ∧ s.utf8ByteSize ≤ lim.paragraphBytes ∧ s = decode b := by
  by_cases hi : b.size ≤ lim.paragraphBytes <;>
    by_cases ho : (decode b).utf8ByteSize ≤ lim.paragraphBytes <;>
      simp [decodeParagraph, Limits.check, Limits.get, hi, ho, Bind.bind, Except.bind,
        pure, Except.pure] at h
  exact ⟨hi, h ▸ ho, h.symm⟩

end LeanGtk.Utf8
