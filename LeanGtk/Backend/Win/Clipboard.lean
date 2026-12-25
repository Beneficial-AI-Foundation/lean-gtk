import LeanGtk.Backend.Mac.Pasteboard
import LeanGtk.Core.Utf16

/-! # Text on the Windows clipboard (Plan.md §4.10 B-7, §4.11 C-1; docs/windows.md)

Windows keeps text as UTF-16 with lines that end in CR LF and a zero at the end. The shim adds and
removes the zero. Everything else happens here: a copy gets the line ends of Windows, and a paste
gets the ones of the toolkit. Halves of characters are left out, as for keys.

The permission for a copy is the one of `Mac.Transfer`, which does not depend on the system. The
shim gets its deadline and checks the time again while it holds the clipboard.
-/

namespace LeanGtk.Win.Clipboard

variable {σ μ ε : Type} {lim : Limits}

/-- Append one unit, little endian. -/
def push (b : ByteArray) (u : UInt16) : ByteArray := (b.push u.toUInt8).push (u >>> 8).toUInt8

/-- Line ends for Windows: a line feed gets a carriage return, unless it has one. `previous` is the
character before. -/
def lines (previous : Char) : List Char → List Char
  | [] => []
  | c :: cs =>
    if c = '\n' ∧ previous ≠ '\r' then '\r' :: '\n' :: lines c cs else c :: lines c cs

/-- What a copy of this text puts on the clipboard, without the final zero. -/
def bytes (text : String) : ByteArray := (Utf16.encode (lines ' ' text.toList)).foldl push .empty

private def put (s : ByteArray × Char) (c : Char) : ByteArray × Char :=
  ((Utf16.encodeChar c).foldl push (if c = '\n' ∧ s.2 ≠ '\r' then push s.1 13 else s.1), c)

/-- `bytes` in one pass without lists of the whole text. -/
def bytesFast (text : String) : ByteArray := (text.foldl put (.empty, ' ')).1

private theorem put_lines (cs : List Char) (b : ByteArray) (p : Char) :
    (cs.foldl put (b, p)).1 = (Utf16.encode (lines p cs)).foldl push b := by
  induction cs generalizing b p with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons, put, ih, lines]
    split
    next h =>
      have cr : Utf16.encodeChar '\r' = [13] := by decide
      simp only [Utf16.encode, List.flatMap_cons, List.foldl_append, cr, h.1]
      rfl
    next => simp only [Utf16.encode, List.flatMap_cons, List.foldl_append]

/-- The two agree. -/
@[csimp] theorem bytes_fast : @bytes = @bytesFast := by
  funext text
  rw [bytes, bytesFast, String.foldl_eq_foldl_toList, put_lines]

/-- One unit of a buffer. -/
def unit (b : ByteArray) (i : Nat) : UInt16 :=
  UInt16.ofNat ((b[2 * i]?.getD 0).toNat + 256 * (b[2 * i + 1]?.getD 0).toNat)

/-- Decode a whole buffer of UTF-16. -/
def units (b : ByteArray) : Utf16.State := Utf16.feed {} (Utf16.unitsLE b)

/-- `units` without a list. -/
def unitsFast (b : ByteArray) : Utf16.State :=
  Nat.fold (b.size / 2) (fun i _ s => Utf16.step s (unit b i)) {}

/-- The two agree. -/
@[csimp] theorem units_fast : @units = @unitsFast := by
  funext b
  unfold units unitsFast Utf16.unitsLE Utf16.feed
  generalize b.size / 2 = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.fold_succ, ← ih, List.range_succ]; simp [unit]

/-- Read one character of a text with line ends of Windows. The flag says that a carriage return
waits for what comes after it. -/
def strip (s : String × Bool) (c : Char) : String × Bool :=
  if c = '\n' then (s.1.push '\n', false)
  else
    let out := if s.2 then s.1.push '\r' else s.1
    if c = '\r' then (out, true) else (out.push c, false)

/-- CR LF becomes LF. A carriage return by itself stays. -/
def unix (text : String) : String :=
  let s := text.foldl strip ("", false)
  if s.2 then s.1.push '\r' else s.1

/-- The text that a paste gets from the clipboard's bytes. -/
def text (b : ByteArray) : String := unix (units b).text

private theorem size_push (b : ByteArray) (u : UInt16) : (push b u).size = b.size + 2 := by
  simp [push, ByteArray.size_push]

private theorem get_push (b : ByteArray) (x : UInt8) (i : Nat) :
    (b.push x)[i]? = if i = b.size then some x else b[i]? := by
  rcases b with ⟨a⟩
  show (a.push x)[i]? = if i = a.size then some x else a[i]?
  exact Array.getElem?_push

private theorem unitsLE_push (b : ByteArray) (u : UInt16) (even : b.size % 2 = 0) :
    Utf16.unitsLE (push b u) = Utf16.unitsLE b ++ [u] := by
  have half : (b.size + 2) / 2 = b.size / 2 + 1 := by omega
  have two : 2 * (b.size / 2) = b.size := by omega
  unfold Utf16.unitsLE
  rw [size_push, half, List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [push, get_push, ByteArray.size_push]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp only [List.map_cons, List.map_nil, push, get_push, ByteArray.size_push, two]
    rw [ite_eq_right (by omega)]
    simp only [↓reduceIte]
    congr 1
    apply UInt16.toNat_inj.mp
    have h := u.toNat_lt
    simp only [Option.getD_some, UInt16.toNat_ofNat', UInt16.toNat_toUInt8, UInt16.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]
    have e : UInt16.toNat 8 % 16 = 8 := by decide
    rw [e]
    omega

private theorem unitsLE_pushes (us : List UInt16) (b : ByteArray) (even : b.size % 2 = 0) :
    Utf16.unitsLE (us.foldl push b) = Utf16.unitsLE b ++ us := by
  induction us generalizing b with
  | nil => simp
  | cons u us ih =>
    rw [List.foldl_cons, ih _ (by rw [size_push]; omega), unitsLE_push _ _ even]
    simp

private theorem size_pushes (us : List UInt16) (b : ByteArray) :
    (us.foldl push b).size = b.size + 2 * us.length := by
  induction us generalizing b with
  | nil => rfl
  | cons u us ih => rw [List.foldl_cons, ih, size_push, List.length_cons]; omega

private theorem length_encodeChar (c : Char) : (Utf16.encodeChar c).length ≤ c.utf8Size := by
  have := c.utf8Size_pos
  unfold Utf16.encodeChar
  split
  · simpa
  next h =>
    have big : ¬ c.val ≤ 0xFFFF := fun l => h (Nat.lt_succ_of_le (UInt32.le_iff_toNat_le.mp l))
    have a : ¬ c.val ≤ 0x7F := fun l => big (UInt32.le_trans l (by decide))
    have b : ¬ c.val ≤ 0x7FF := fun l => big (UInt32.le_trans l (by decide))
    simp [Char.utf8Size, a, b, big]

/-- A copy has at most four bytes for each byte of the text. -/
theorem size_bytes (s : String) : (bytes s).size ≤ 4 * s.utf8ByteSize := by
  have grow : ∀ cs p, (Utf16.encode (lines p cs)).length ≤ 2 * (cs.map Char.utf8Size).sum := by
    intro cs
    induction cs with
    | nil => intro p; simp [lines, Utf16.encode]
    | cons c cs ih =>
      intro p
      have t := ih c
      have one := length_encodeChar c
      have pos := c.utf8Size_pos
      rw [lines]
      split
      next h =>
        have cr : (Utf16.encodeChar '\r').length = 1 := by decide
        have lf : (Utf16.encodeChar '\n').length = 1 := by decide
        simp only [Utf16.encode, List.flatMap_cons, List.length_append, List.map_cons,
          List.sum_cons, cr, lf] at t ⊢
        omega
      next =>
        simp only [Utf16.encode, List.flatMap_cons, List.length_append, List.map_cons,
          List.sum_cons] at t ⊢
        omega
  have total : (s.toList.map Char.utf8Size).sum = s.utf8ByteSize := by
    have sum : ∀ cs : List Char, (String.ofList cs).utf8ByteSize = (cs.map Char.utf8Size).sum := by
      intro cs
      induction cs with
      | nil => rfl
      | cons c cs ih =>
        have e : String.ofList (c :: cs) = String.singleton c ++ String.ofList cs := by
          apply String.toList_inj.mp; simp
        rw [e, String.utf8ByteSize_append, ih, String.utf8ByteSize_singleton, List.map_cons, List.sum_cons]
    rw [← sum, String.ofList_toList]
  have g := grow s.toList ' '
  rw [bytes, size_pushes, ← total]
  show 0 + _ ≤ _
  omega

/-- Decoding what a copy writes gives its characters with the line ends of Windows. -/
theorem units_bytes (s : String) : (units (bytes s)).text = String.ofList (lines ' ' s.toList) := by
  have h := Utf16.decode_encode (lines ' ' s.toList) [] _ (List.nil_append _)
  have e : Utf16.unitsLE (bytes s) = Utf16.encode (lines ' ' s.toList) := by
    rw [bytes, unitsLE_pushes _ _ rfl]
    rfl
  rw [units, e]
  exact congrArg Utf16.State.text h

private theorem strip_lines (cs : List Char) (p : Char) (o : String) (hp : p ≠ '\r')
    (h : '\r' ∉ cs) : (lines p cs).foldl strip (o, false) = (o ++ String.ofList cs, false) := by
  induction cs generalizing p o with
  | nil => simp [lines]
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at h
    have hc : c ≠ '\r' := fun e => h.1 e.symm
    have grow : o.push c ++ String.ofList cs = o ++ String.ofList (c :: cs) := by
      apply String.toList_inj.mp; simp
    by_cases n : c = '\n'
    · subst n
      simp only [lines, ne_eq, hp, not_false_eq_true, and_self, ↓reduceIte, List.foldl_cons]
      have a : strip (strip (o, false) '\r') '\n' = (o.push '\n', false) := by simp [strip]
      rw [a, ih _ _ (by decide) h.2, grow]
    · simp only [lines, n, false_and, ↓reduceIte, List.foldl_cons]
      have a : strip (o, false) c = (o.push c, false) := by simp [strip, n, hc]
      rw [a, ih _ _ hc h.2, grow]

/-- A text without carriage returns comes back as it was copied. -/
theorem text_bytes (s : String) (h : '\r' ∉ s.toList) : text (bytes s) = s := by
  rw [text, units_bytes, unix, String.foldl_eq_foldl_toList, String.toList_ofList,
    strip_lines _ _ _ (by decide) h]
  simp

/-- Check a copy just before it is handed to the shim: the command was accepted for this user
input, the input is still recent, and the text is small enough and has no zero, at which Windows
would cut it. The result is what the clipboard gets and the last moment for it. -/
def prepare (c : Mac.Transfer.Clock lim) (r : Commands.Receipt μ ε) (act : UserActivation)
    (value : String) : Result (ByteArray × UInt64) := do
  Mac.Transfer.check lim .clipboard value.utf8ByteSize
  if value.contains (Char.ofNat 0) then
    throw (.invalidArgument "a zero character cannot go to the Windows clipboard")
  let deadline ← c.authorize r act (.clipboardWrite value)
  return (bytes value, deadline)

/-- A checked copy comes from a real, recent user input and carries exactly its text. -/
theorem prepare_ok (c : Mac.Transfer.Clock lim) (r : Commands.Receipt μ ε) (act : UserActivation)
    (value : String) (out : ByteArray × UInt64) (ok : prepare c r act value = .ok out) :
    out.1 = bytes value ∧ ∃ time, c.ledger.Recorded act time ∧ time ≤ c.ledger.now ∧
      c.ledger.now ≤ time + lim.activationWindow ∧
      out.2.toNat = c.epoch + (time + lim.activationWindow) := by
  simp only [prepare, bind, Except.bind, pure, Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  next found =>
    cases ok
    exact ⟨rfl, c.authorize_recorded r act _ _ found⟩

/-- The most bytes that a paste asks for. Every text within the limit fits, also if it consists of
line ends. -/
def most (lim : Limits) : Nat := 4 * min lim.clipboard Limits.default.clipboard

/-- The text of a paste, if it is within the limits. The shim returns two bytes more than `most`
when there is more. -/
def paste (lim : Limits) (b : ByteArray) : Result String := do
  if b.size > most lim then throw (.limitExceeded .clipboard b.size (most lim))
  let value := text b
  Mac.Transfer.check lim .clipboard value.utf8ByteSize
  return value

end LeanGtk.Win.Clipboard
