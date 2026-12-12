import LeanGtk.Core.Bytes.Reader
import LeanGtk.Core.Bytes.Writer

/-!
# Lemmas for the byte cursor

Proofs for `Core/Bytes/Reader.lean` and `Core/Bytes/Writer.lean` (Plan.md §3.4, §3.7;
S-1, S-3, S-6 of §4.1; the basis for B-1 decoders):

* **Totality and progress.** Each read succeeds exactly when enough bytes remain
  (`Reader.take_isOk_iff`, `u16be_isOk_iff`, …); a successful read of `k` bytes is a
  `Reader.Step r k r'`: same bytes, same window end, same source, `pos` advanced by exactly
  `k`, so `remaining` drops by exactly `k` (`Step.remaining`).
* **Bounds.** Reads never look outside the window `[pos, stop)`: readers that agree on their
  window (`Reader.Agree`) give the same result (`Reader.SameResult`; `u16be_agree`, …).
  Sub-readers of `slice` lie inside the parent window (`slice_ok`).
* **Padding.** `align` and `Writer.align` land on a multiple of `k` (`align_ok`,
  `Writer.size_align`).
* **Round trip.** Reading back what a `Writer` wrote gives the value written, for every width,
  endianness and signedness (`u16be_write`, `i32le_write`, …), also when more bytes follow:
  the hypothesis is only that the reader's bytes extend the writer
  (`Writer.Extends`), which every later write preserves (`Writer.extends_u16be`, …,
  `Writer.Extends.trans`).
-/

set_option linter.unusedSimpArgs false

namespace LeanGtk
namespace Bytes

/-! ## `ByteArray` helpers -/

/-- Indexing after `push`. -/
theorem getElem?_push (b : ByteArray) (x : UInt8) (i : Nat) :
    (b.push x)[i]? = if i < b.size then b[i]? else if i = b.size then some x else none := by
  simp only [getElem?_def, ByteArray.size_push, ByteArray.getElem_eq_getElem_data]
  by_cases h1 : i < b.size
  · simp [h1, Nat.lt_succ_of_lt h1]
    show (b.data.push x)[i]'_ = _
    rw [Array.getElem_push]; simp [h1]
  · by_cases h2 : i = b.size
    · subst h2; simp
      show (b.data.push x)[b.size]'_ = _
      rw [Array.getElem_push]; simp
    · simp [h1, h2]; omega

/-- `padTo p k` is less than `k` and lands on a multiple of `k` (for `k > 0`). -/
theorem Reader.padTo_spec (p k : Nat) (hk : 0 < k) : padTo p k < k ∧ (p + padTo p k) % k = 0 := by
  unfold padTo
  have hne : ¬ k = 0 := by omega
  simp only [hne, ite_false]
  have hm := Nat.mod_lt p hk
  have hd := Nat.div_add_mod p k
  refine ⟨Nat.mod_lt _ hk, ?_⟩
  by_cases h0 : p % k = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, h0]
  · have : (k - p % k) % k = k - p % k := Nat.mod_eq_of_lt (by omega)
    rw [this]
    have : p + (k - p % k) = k * (p / k + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [this, Nat.mul_mod_right]

namespace Writer

/-- `u8` appends one byte. -/
theorem size_u8 (w : Writer) (x : UInt8) : (w.u8 x).size = w.size + 1 := ByteArray.size_push

/-- Indexing after `u8`. -/
theorem getElem?_u8 (w : Writer) (x : UInt8) (i : Nat) :
    (w.u8 x).bytes[i]? =
      if i < w.size then w.bytes[i]? else if i = w.size then some x else none :=
  getElem?_push _ _ _

/-- `b` extends what `w` wrote: it is at least as long and agrees on `w`'s bytes. -/
def Extends (w : Writer) (b : ByteArray) : Prop :=
  w.size ≤ b.size ∧ ∀ i, i < w.size → b[i]? = w.bytes[i]?

/-- A writer's bytes extend it. -/
theorem Extends.refl (w : Writer) : w.Extends w.bytes := ⟨Nat.le_refl _, fun _ _ => rfl⟩

/-- Extension is transitive. -/
theorem Extends.trans {w w' : Writer} {b : ByteArray} (h₁ : w.Extends w'.bytes)
    (h₂ : w'.Extends b) : w.Extends b :=
  ⟨Nat.le_trans h₁.1 h₂.1, fun i hi => by
    rw [h₂.2 i (Nat.lt_of_lt_of_le hi h₁.1), h₁.2 i hi]⟩

/-- `u8` keeps earlier bytes. -/
theorem extends_u8 (w : Writer) (x : UInt8) : w.Extends (w.u8 x).bytes :=
  ⟨by show w.size ≤ (w.u8 x).size; rw [size_u8]; omega,
   fun i hi => by simp [getElem?_u8, hi]⟩

/-- `u16be` appends exactly 2 byte(s). -/
theorem size_u16be (w : Writer) (x : UInt16) : (w.u16be x).size = w.size + 2 := by
  simp [u16be, u16be, u16le, u32be, u32le, size_u8]

/-- `u16be` keeps earlier bytes. -/
theorem extends_u16be (w : Writer) (x : UInt16) : w.Extends (w.u16be x).bytes := by
  simp only [u16be, u16be, u16le, u32be, u32le]
  repeat (first | exact extends_u8 _ _ | refine Extends.trans ?_ (extends_u8 _ _))

/-- `u16le` appends exactly 2 byte(s). -/
theorem size_u16le (w : Writer) (x : UInt16) : (w.u16le x).size = w.size + 2 := by
  simp [u16le, u16be, u16le, u32be, u32le, size_u8]

/-- `u16le` keeps earlier bytes. -/
theorem extends_u16le (w : Writer) (x : UInt16) : w.Extends (w.u16le x).bytes := by
  simp only [u16le, u16be, u16le, u32be, u32le]
  repeat (first | exact extends_u8 _ _ | refine Extends.trans ?_ (extends_u8 _ _))

/-- `u32be` appends exactly 4 byte(s). -/
theorem size_u32be (w : Writer) (x : UInt32) : (w.u32be x).size = w.size + 4 := by
  simp [u32be, u16be, u16le, u32be, u32le, size_u8]

/-- `u32be` keeps earlier bytes. -/
theorem extends_u32be (w : Writer) (x : UInt32) : w.Extends (w.u32be x).bytes := by
  simp only [u32be, u16be, u16le, u32be, u32le]
  repeat (first | exact extends_u8 _ _ | refine Extends.trans ?_ (extends_u8 _ _))

/-- `u32le` appends exactly 4 byte(s). -/
theorem size_u32le (w : Writer) (x : UInt32) : (w.u32le x).size = w.size + 4 := by
  simp [u32le, u16be, u16le, u32be, u32le, size_u8]

/-- `u32le` keeps earlier bytes. -/
theorem extends_u32le (w : Writer) (x : UInt32) : w.Extends (w.u32le x).bytes := by
  simp only [u32le, u16be, u16le, u32be, u32le]
  repeat (first | exact extends_u8 _ _ | refine Extends.trans ?_ (extends_u8 _ _))

/-- `i8` appends exactly 1 byte(s). -/
theorem size_i8 (w : Writer) (x : Int8) : (w.i8 x).size = w.size + 1 := by
  simp [i8, u16be, u16le, u32be, u32le, size_u8]

/-- `i8` keeps earlier bytes. -/
theorem extends_i8 (w : Writer) (x : Int8) : w.Extends (w.i8 x).bytes := by
  simp only [i8, u16be, u16le, u32be, u32le]
  repeat (first | exact extends_u8 _ _ | refine Extends.trans ?_ (extends_u8 _ _))

/-- `i16be` appends exactly 2 byte(s). -/
theorem size_i16be (w : Writer) (x : Int16) : (w.i16be x).size = w.size + 2 := by
  simp [i16be, u16be, u16le, u32be, u32le, size_u8]

/-- `i16be` keeps earlier bytes. -/
theorem extends_i16be (w : Writer) (x : Int16) : w.Extends (w.i16be x).bytes := by
  simp only [i16be, u16be, u16le, u32be, u32le]
  repeat (first | exact extends_u8 _ _ | refine Extends.trans ?_ (extends_u8 _ _))

/-- `i16le` appends exactly 2 byte(s). -/
theorem size_i16le (w : Writer) (x : Int16) : (w.i16le x).size = w.size + 2 := by
  simp [i16le, u16be, u16le, u32be, u32le, size_u8]

/-- `i16le` keeps earlier bytes. -/
theorem extends_i16le (w : Writer) (x : Int16) : w.Extends (w.i16le x).bytes := by
  simp only [i16le, u16be, u16le, u32be, u32le]
  repeat (first | exact extends_u8 _ _ | refine Extends.trans ?_ (extends_u8 _ _))

/-- `i32be` appends exactly 4 byte(s). -/
theorem size_i32be (w : Writer) (x : Int32) : (w.i32be x).size = w.size + 4 := by
  simp [i32be, u16be, u16le, u32be, u32le, size_u8]

/-- `i32be` keeps earlier bytes. -/
theorem extends_i32be (w : Writer) (x : Int32) : w.Extends (w.i32be x).bytes := by
  simp only [i32be, u16be, u16le, u32be, u32le]
  repeat (first | exact extends_u8 _ _ | refine Extends.trans ?_ (extends_u8 _ _))

/-- `i32le` appends exactly 4 byte(s). -/
theorem size_i32le (w : Writer) (x : Int32) : (w.i32le x).size = w.size + 4 := by
  simp [i32le, u16be, u16le, u32be, u32le, size_u8]

/-- `i32le` keeps earlier bytes. -/
theorem extends_i32le (w : Writer) (x : Int32) : w.Extends (w.i32le x).bytes := by
  simp only [i32le, u16be, u16le, u32be, u32le]
  repeat (first | exact extends_u8 _ _ | refine Extends.trans ?_ (extends_u8 _ _))

/-- `zeros n` appends exactly `n` bytes and keeps earlier ones. -/
theorem zeros_spec (w : Writer) (n : Nat) :
    (w.zeros n).size = w.size + n ∧ w.Extends (w.zeros n).bytes := by
  unfold zeros
  refine Fold.range_induction (fun i (acc : Writer) => acc.size = w.size + i ∧ w.Extends acc.bytes)
    (Nat.zero_le n) w _ ⟨rfl, Extends.refl w⟩ ?_
  intro i acc _ _ ⟨hs, he⟩
  exact ⟨by rw [size_u8, hs]; omega, he.trans (extends_u8 acc 0)⟩

/-- `align k` pads to a multiple of `k` (for `k > 0`) with fewer than `k` bytes and keeps
earlier bytes. -/
theorem align_spec (w : Writer) (k : Nat) (hk : 0 < k) :
    (w.align k).size % k = 0 ∧ (w.align k).size < w.size + k ∧ w.Extends (w.align k).bytes := by
  have hz := zeros_spec w (padTo w.size k)
  have hp := Reader.padTo_spec w.size k hk
  have hpe : padTo w.size k = Reader.padTo w.size k := rfl
  rw [hpe] at hz
  unfold align
  rw [hpe]
  exact ⟨by rw [hz.1]; exact hp.2, by rw [hz.1]; omega, hz.2⟩

/-- `append b` appends exactly the bytes of `b` and keeps earlier ones. -/
theorem append_spec (w : Writer) (b : ByteArray) :
    (w.append b).size = w.size + b.size ∧ w.Extends (w.append b).bytes ∧
      ∀ j, j < b.size → (w.append b).bytes[w.size + j]? = b[j]? := by
  unfold append
  refine Fold.bytes_induction b
    (fun i (acc : Writer) => acc.size = w.size + i ∧ w.Extends acc.bytes ∧
      ∀ j, j < i → acc.bytes[w.size + j]? = b[j]?)
    w _ ⟨rfl, Extends.refl w, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_
  intro i hi acc ⟨hs, he, hc⟩
  refine ⟨by rw [size_u8, hs]; omega, he.trans (extends_u8 acc _), fun j hj => ?_⟩
  rw [getElem?_u8]
  by_cases hji : j < i
  · have h1 : w.size + j < acc.size := by omega
    simp [h1, hc j hji]
  · have : j = i := by omega
    subst this
    have h1 : ¬ w.size + j < acc.size := by omega
    have h2 : w.size + j = acc.size := by omega
    simp [h1, h2, getElem?_def, hi]

end Writer

namespace Reader

/-! ## Progress -/

/-- `r'` is `r` advanced by exactly `k` bytes: same bytes, window end and source. -/
structure Step (r : Reader) (k : Nat) (r' : Reader) : Prop where
  /-- The bytes are unchanged. -/
  bytes : r'.bytes = r.bytes
  /-- The position advanced by exactly `k`. -/
  pos : r'.pos = r.pos + k
  /-- The window end is unchanged. -/
  stop : r'.stop = r.stop
  /-- The source name is unchanged. -/
  source : r'.source = r.source

/-- After a step of `k`, `k` bytes were available and `remaining` dropped by exactly `k`. -/
theorem Step.remaining {r r' : Reader} {k : Nat} (h : Step r k r') :
    k ≤ r.remaining ∧ r'.remaining = r.remaining - k := by
  have := r'.pos_le_stop
  unfold Reader.remaining; rw [h.pos, h.stop] at *; omega

/-- `advance` is a step. -/
theorem step_advance (r : Reader) (k : Nat) (h : r.pos + k ≤ r.stop) :
    Step r k (r.advance k h) := ⟨rfl, rfl, rfl, rfl⟩

/-- `take` when `k` bytes remain. -/
theorem take_pos {α : Type} (r : Reader) (k : Nat) (f : (s : Reader) → s.pos + k ≤ s.stop → α)
    (h : r.pos + k ≤ r.stop) : r.take k f = .ok (f r h, r.advance k h) := by
  unfold take; exact dite_eq_left_of_eq_true (eq_true h)

/-- `take` when fewer than `k` bytes remain. -/
theorem take_neg {α : Type} (r : Reader) (k : Nat) (f : (s : Reader) → s.pos + k ≤ s.stop → α)
    (h : ¬ r.pos + k ≤ r.stop) : r.take k f = .error (r.eof k) := by
  unfold take; exact dite_eq_right_iff.mpr (fun h' => absurd h' h)

/-- Progress: a successful `take k` is a step of exactly `k`. -/
theorem take_step {α : Type} {r r' : Reader} {k : Nat}
    {f : (s : Reader) → s.pos + k ≤ s.stop → α} {v : α}
    (he : r.take k f = .ok (v, r')) : Step r k r' := by
  by_cases h : r.pos + k ≤ r.stop
  · rw [take_pos r k f h] at he
    cases he; exact step_advance r k h
  · rw [take_neg r k f h] at he; cases he

/-- Totality: `take k` succeeds exactly when at least `k` bytes remain. -/
theorem take_isOk_iff {α : Type} (r : Reader) (k : Nat)
    (f : (s : Reader) → s.pos + k ≤ s.stop → α) :
    (r.take k f).isOk = true ↔ k ≤ r.remaining := by
  have := r.pos_le_stop
  unfold remaining
  by_cases h : r.pos + k ≤ r.stop
  · rw [take_pos r k f h]; simp [Except.isOk, Except.toBool]; omega
  · rw [take_neg r k f h]; simp [Except.isOk, Except.toBool]; omega

/-- A failed `take k` reports the end of input at the current absolute offset. -/
theorem take_eq_error {α : Type} {r : Reader} {k : Nat}
    {f : (s : Reader) → s.pos + k ≤ s.stop → α} {e : Error}
    (he : r.take k f = .error e) : e = r.eof k ∧ r.remaining < k := by
  have := r.pos_le_stop
  unfold remaining
  by_cases h : r.pos + k ≤ r.stop
  · rw [take_pos r k f h] at he; cases he
  · rw [take_neg r k f h] at he; cases he; exact ⟨rfl, by omega⟩

/-! ## Bounds: reads look only inside the window -/

/-- Two readers agree on their windows: same source, position and end, and the same bytes
at every offset in `[pos, stop)`. Bytes outside the window may differ. -/
def Agree (r s : Reader) : Prop :=
  r.source = s.source ∧ r.pos = s.pos ∧ r.stop = s.stop ∧
    ∀ i, r.pos ≤ i → i < r.stop → r.bytes[i]? = s.bytes[i]?

/-- A reader agrees with itself. -/
theorem Agree.refl (r : Reader) : Agree r r := ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

/-- Two read results are the same up to bytes outside the window: equal errors, or equal
values with agreeing readers. -/
def SameResult {α : Type} : Result (α × Reader) → Result (α × Reader) → Prop
  | .ok (x, r), .ok (y, s) => x = y ∧ Agree r s
  | .error e, .error e' => e = e'
  | _, _ => False

/-- Agreeing readers have the same bytes in the window. -/
theorem byte_agree {r s : Reader} (ha : Agree r s) (i : Nat) (h : r.pos + i < r.stop) :
    r.byte i h = s.byte i (by rw [← ha.2.1, ← ha.2.2.1]; exact h) := by
  obtain ⟨_, hpos, _, hb⟩ := ha
  have e := hb (r.pos + i) (Nat.le_add_right _ _) h
  unfold byte
  have h1 : r.pos + i < r.bytes.size := Nat.lt_of_lt_of_le h r.stop_le_size
  have h2 : s.pos + i < s.bytes.size := by
    have := s.stop_le_size; have := r.stop_le_size; omega
  have h2' : r.pos + i < s.bytes.size := by rw [hpos]; exact h2
  simp only [getElem?_def, h1, h2', dite_true, Option.some.injEq] at e
  rw [e]; simp [hpos]

/-- Bounds for `take`: if `f` reads only the window, agreeing readers give the same result. -/
theorem take_agree {α : Type} {r s : Reader} {k : Nat}
    {f : (s : Reader) → s.pos + k ≤ s.stop → α}
    (hf : ∀ r s (h₁ : r.pos + k ≤ r.stop) (h₂ : s.pos + k ≤ s.stop), Agree r s → f r h₁ = f s h₂)
    (ha : Agree r s) : SameResult (r.take k f) (s.take k f) := by
  obtain ⟨hsrc, hpos, hstop, hb⟩ := ha
  by_cases h : r.pos + k ≤ r.stop
  · have h' : s.pos + k ≤ s.stop := by rw [← hpos, ← hstop]; exact h
    rw [take_pos r k f h, take_pos s k f h']
    refine ⟨hf r s h h' ⟨hsrc, hpos, hstop, hb⟩, hsrc, ?_, hstop, ?_⟩
    · simp [advance, hpos]
    · intro i h1 h2; exact hb i (by simp [advance] at h1; omega) h2
  · have h' : ¬ s.pos + k ≤ s.stop := by rw [← hpos, ← hstop]; exact h
    rw [take_neg r k f h, take_neg s k f h']
    simp [SameResult, eof, remaining, hsrc, hpos, hstop]

/-! ## Per-read progress, totality and bounds -/
/-- Progress: a successful `u8` advances by exactly 1 byte(s). -/
theorem u8_step {r r' : Reader} {v : UInt8} (he : r.u8 = .ok (v, r')) : Step r 1 r' :=
  take_step he

/-- Totality: `u8` succeeds exactly when at least 1 byte(s) remain. -/
theorem u8_isOk_iff (r : Reader) : r.u8.isOk = true ↔ 1 ≤ r.remaining :=
  take_isOk_iff r 1 _

/-- Bounds: `u8` reads only inside the window. -/
theorem u8_agree {r s : Reader} (ha : Agree r s) : SameResult r.u8 s.u8 :=
  take_agree (fun _ _ _ _ h => by simp only [be16, le16, be32, le32, byte_agree h]) ha

/-- Progress: a successful `u16be` advances by exactly 2 byte(s). -/
theorem u16be_step {r r' : Reader} {v : UInt16} (he : r.u16be = .ok (v, r')) : Step r 2 r' :=
  take_step he

/-- Totality: `u16be` succeeds exactly when at least 2 byte(s) remain. -/
theorem u16be_isOk_iff (r : Reader) : r.u16be.isOk = true ↔ 2 ≤ r.remaining :=
  take_isOk_iff r 2 _

/-- Bounds: `u16be` reads only inside the window. -/
theorem u16be_agree {r s : Reader} (ha : Agree r s) : SameResult r.u16be s.u16be :=
  take_agree (fun _ _ _ _ h => by simp only [be16, le16, be32, le32, byte_agree h]) ha

/-- Progress: a successful `u16le` advances by exactly 2 byte(s). -/
theorem u16le_step {r r' : Reader} {v : UInt16} (he : r.u16le = .ok (v, r')) : Step r 2 r' :=
  take_step he

/-- Totality: `u16le` succeeds exactly when at least 2 byte(s) remain. -/
theorem u16le_isOk_iff (r : Reader) : r.u16le.isOk = true ↔ 2 ≤ r.remaining :=
  take_isOk_iff r 2 _

/-- Bounds: `u16le` reads only inside the window. -/
theorem u16le_agree {r s : Reader} (ha : Agree r s) : SameResult r.u16le s.u16le :=
  take_agree (fun _ _ _ _ h => by simp only [be16, le16, be32, le32, byte_agree h]) ha

/-- Progress: a successful `u32be` advances by exactly 4 byte(s). -/
theorem u32be_step {r r' : Reader} {v : UInt32} (he : r.u32be = .ok (v, r')) : Step r 4 r' :=
  take_step he

/-- Totality: `u32be` succeeds exactly when at least 4 byte(s) remain. -/
theorem u32be_isOk_iff (r : Reader) : r.u32be.isOk = true ↔ 4 ≤ r.remaining :=
  take_isOk_iff r 4 _

/-- Bounds: `u32be` reads only inside the window. -/
theorem u32be_agree {r s : Reader} (ha : Agree r s) : SameResult r.u32be s.u32be :=
  take_agree (fun _ _ _ _ h => by simp only [be16, le16, be32, le32, byte_agree h]) ha

/-- Progress: a successful `u32le` advances by exactly 4 byte(s). -/
theorem u32le_step {r r' : Reader} {v : UInt32} (he : r.u32le = .ok (v, r')) : Step r 4 r' :=
  take_step he

/-- Totality: `u32le` succeeds exactly when at least 4 byte(s) remain. -/
theorem u32le_isOk_iff (r : Reader) : r.u32le.isOk = true ↔ 4 ≤ r.remaining :=
  take_isOk_iff r 4 _

/-- Bounds: `u32le` reads only inside the window. -/
theorem u32le_agree {r s : Reader} (ha : Agree r s) : SameResult r.u32le s.u32le :=
  take_agree (fun _ _ _ _ h => by simp only [be16, le16, be32, le32, byte_agree h]) ha

/-- Progress: a successful `i8` advances by exactly 1 byte(s). -/
theorem i8_step {r r' : Reader} {v : Int8} (he : r.i8 = .ok (v, r')) : Step r 1 r' :=
  take_step he

/-- Totality: `i8` succeeds exactly when at least 1 byte(s) remain. -/
theorem i8_isOk_iff (r : Reader) : r.i8.isOk = true ↔ 1 ≤ r.remaining :=
  take_isOk_iff r 1 _

/-- Bounds: `i8` reads only inside the window. -/
theorem i8_agree {r s : Reader} (ha : Agree r s) : SameResult r.i8 s.i8 :=
  take_agree (fun _ _ _ _ h => by simp only [be16, le16, be32, le32, byte_agree h]) ha

/-- Progress: a successful `i16be` advances by exactly 2 byte(s). -/
theorem i16be_step {r r' : Reader} {v : Int16} (he : r.i16be = .ok (v, r')) : Step r 2 r' :=
  take_step he

/-- Totality: `i16be` succeeds exactly when at least 2 byte(s) remain. -/
theorem i16be_isOk_iff (r : Reader) : r.i16be.isOk = true ↔ 2 ≤ r.remaining :=
  take_isOk_iff r 2 _

/-- Bounds: `i16be` reads only inside the window. -/
theorem i16be_agree {r s : Reader} (ha : Agree r s) : SameResult r.i16be s.i16be :=
  take_agree (fun _ _ _ _ h => by simp only [be16, le16, be32, le32, byte_agree h]) ha

/-- Progress: a successful `i16le` advances by exactly 2 byte(s). -/
theorem i16le_step {r r' : Reader} {v : Int16} (he : r.i16le = .ok (v, r')) : Step r 2 r' :=
  take_step he

/-- Totality: `i16le` succeeds exactly when at least 2 byte(s) remain. -/
theorem i16le_isOk_iff (r : Reader) : r.i16le.isOk = true ↔ 2 ≤ r.remaining :=
  take_isOk_iff r 2 _

/-- Bounds: `i16le` reads only inside the window. -/
theorem i16le_agree {r s : Reader} (ha : Agree r s) : SameResult r.i16le s.i16le :=
  take_agree (fun _ _ _ _ h => by simp only [be16, le16, be32, le32, byte_agree h]) ha

/-- Progress: a successful `i32be` advances by exactly 4 byte(s). -/
theorem i32be_step {r r' : Reader} {v : Int32} (he : r.i32be = .ok (v, r')) : Step r 4 r' :=
  take_step he

/-- Totality: `i32be` succeeds exactly when at least 4 byte(s) remain. -/
theorem i32be_isOk_iff (r : Reader) : r.i32be.isOk = true ↔ 4 ≤ r.remaining :=
  take_isOk_iff r 4 _

/-- Bounds: `i32be` reads only inside the window. -/
theorem i32be_agree {r s : Reader} (ha : Agree r s) : SameResult r.i32be s.i32be :=
  take_agree (fun _ _ _ _ h => by simp only [be16, le16, be32, le32, byte_agree h]) ha

/-- Progress: a successful `i32le` advances by exactly 4 byte(s). -/
theorem i32le_step {r r' : Reader} {v : Int32} (he : r.i32le = .ok (v, r')) : Step r 4 r' :=
  take_step he

/-- Totality: `i32le` succeeds exactly when at least 4 byte(s) remain. -/
theorem i32le_isOk_iff (r : Reader) : r.i32le.isOk = true ↔ 4 ≤ r.remaining :=
  take_isOk_iff r 4 _

/-- Bounds: `i32le` reads only inside the window. -/
theorem i32le_agree {r s : Reader} (ha : Agree r s) : SameResult r.i32le s.i32le :=
  take_agree (fun _ _ _ _ h => by simp only [be16, le16, be32, le32, byte_agree h]) ha

/-- Progress: a successful `skip n` advances by exactly `n` bytes. -/
theorem skip_step {r r' : Reader} {n : Nat} {v : Unit} (he : r.skip n = .ok (v, r')) :
    Step r n r' := take_step he

/-- Totality: `skip n` succeeds exactly when at least `n` bytes remain. -/
theorem skip_isOk_iff (r : Reader) (n : Nat) : (r.skip n).isOk = true ↔ n ≤ r.remaining :=
  take_isOk_iff r n _

/-- Bounds: `skip` reads nothing outside the window. -/
theorem skip_agree {r s : Reader} (n : Nat) (ha : Agree r s) : SameResult (r.skip n) (s.skip n) :=
  take_agree (fun _ _ _ _ _ => rfl) ha

/-- Progress: a successful `bytesN n` advances by exactly `n` bytes. -/
theorem bytesN_step {r r' : Reader} {n : Nat} {v : ByteArray} (he : r.bytesN n = .ok (v, r')) :
    Step r n r' := take_step he

/-- Totality: `bytesN n` succeeds exactly when at least `n` bytes remain. -/
theorem bytesN_isOk_iff (r : Reader) (n : Nat) : (r.bytesN n).isOk = true ↔ n ≤ r.remaining :=
  take_isOk_iff r n _

/-- `bytesN n` returns exactly `n` bytes, the bytes at `[pos, pos + n)`. -/
theorem bytesN_ok {r r' : Reader} {n : Nat} {v : ByteArray} (he : r.bytesN n = .ok (v, r')) :
    v.size = n ∧ ∀ i (h : i < v.size), v[i] = r.bytes[r.pos + i]'(by
      have := take_step he; have := this.remaining; have := r.stop_le_size
      have : v.size = n := by
        unfold bytesN at he
        by_cases hk : r.pos + n ≤ r.stop
        · rw [take_pos r n _ hk] at he; cases he; simp [ByteArray.size_extract]; omega
        · rw [take_neg r n _ hk] at he; cases he
      unfold remaining at *; omega) := by
  unfold bytesN at he
  by_cases hk : r.pos + n ≤ r.stop
  · rw [take_pos r n _ hk] at he; cases he
    have := r.stop_le_size
    refine ⟨by simp [ByteArray.size_extract]; omega, fun i h => ?_⟩
    rw [ByteArray.getElem_extract]
  · rw [take_neg r n _ hk] at he; cases he

/-- Progress: a successful `slice n` advances the parent by exactly `n` bytes. -/
theorem slice_step {r r' sub : Reader} {n : Nat} (he : r.slice n = .ok (sub, r')) :
    Step r n r' := take_step he

/-- Totality: `slice n` succeeds exactly when at least `n` bytes remain. -/
theorem slice_isOk_iff (r : Reader) (n : Nat) : (r.slice n).isOk = true ↔ n ≤ r.remaining :=
  take_isOk_iff r n _

/-- Bounds for slices: the sub-reader has the same bytes and source, starts at the parent's
position, and its window `[pos, pos + n)` lies inside the parent's window; it holds exactly
`n` bytes. -/
theorem slice_ok {r r' sub : Reader} {n : Nat} (he : r.slice n = .ok (sub, r')) :
    sub.bytes = r.bytes ∧ sub.source = r.source ∧ sub.pos = r.pos ∧ sub.stop = r.pos + n ∧
      sub.stop ≤ r.stop ∧ sub.remaining = n := by
  unfold slice at he
  by_cases hk : r.pos + n ≤ r.stop
  · rw [take_pos r n _ hk] at he; cases he
    simp [sub, remaining, hk]
  · rw [take_neg r n _ hk] at he; cases he

/-- Bounds: `slice` reads nothing outside the window. On agreeing readers it fails on both
with the same error, or succeeds on both with agreeing sub-readers and agreeing rests. -/
theorem slice_agree {r s : Reader} (n : Nat) (ha : Agree r s) :
    (∃ e, r.slice n = .error e ∧ s.slice n = .error e) ∨
    (∃ a r' b s', r.slice n = .ok (a, r') ∧ s.slice n = .ok (b, s') ∧ Agree a b ∧ Agree r' s') := by
  obtain ⟨hsrc, hpos, hstop, hb⟩ := ha
  unfold slice
  by_cases h : r.pos + n ≤ r.stop
  · have h' : s.pos + n ≤ s.stop := by rw [← hpos, ← hstop]; exact h
    rw [take_pos r n _ h, take_pos s n _ h']
    refine Or.inr ⟨_, _, _, _, rfl, rfl, ⟨hsrc, hpos, by simp [sub, hpos], ?_⟩,
      ⟨hsrc, by simp [advance, hpos], hstop, ?_⟩⟩
    · intro i h1 h2; exact hb i h1 (by simp [sub] at h2; omega)
    · intro i h1 h2; exact hb i (by simp [advance] at h1; omega) h2
  · have h' : ¬ s.pos + n ≤ s.stop := by rw [← hpos, ← hstop]; exact h
    rw [take_neg r n _ h, take_neg s n _ h']
    exact Or.inl ⟨_, rfl, by simp [eof, remaining, hsrc, hpos, hstop]⟩

/-! ## Padding -/

/-- `align k` skips fewer than `k` bytes and, on success, lands on an absolute offset that is a
multiple of `k`. -/
theorem align_ok {r r' : Reader} {k : Nat} {v : Unit} (hk : 0 < k)
    (he : r.align k = .ok (v, r')) :
    Step r (padTo r.pos k) r' ∧ padTo r.pos k < k ∧ r'.pos % k = 0 := by
  have hs := skip_step he
  have := padTo_spec r.pos k hk
  exact ⟨hs, this.1, by rw [hs.pos]; exact this.2⟩

/-- Totality: `align k` succeeds exactly when the padding fits in the window. -/
theorem align_isOk_iff (r : Reader) (k : Nat) :
    (r.align k).isOk = true ↔ padTo r.pos k ≤ r.remaining := skip_isOk_iff r _

/-! ## Reading back what a `Writer` wrote -/

/-- A byte the reader's bytes share with a writer that they extend. -/
theorem byte_of_extends {w : Writer} {r : Reader} {i : Nat} {v : UInt8}
    (hb : w.Extends r.bytes) (h : r.pos + i < r.stop) (hi : r.pos + i < w.size)
    (hv : w.bytes[r.pos + i]? = some v) : r.byte i h = v := by
  unfold byte
  have e := hb.2 (r.pos + i) hi
  rw [hv] at e
  have h1 : r.pos + i < r.bytes.size := Nat.lt_of_lt_of_le h r.stop_le_size
  simp only [getElem?_def, h1, dite_true, Option.some.injEq] at e
  exact e

/-- 16-bit split and join are inverse. -/
theorem join16 (x : UInt16) :
    UInt16.ofNat ((x >>> 8).toUInt8.toNat * 256 + x.toUInt8.toNat) = x := by
  apply UInt16.toNat.inj
  have := x.toNat_lt
  simp [UInt16.toNat_ofNat', UInt16.toNat_toUInt8, UInt16.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow]
  omega

/-- 32-bit split and join are inverse. -/
theorem join32 (x : UInt32) :
    UInt32.ofNat (((((x >>> 24).toUInt8.toNat * 256 + (x >>> 16).toUInt8.toNat) * 256
      + (x >>> 8).toUInt8.toNat) * 256) + x.toUInt8.toNat) = x := by
  apply UInt32.toNat.inj
  have := x.toNat_lt
  simp [UInt32.toNat_ofNat', UInt32.toNat_toUInt8,
    UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  omega


/-! ### Round trips: `read (write x) = x` -/

/-- Round trip: reading `u8` where a writer wrote `u8 x` gives `x` and advances by 1,
whatever bytes follow (`hb`: the reader's bytes extend the writer's). -/
theorem u8_write {w : Writer} {x : UInt8} {r : Reader} (hp : r.pos = w.size)
    (hs : w.size + 1 ≤ r.stop) (hb : (w.u8 x).Extends r.bytes) :
    r.u8 = .ok (x, r.advance 1 (by omega)) := by
    have h0 : r.byte 0 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_u8]; omega)
      (by rw [hp]; simp [Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    rw [u8, take_pos r 1 _ (by omega)]
    simp only [be16, le16, be32, le32, h0]
    all_goals first | rfl | (congr 1; congr 1; first | exact rfl | (apply congrArg; exact rfl) | (show _ = UInt16.toInt16 x.toUInt16; congr 1; exact rfl) | (show _ = UInt32.toInt32 x.toUInt32; congr 1; exact rfl))

/-- Round trip from the start of the written value: `u8` on the bytes of `w.u8 x`, read
from offset `w.size`, gives `x`. -/
theorem u8_ofBytesAt (w : Writer) (x : UInt8) (src : String) :
    ((Reader.ofBytesAt (w.u8 x).bytes w.size src).u8).map Prod.fst = .ok x := by
  have hsz := Writer.size_u8 w x
  have hws : w.size = w.bytes.size := rfl
  have hsz' : (w.u8 x).bytes.size = w.bytes.size + _ := hsz
  have hp : (Reader.ofBytesAt (w.u8 x).bytes w.size src).pos = w.size := by
    show min w.size _ = _; omega
  rw [u8_write hp (by show w.size + 1 ≤ (w.u8 x).bytes.size; omega)
    (Writer.Extends.refl _)]
  rfl

/-- Round trip: reading `u16be` where a writer wrote `u16be x` gives `x` and advances by 2,
whatever bytes follow (`hb`: the reader's bytes extend the writer's). -/
theorem u16be_write {w : Writer} {x : UInt16} {r : Reader} (hp : r.pos = w.size)
    (hs : w.size + 2 ≤ r.stop) (hb : (w.u16be x).Extends r.bytes) :
    r.u16be = .ok (x, r.advance 2 (by omega)) := by
    have h0 : r.byte 0 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_u16be]; omega)
      (by rw [hp]; simp [Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    have h1 : r.byte 1 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_u16be]; omega)
      (by rw [hp]; simp [Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    rw [u16be, take_pos r 2 _ (by omega)]
    simp only [be16, le16, be32, le32, h0, h1]
    all_goals first | rfl | (congr 1; congr 1; first | exact join16 x | (apply congrArg; exact join16 x) | (show _ = UInt16.toInt16 x.toUInt16; congr 1; exact join16 x) | (show _ = UInt32.toInt32 x.toUInt32; congr 1; exact join16 x))

/-- Round trip from the start of the written value: `u16be` on the bytes of `w.u16be x`, read
from offset `w.size`, gives `x`. -/
theorem u16be_ofBytesAt (w : Writer) (x : UInt16) (src : String) :
    ((Reader.ofBytesAt (w.u16be x).bytes w.size src).u16be).map Prod.fst = .ok x := by
  have hsz := Writer.size_u16be w x
  have hws : w.size = w.bytes.size := rfl
  have hsz' : (w.u16be x).bytes.size = w.bytes.size + _ := hsz
  have hp : (Reader.ofBytesAt (w.u16be x).bytes w.size src).pos = w.size := by
    show min w.size _ = _; omega
  rw [u16be_write hp (by show w.size + 2 ≤ (w.u16be x).bytes.size; omega)
    (Writer.Extends.refl _)]
  rfl

/-- Round trip: reading `u16le` where a writer wrote `u16le x` gives `x` and advances by 2,
whatever bytes follow (`hb`: the reader's bytes extend the writer's). -/
theorem u16le_write {w : Writer} {x : UInt16} {r : Reader} (hp : r.pos = w.size)
    (hs : w.size + 2 ≤ r.stop) (hb : (w.u16le x).Extends r.bytes) :
    r.u16le = .ok (x, r.advance 2 (by omega)) := by
    have h0 : r.byte 0 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_u16le]; omega)
      (by rw [hp]; simp [Writer.u16le, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    have h1 : r.byte 1 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_u16le]; omega)
      (by rw [hp]; simp [Writer.u16le, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    rw [u16le, take_pos r 2 _ (by omega)]
    simp only [be16, le16, be32, le32, h0, h1]
    all_goals first | rfl | (congr 1; congr 1; first | exact join16 x | (apply congrArg; exact join16 x) | (show _ = UInt16.toInt16 x.toUInt16; congr 1; exact join16 x) | (show _ = UInt32.toInt32 x.toUInt32; congr 1; exact join16 x))

/-- Round trip from the start of the written value: `u16le` on the bytes of `w.u16le x`, read
from offset `w.size`, gives `x`. -/
theorem u16le_ofBytesAt (w : Writer) (x : UInt16) (src : String) :
    ((Reader.ofBytesAt (w.u16le x).bytes w.size src).u16le).map Prod.fst = .ok x := by
  have hsz := Writer.size_u16le w x
  have hws : w.size = w.bytes.size := rfl
  have hsz' : (w.u16le x).bytes.size = w.bytes.size + _ := hsz
  have hp : (Reader.ofBytesAt (w.u16le x).bytes w.size src).pos = w.size := by
    show min w.size _ = _; omega
  rw [u16le_write hp (by show w.size + 2 ≤ (w.u16le x).bytes.size; omega)
    (Writer.Extends.refl _)]
  rfl

/-- Round trip: reading `u32be` where a writer wrote `u32be x` gives `x` and advances by 4,
whatever bytes follow (`hb`: the reader's bytes extend the writer's). -/
theorem u32be_write {w : Writer} {x : UInt32} {r : Reader} (hp : r.pos = w.size)
    (hs : w.size + 4 ≤ r.stop) (hb : (w.u32be x).Extends r.bytes) :
    r.u32be = .ok (x, r.advance 4 (by omega)) := by
    have h0 : r.byte 0 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_u32be]; omega)
      (by rw [hp]; simp [Writer.u32be, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    have h1 : r.byte 1 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_u32be]; omega)
      (by rw [hp]; simp [Writer.u32be, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    have h2 : r.byte 2 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_u32be]; omega)
      (by rw [hp]; simp [Writer.u32be, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    have h3 : r.byte 3 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_u32be]; omega)
      (by rw [hp]; simp [Writer.u32be, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    rw [u32be, take_pos r 4 _ (by omega)]
    simp only [be16, le16, be32, le32, h0, h1, h2, h3]
    all_goals first | rfl | (congr 1; congr 1; first | exact join32 x | (apply congrArg; exact join32 x) | (show _ = UInt16.toInt16 x.toUInt16; congr 1; exact join32 x) | (show _ = UInt32.toInt32 x.toUInt32; congr 1; exact join32 x))

/-- Round trip from the start of the written value: `u32be` on the bytes of `w.u32be x`, read
from offset `w.size`, gives `x`. -/
theorem u32be_ofBytesAt (w : Writer) (x : UInt32) (src : String) :
    ((Reader.ofBytesAt (w.u32be x).bytes w.size src).u32be).map Prod.fst = .ok x := by
  have hsz := Writer.size_u32be w x
  have hws : w.size = w.bytes.size := rfl
  have hsz' : (w.u32be x).bytes.size = w.bytes.size + _ := hsz
  have hp : (Reader.ofBytesAt (w.u32be x).bytes w.size src).pos = w.size := by
    show min w.size _ = _; omega
  rw [u32be_write hp (by show w.size + 4 ≤ (w.u32be x).bytes.size; omega)
    (Writer.Extends.refl _)]
  rfl

/-- Round trip: reading `u32le` where a writer wrote `u32le x` gives `x` and advances by 4,
whatever bytes follow (`hb`: the reader's bytes extend the writer's). -/
theorem u32le_write {w : Writer} {x : UInt32} {r : Reader} (hp : r.pos = w.size)
    (hs : w.size + 4 ≤ r.stop) (hb : (w.u32le x).Extends r.bytes) :
    r.u32le = .ok (x, r.advance 4 (by omega)) := by
    have h0 : r.byte 0 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_u32le]; omega)
      (by rw [hp]; simp [Writer.u32le, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    have h1 : r.byte 1 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_u32le]; omega)
      (by rw [hp]; simp [Writer.u32le, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    have h2 : r.byte 2 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_u32le]; omega)
      (by rw [hp]; simp [Writer.u32le, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    have h3 : r.byte 3 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_u32le]; omega)
      (by rw [hp]; simp [Writer.u32le, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    rw [u32le, take_pos r 4 _ (by omega)]
    simp only [be16, le16, be32, le32, h0, h1, h2, h3]
    all_goals first | rfl | (congr 1; congr 1; first | exact join32 x | (apply congrArg; exact join32 x) | (show _ = UInt16.toInt16 x.toUInt16; congr 1; exact join32 x) | (show _ = UInt32.toInt32 x.toUInt32; congr 1; exact join32 x))

/-- Round trip from the start of the written value: `u32le` on the bytes of `w.u32le x`, read
from offset `w.size`, gives `x`. -/
theorem u32le_ofBytesAt (w : Writer) (x : UInt32) (src : String) :
    ((Reader.ofBytesAt (w.u32le x).bytes w.size src).u32le).map Prod.fst = .ok x := by
  have hsz := Writer.size_u32le w x
  have hws : w.size = w.bytes.size := rfl
  have hsz' : (w.u32le x).bytes.size = w.bytes.size + _ := hsz
  have hp : (Reader.ofBytesAt (w.u32le x).bytes w.size src).pos = w.size := by
    show min w.size _ = _; omega
  rw [u32le_write hp (by show w.size + 4 ≤ (w.u32le x).bytes.size; omega)
    (Writer.Extends.refl _)]
  rfl

/-- Round trip: reading `i8` where a writer wrote `i8 x` gives `x` and advances by 1,
whatever bytes follow (`hb`: the reader's bytes extend the writer's). -/
theorem i8_write {w : Writer} {x : Int8} {r : Reader} (hp : r.pos = w.size)
    (hs : w.size + 1 ≤ r.stop) (hb : (w.i8 x).Extends r.bytes) :
    r.i8 = .ok (x, r.advance 1 (by omega)) := by
    have h0 : r.byte 0 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_i8]; omega)
      (by rw [hp]; simp [Writer.i8, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    rw [i8, take_pos r 1 _ (by omega)]
    simp only [be16, le16, be32, le32, h0]
    all_goals first | rfl | (congr 1; congr 1; first | exact rfl | (apply congrArg; exact rfl) | (show _ = UInt16.toInt16 x.toUInt16; congr 1; exact rfl) | (show _ = UInt32.toInt32 x.toUInt32; congr 1; exact rfl))

/-- Round trip from the start of the written value: `i8` on the bytes of `w.i8 x`, read
from offset `w.size`, gives `x`. -/
theorem i8_ofBytesAt (w : Writer) (x : Int8) (src : String) :
    ((Reader.ofBytesAt (w.i8 x).bytes w.size src).i8).map Prod.fst = .ok x := by
  have hsz := Writer.size_i8 w x
  have hws : w.size = w.bytes.size := rfl
  have hsz' : (w.i8 x).bytes.size = w.bytes.size + _ := hsz
  have hp : (Reader.ofBytesAt (w.i8 x).bytes w.size src).pos = w.size := by
    show min w.size _ = _; omega
  rw [i8_write hp (by show w.size + 1 ≤ (w.i8 x).bytes.size; omega)
    (Writer.Extends.refl _)]
  rfl

/-- Round trip: reading `i16be` where a writer wrote `i16be x` gives `x` and advances by 2,
whatever bytes follow (`hb`: the reader's bytes extend the writer's). -/
theorem i16be_write {w : Writer} {x : Int16} {r : Reader} (hp : r.pos = w.size)
    (hs : w.size + 2 ≤ r.stop) (hb : (w.i16be x).Extends r.bytes) :
    r.i16be = .ok (x, r.advance 2 (by omega)) := by
    have h0 : r.byte 0 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_i16be]; omega)
      (by rw [hp]; simp [Writer.i16be, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    have h1 : r.byte 1 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_i16be]; omega)
      (by rw [hp]; simp [Writer.i16be, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    rw [i16be, take_pos r 2 _ (by omega)]
    simp only [be16, le16, be32, le32, h0, h1]
    all_goals first | rfl | (congr 1; congr 1; first | exact join16 x.toUInt16 | (apply congrArg; exact join16 x.toUInt16) | (show _ = UInt16.toInt16 x.toUInt16; congr 1; exact join16 x.toUInt16) | (show _ = UInt32.toInt32 x.toUInt32; congr 1; exact join16 x.toUInt16))

/-- Round trip from the start of the written value: `i16be` on the bytes of `w.i16be x`, read
from offset `w.size`, gives `x`. -/
theorem i16be_ofBytesAt (w : Writer) (x : Int16) (src : String) :
    ((Reader.ofBytesAt (w.i16be x).bytes w.size src).i16be).map Prod.fst = .ok x := by
  have hsz := Writer.size_i16be w x
  have hws : w.size = w.bytes.size := rfl
  have hsz' : (w.i16be x).bytes.size = w.bytes.size + _ := hsz
  have hp : (Reader.ofBytesAt (w.i16be x).bytes w.size src).pos = w.size := by
    show min w.size _ = _; omega
  rw [i16be_write hp (by show w.size + 2 ≤ (w.i16be x).bytes.size; omega)
    (Writer.Extends.refl _)]
  rfl

/-- Round trip: reading `i16le` where a writer wrote `i16le x` gives `x` and advances by 2,
whatever bytes follow (`hb`: the reader's bytes extend the writer's). -/
theorem i16le_write {w : Writer} {x : Int16} {r : Reader} (hp : r.pos = w.size)
    (hs : w.size + 2 ≤ r.stop) (hb : (w.i16le x).Extends r.bytes) :
    r.i16le = .ok (x, r.advance 2 (by omega)) := by
    have h0 : r.byte 0 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_i16le]; omega)
      (by rw [hp]; simp [Writer.i16le, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    have h1 : r.byte 1 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_i16le]; omega)
      (by rw [hp]; simp [Writer.i16le, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    rw [i16le, take_pos r 2 _ (by omega)]
    simp only [be16, le16, be32, le32, h0, h1]
    all_goals first | rfl | (congr 1; congr 1; first | exact join16 x.toUInt16 | (apply congrArg; exact join16 x.toUInt16) | (show _ = UInt16.toInt16 x.toUInt16; congr 1; exact join16 x.toUInt16) | (show _ = UInt32.toInt32 x.toUInt32; congr 1; exact join16 x.toUInt16))

/-- Round trip from the start of the written value: `i16le` on the bytes of `w.i16le x`, read
from offset `w.size`, gives `x`. -/
theorem i16le_ofBytesAt (w : Writer) (x : Int16) (src : String) :
    ((Reader.ofBytesAt (w.i16le x).bytes w.size src).i16le).map Prod.fst = .ok x := by
  have hsz := Writer.size_i16le w x
  have hws : w.size = w.bytes.size := rfl
  have hsz' : (w.i16le x).bytes.size = w.bytes.size + _ := hsz
  have hp : (Reader.ofBytesAt (w.i16le x).bytes w.size src).pos = w.size := by
    show min w.size _ = _; omega
  rw [i16le_write hp (by show w.size + 2 ≤ (w.i16le x).bytes.size; omega)
    (Writer.Extends.refl _)]
  rfl

/-- Round trip: reading `i32be` where a writer wrote `i32be x` gives `x` and advances by 4,
whatever bytes follow (`hb`: the reader's bytes extend the writer's). -/
theorem i32be_write {w : Writer} {x : Int32} {r : Reader} (hp : r.pos = w.size)
    (hs : w.size + 4 ≤ r.stop) (hb : (w.i32be x).Extends r.bytes) :
    r.i32be = .ok (x, r.advance 4 (by omega)) := by
    have h0 : r.byte 0 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_i32be]; omega)
      (by rw [hp]; simp [Writer.i32be, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    have h1 : r.byte 1 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_i32be]; omega)
      (by rw [hp]; simp [Writer.i32be, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    have h2 : r.byte 2 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_i32be]; omega)
      (by rw [hp]; simp [Writer.i32be, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    have h3 : r.byte 3 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_i32be]; omega)
      (by rw [hp]; simp [Writer.i32be, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    rw [i32be, take_pos r 4 _ (by omega)]
    simp only [be16, le16, be32, le32, h0, h1, h2, h3]
    all_goals first | rfl | (congr 1; congr 1; first | exact join32 x.toUInt32 | (apply congrArg; exact join32 x.toUInt32) | (show _ = UInt16.toInt16 x.toUInt16; congr 1; exact join32 x.toUInt32) | (show _ = UInt32.toInt32 x.toUInt32; congr 1; exact join32 x.toUInt32))

/-- Round trip from the start of the written value: `i32be` on the bytes of `w.i32be x`, read
from offset `w.size`, gives `x`. -/
theorem i32be_ofBytesAt (w : Writer) (x : Int32) (src : String) :
    ((Reader.ofBytesAt (w.i32be x).bytes w.size src).i32be).map Prod.fst = .ok x := by
  have hsz := Writer.size_i32be w x
  have hws : w.size = w.bytes.size := rfl
  have hsz' : (w.i32be x).bytes.size = w.bytes.size + _ := hsz
  have hp : (Reader.ofBytesAt (w.i32be x).bytes w.size src).pos = w.size := by
    show min w.size _ = _; omega
  rw [i32be_write hp (by show w.size + 4 ≤ (w.i32be x).bytes.size; omega)
    (Writer.Extends.refl _)]
  rfl

/-- Round trip: reading `i32le` where a writer wrote `i32le x` gives `x` and advances by 4,
whatever bytes follow (`hb`: the reader's bytes extend the writer's). -/
theorem i32le_write {w : Writer} {x : Int32} {r : Reader} (hp : r.pos = w.size)
    (hs : w.size + 4 ≤ r.stop) (hb : (w.i32le x).Extends r.bytes) :
    r.i32le = .ok (x, r.advance 4 (by omega)) := by
    have h0 : r.byte 0 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_i32le]; omega)
      (by rw [hp]; simp [Writer.i32le, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    have h1 : r.byte 1 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_i32le]; omega)
      (by rw [hp]; simp [Writer.i32le, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    have h2 : r.byte 2 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_i32le]; omega)
      (by rw [hp]; simp [Writer.i32le, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    have h3 : r.byte 3 (by omega) = _ := byte_of_extends hb (by omega) (by rw [hp, Writer.size_i32le]; omega)
      (by rw [hp]; simp [Writer.i32le, Writer.u16be, Writer.u16le, Writer.u32be, Writer.u32le, Writer.getElem?_u8, Writer.size_u8, Nat.add_assoc] <;> rfl)
    rw [i32le, take_pos r 4 _ (by omega)]
    simp only [be16, le16, be32, le32, h0, h1, h2, h3]
    all_goals first | rfl | (congr 1; congr 1; first | exact join32 x.toUInt32 | (apply congrArg; exact join32 x.toUInt32) | (show _ = UInt16.toInt16 x.toUInt16; congr 1; exact join32 x.toUInt32) | (show _ = UInt32.toInt32 x.toUInt32; congr 1; exact join32 x.toUInt32))

/-- Round trip from the start of the written value: `i32le` on the bytes of `w.i32le x`, read
from offset `w.size`, gives `x`. -/
theorem i32le_ofBytesAt (w : Writer) (x : Int32) (src : String) :
    ((Reader.ofBytesAt (w.i32le x).bytes w.size src).i32le).map Prod.fst = .ok x := by
  have hsz := Writer.size_i32le w x
  have hws : w.size = w.bytes.size := rfl
  have hsz' : (w.i32le x).bytes.size = w.bytes.size + _ := hsz
  have hp : (Reader.ofBytesAt (w.i32le x).bytes w.size src).pos = w.size := by
    show min w.size _ = _; omega
  rw [i32le_write hp (by show w.size + 4 ≤ (w.i32le x).bytes.size; omega)
    (Writer.Extends.refl _)]
  rfl

end Reader

end Bytes
end LeanGtk
