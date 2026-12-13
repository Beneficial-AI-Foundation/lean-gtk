import LeanGtk.Core.Fold

/-!
# CRC-32 and Adler-32 (Plan.md §3.4, §9; RFC 1950 §8.2, PNG §5.5 / ISO 3309)

The two checksums the PNG encoder (task 1.8, `Graphics/Png/Encode.lean`) needs: CRC-32 for
every PNG chunk and Adler-32 for the zlib trailer of the image data.

## CRC-32

The reflected CRC-32 of ISO 3309 / ITU-T V.42 (polynomial `0xEDB88320`, initial value and
final complement `0xFFFFFFFF`), as PNG uses it.

* **Specification** (`crcByte`, `crcUpdate`, `crc32`): the bitwise definition. A byte is
  XORed into the low bits of the register, then 8 times: shift right by one, XOR the
  polynomial when the bit shifted out was `1` (`crcStep`, `crcBits8`).
* **Fast path** (`crcTable`, `crcByteT`, `crcUpdateFast`): the usual 256-entry table, one
  lookup per byte. Each table entry is *defined* as the bitwise loop on its index
  (`crcTable_getElem`); the step identity `crcBits8 x = (x >>> 8) ^^^ crcBits8 (x &&& 0xFF)`
  follows from the linearity of `crcStep` over XOR (`crcStep_xor`) and is proved bit by bit
  (`crcByteT_eq`). `crcUpdate_eq_fast` is `@[csimp]`, so compiled code uses the table and
  every theorem is about the bitwise definition.
* Known answer: `crc32 "123456789" = 0xCBF43926` (checked in `Tests/Graphics/Png.lean`).

## Adler-32 (ported from safe-pdf)

Ported from safe-pdf `SafePdf/Core/Filter/Flate.lean` and `Deflate.lean` at `c5e694d`
(`adlerStep`, `mod65521`, `adlerGo`, `adlerGo_eq_foldl`, `foldl_inv`, `adler32_lt`).
Following lean-gtk's spec-first rule, `adler32` here **is** the RFC fold of `adlerStep`
(safe-pdf proved the same statement as `adler32_eq_foldl`) and the division-free
tail-recursive loop `adlerGo` is its `@[csimp]` fast path (`adler32_eq_fast`). safe-pdf's
block-wise `UInt64` variant (`adlerU`, `adlerBlocks`) is not ported: `adlerGo` costs about
2 ns per byte, a few milliseconds for a full-screen image.
-/

namespace LeanGtk
namespace Checksum

/-! ## CRC-32: the bitwise specification -/

/-- The reflected CRC-32 polynomial (ISO 3309, PNG). -/
def crcPoly : UInt32 := 0xEDB88320

/-- One bit step of the CRC register: shift right by one, XOR the polynomial when the bit
shifted out was set. -/
def crcStep (c : UInt32) : UInt32 := if c &&& 1 = 0 then c >>> 1 else (c >>> 1) ^^^ crcPoly

/-- Eight bit steps (one byte). -/
def crcBits8 (c : UInt32) : UInt32 :=
  crcStep (crcStep (crcStep (crcStep (crcStep (crcStep (crcStep (crcStep c)))))))

/-- **Specification** of one byte: XOR it into the register, then eight bit steps. -/
def crcByte (c : UInt32) (b : UInt8) : UInt32 := crcBits8 (c ^^^ b.toUInt32)

/-- **Specification**: the CRC register after the bytes of `data`, starting from `c` (no
complement; `crc32` adds the initial value and the final complement). -/
def crcUpdate (c : UInt32) (data : ByteArray) : UInt32 := data.data.toList.foldl crcByte c

/-- **Specification**: CRC-32 of `data` (initial value `0xFFFFFFFF`, final complement). -/
def crc32 (data : ByteArray) : UInt32 := ~~~ (crcUpdate 0xFFFFFFFF data)

/-! ## CRC-32: the table -/

/-- The 256-entry table: entry `i` is the bitwise loop run on `i` (by definition). Irreducible, so
that elaborating `crcTable[i]` never unfolds the 256 entries. -/
@[irreducible] def crcTable : Array UInt32 := Array.ofFn (n := 256) fun i => crcBits8 i.val.toUInt32

/-- The table has 256 entries. -/
theorem crcTable_size : crcTable.size = 256 := by unfold crcTable; simp

/-- **Table entry = bitwise definition**: entry `i` is `crcBits8 i`. -/
theorem crcTable_getElem (i : Nat) (h : i < crcTable.size) :
    crcTable[i] = crcBits8 i.toUInt32 := by
  unfold crcTable; simp

/-- The low byte of a register, as a table index. -/
@[inline] def lowIdx (x : UInt32) : Nat := (x &&& 0xFF).toNat

/-- A low byte is a valid table index. -/
theorem lowIdx_lt (x : UInt32) : lowIdx x < crcTable.size := by
  rw [crcTable_size]
  have := UInt32.toNat_and x 0xFF
  have := Nat.and_le_right (n := x.toNat) (m := 255)
  unfold lowIdx; simp at *; omega

/-- One byte through the table: `(c >>> 8) ^^^ table[(c ^^^ b) &&& 0xFF]`. -/
@[inline] def crcByteT (c : UInt32) (b : UInt8) : UInt32 :=
  let x := c ^^^ b.toUInt32
  (x >>> 8) ^^^ crcTable[lowIdx x]'(lowIdx_lt x)

/-! ### Linearity of the bit step -/

/-- The low bit of an XOR is the XOR of the low bits. -/
theorem low_xor (a b : UInt32) : (a ^^^ b) &&& 1 = (a &&& 1) ^^^ (b &&& 1) := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_xor]
  ext i
  simp
  grind

/-- The low bit is `0` or `1`. -/
theorem low_cases (a : UInt32) : a &&& 1 = 0 ∨ a &&& 1 = 1 := by
  have h : (a &&& 1).toNat < 2 := by
    have := UInt32.toNat_and a 1
    have := Nat.and_le_right (n := a.toNat) (m := 1)
    simp at *; omega
  by_cases h0 : (a &&& 1).toNat = 0
  · left; exact UInt32.toNat_inj.mp (by simpa using h0)
  · right; exact UInt32.toNat_inj.mp (by simp [UInt32.toNat_and] at h0 h ⊢; omega)

/-- XOR left-commutativity on `UInt32`. -/
theorem xor_left_comm (a b c : UInt32) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← UInt32.xor_assoc, UInt32.xor_comm a b, UInt32.xor_assoc]

/-- The bit step is linear over XOR. -/
theorem crcStep_xor (a b : UInt32) : crcStep (a ^^^ b) = crcStep a ^^^ crcStep b := by
  unfold crcStep
  rw [low_xor, UInt32.shiftRight_xor]
  rcases low_cases a with ha | ha <;> rcases low_cases b with hb | hb <;>
    simp [ha, hb, UInt32.xor_comm, xor_left_comm] <;>
    rw [← UInt32.xor_assoc crcPoly crcPoly, UInt32.xor_self, UInt32.zero_xor]

/-- Eight bit steps are linear over XOR. -/
theorem crcBits8_xor (a b : UInt32) : crcBits8 (a ^^^ b) = crcBits8 a ^^^ crcBits8 b := by
  simp only [crcBits8, crcStep_xor]

/-! ### Eight steps on a register whose low byte is zero -/

/-- Bits 0–7 of `0xFFFFFF00` are clear. -/
theorem lowMask_false : ∀ j, j < 8 → (4294967040#32).getLsbD j = false := by decide

/-- Bits 8–31 of `0xFFFFFF00` are set. -/
theorem highMask_true : ∀ i, i < 24 → (4294967040#32).getLsbD (8 + i) = true := by decide

/-- After `j < 8` shifts of a register with a clear low byte, the low bit is clear. -/
theorem hiBit (x : UInt32) (j : Nat) (hj : j < 8) :
    (x &&& 0xFFFFFF00) >>> (UInt32.ofNat j) &&& 1 = 0 := by
  apply UInt32.toBitVec_inj.mp
  ext i hi
  simp
  intro _ h2 hi0
  subst hi0
  rw [Nat.mod_eq_of_lt (by omega), Nat.add_zero, lowMask_false j hj] at h2
  exact Bool.false_ne_true h2

/-- A bit step on a register with a clear low bit is a plain shift. -/
theorem crcStep_even (c : UInt32) (h : c &&& 1 = 0) : crcStep c = c >>> 1 := by
  simp [crcStep, h]

/-- Shifting by `j` then by one is shifting by `j + 1` (`j < 8`). -/
theorem shr_shr (c : UInt32) (j : Nat) (hj : j < 8) :
    c >>> (UInt32.ofNat j) >>> 1 = c >>> (UInt32.ofNat (j + 1)) := by
  apply UInt32.toBitVec_inj.mp
  ext i hi
  simp
  rw [Nat.mod_eq_of_lt (by omega : j < 32), Nat.mod_eq_of_lt (by omega : j + 1 < 32)]
  congr 1; omega

/-- Eight bit steps on the high part of a register are a shift by eight. -/
theorem crcBits8_hi (x : UInt32) : crcBits8 (x &&& 0xFFFFFF00) = x >>> 8 := by
  have h := hiBit x
  have e0 : x &&& 0xFFFFFF00 = (x &&& 0xFFFFFF00) >>> (UInt32.ofNat 0) := by
    apply UInt32.toBitVec_inj.mp; ext i hi; simp
  unfold crcBits8
  rw [e0, crcStep_even _ (h 0 (by decide)), shr_shr _ 0 (by decide),
    crcStep_even _ (h 1 (by decide)), shr_shr _ 1 (by decide),
    crcStep_even _ (h 2 (by decide)), shr_shr _ 2 (by decide),
    crcStep_even _ (h 3 (by decide)), shr_shr _ 3 (by decide),
    crcStep_even _ (h 4 (by decide)), shr_shr _ 4 (by decide),
    crcStep_even _ (h 5 (by decide)), shr_shr _ 5 (by decide),
    crcStep_even _ (h 6 (by decide)), shr_shr _ 6 (by decide),
    crcStep_even _ (h 7 (by decide)), shr_shr _ 7 (by decide)]
  apply UInt32.toBitVec_inj.mp; ext i hi; simp
  intro hx
  by_cases hi24 : i < 24
  · exact highMask_true i hi24
  · rw [BitVec.getLsbD_of_ge x.toBitVec (8 + i) (by omega)] at hx
    exact absurd hx Bool.false_ne_true

/-- At every bit position exactly one of `0xFF` and `0xFFFFFF00` is set. -/
theorem masks_split : ∀ i, i < 32 →
    ((255#32).getLsbD i = true ∧ (4294967040#32).getLsbD i = false) ∨
      ((255#32).getLsbD i = false ∧ (4294967040#32).getLsbD i = true) := by decide

/-- A register is its low byte XOR its high part. -/
theorem split_low_high (x : UInt32) : x = (x &&& 0xFF) ^^^ (x &&& 0xFFFFFF00) := by
  apply UInt32.toBitVec_inj.mp; ext i hi; simp
  rcases masks_split i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [BitVec.getLsbD_eq_getElem hi] at h1 h2 <;> simp [h1, h2]

/-- **The table step equals the bitwise step** for every register and byte. -/
theorem crcByteT_eq (c : UInt32) (b : UInt8) : crcByteT c b = crcByte c b := by
  unfold crcByteT crcByte
  generalize c ^^^ b.toUInt32 = x
  dsimp only
  rw [crcTable_getElem]
  have e : (lowIdx x).toUInt32 = x &&& 0xFF := by
    unfold lowIdx; exact UInt32.ofNat_toNat
  rw [e, show crcBits8 x = crcBits8 ((x &&& 0xFF) ^^^ (x &&& 0xFFFFFF00)) from
    congrArg crcBits8 (split_low_high x), crcBits8_xor, crcBits8_hi, UInt32.xor_comm]

/-- The table loop over the bytes of `data` from index `i`; tail-recursive, unboxed. -/
def crcGo (data : ByteArray) (i : Nat) (c : UInt32) : UInt32 :=
  if h : i < data.size then crcGo data (i + 1) (crcByteT c (data[i]'h)) else c
termination_by data.size - i

/-- The fast CRC register update (table lookups). -/
def crcUpdateFast (c : UInt32) (data : ByteArray) : UInt32 := crcGo data 0 c

/-- The table loop is the fold of the bitwise byte step over the remaining bytes. -/
theorem crcGo_eq (data : ByteArray) (i : Nat) (c : UInt32) :
    crcGo data i c = (data.data.toList.drop i).foldl crcByte c := by
  suffices ∀ n i c, data.size - i = n →
      crcGo data i c = (data.data.toList.drop i).foldl crcByte c from this _ i c rfl
  intro n
  induction n with
  | zero =>
    intro i c hn
    have hs : data.data.size = data.size := rfl
    rw [crcGo, dite_eq_right_iff.mpr (fun h => absurd h (by omega)),
      List.drop_eq_nil_of_le (by simp only [Array.length_toList]; omega)]
    rfl
  | succ n ih =>
    intro i c hn
    have h : i < data.size := by omega
    have hs : data.data.size = data.size := rfl
    rw [crcGo, dite_eq_left_of_eq_true (eq_true h), ih (i + 1) _ (by omega),
      List.drop_eq_getElem_cons (i := i) (by simp only [Array.length_toList]; omega),
      List.foldl_cons, Array.getElem_toList, ByteArray.getElem_eq_getElem_data, crcByteT_eq]

/-- **Fast = specification** (`@[csimp]`): compiled code computes CRCs with the table. -/
@[csimp] theorem crcUpdate_eq_fast : @crcUpdate = @crcUpdateFast := by
  funext c data
  simp only [crcUpdateFast, crcGo_eq, List.drop_zero, crcUpdate]

/-! ## Adler-32 (ported from safe-pdf) -/

/-- One Adler-32 step (RFC 1950 §8.2): add byte `x` to the sums `(a, b)`. -/
def adlerStep (st : Nat × Nat) (x : UInt8) : Nat × Nat :=
  let a := (st.1 + x.toNat) % 65521
  (a, (st.2 + a) % 65521)

/-- **Specification**: Adler-32 (RFC 1950 §8.2), the left fold of `adlerStep` from `(1, 0)`,
as `b · 65536 + a`. -/
def adler32 (data : ByteArray) : Nat :=
  let st := data.foldl adlerStep (1, 0)
  st.2 * 65536 + st.1

/-- `x % 65521` for `x < 2 · 65521`, by one conditional subtraction (no division). -/
@[inline] def mod65521 (x : Nat) : Nat := if x < 65521 then x else x - 65521

/-- `mod65521` is `% 65521` below `2 · 65521`. -/
theorem mod65521_eq {x : Nat} (h : x < 2 * 65521) : mod65521 x = x % 65521 := by
  unfold mod65521
  split <;> omega

/-- The Adler-32 sums `(a, b)` after folding bytes `i, i+1, …` of `data` into `(a, b)`: a
tail-recursive loop without a pair or a division per byte. For sums below 65521 it is the
left fold of `adlerStep` (`adlerGo_eq_foldl`). -/
def adlerGo (data : ByteArray) (i a b : Nat) : Nat × Nat :=
  if h : i < data.size then
    let a' := mod65521 (a + data[i].toNat)
    adlerGo data (i + 1) a' (mod65521 (b + a'))
  else (a, b)
termination_by data.size - i

/-- The fast Adler-32. -/
def adler32Fast (data : ByteArray) : Nat :=
  let st := adlerGo data 0 1 0
  st.2 * 65536 + st.1

/-- The loop `adlerGo` is the left fold of `adlerStep`. -/
theorem adlerGo_eq_foldl (data : ByteArray) :
    adlerGo data 0 1 0 = data.foldl adlerStep (1, 0) := by
  unfold ByteArray.foldl ByteArray.foldlM
  simp only [Nat.le_refl, ↓reduceDIte]
  suffices hl : ∀ (n j : Nat) (st : Nat × Nat), data.size - j ≤ n → st.1 < 65521 →
      st.2 < 65521 → adlerGo data j st.1 st.2 =
        (ByteArray.foldlM.loop (m := Id) (fun x1 x2 => pure (adlerStep x1 x2)) data data.size
          (Nat.le_refl _) n j st).run by
    exact hl (data.size - 0) 0 (1, 0) (by omega) (by decide) (by decide)
  intro n
  induction n with
  | zero =>
    intro j st hj _ _
    unfold ByteArray.foldlM.loop adlerGo
    have : ¬ j < data.size := by omega
    simp only [this, ↓reduceDIte]
    rfl
  | succ n ih =>
    intro j st hj ha hb
    unfold ByteArray.foldlM.loop
    rw [adlerGo]
    split
    · rename_i hlt
      have hx := data[j].toNat_lt
      have e1 : mod65521 (st.1 + data[j].toNat) = (adlerStep st data[j]).1 := by
        rw [mod65521_eq (by omega)]; rfl
      have e2 : mod65521 (st.2 + mod65521 (st.1 + data[j].toNat)) =
          (adlerStep st data[j]).2 := by
        rw [e1, mod65521_eq]
        · rfl
        · have : (adlerStep st data[j]).1 < 65521 := Nat.mod_lt _ (by decide)
          omega
      dsimp only
      rw [e2, e1]
      exact ih (j + 1) (adlerStep st data[j]) (by omega) (Nat.mod_lt _ (by decide))
        (Nat.mod_lt _ (by decide))
    · rfl

/-- **Fast = specification** (`@[csimp]`): compiled code runs the division-free loop. -/
@[csimp] theorem adler32_eq_fast : @adler32 = @adler32Fast := by
  funext data
  simp only [adler32, adler32Fast, adlerGo_eq_foldl]

/-- An invariant preserved by each step of a `ByteArray.foldl` holds of its result. -/
theorem foldl_inv {β : Type} (P : β → Prop) (f : β → UInt8 → β) (init : β) (as : ByteArray)
    (h0 : P init) (hf : ∀ b x, P b → P (f b x)) : P (as.foldl f init) := by
  unfold ByteArray.foldl ByteArray.foldlM
  simp only [Nat.le_refl, ↓reduceDIte]
  suffices hl : ∀ (n j : Nat) (b : β), P b →
      P (ByteArray.foldlM.loop (m := Id) (fun x1 x2 => pure (f x1 x2)) as as.size
        (Nat.le_refl _) n j b).run from hl _ _ _ h0
  intro n
  induction n with
  | zero =>
    intro j b hb
    unfold ByteArray.foldlM.loop
    split <;> exact hb
  | succ n ih =>
    intro j b hb
    unfold ByteArray.foldlM.loop
    split
    · exact ih _ _ (hf _ _ hb)
    · exact hb

/-- Adler-32 fits in 32 bits. -/
theorem adler32_lt (data : ByteArray) : adler32 data < 2 ^ 32 := by
  have hP := foldl_inv (fun st : Nat × Nat => st.1 < 65521 ∧ st.2 < 65521)
    adlerStep (1, 0) data (by decide)
    (fun _ _ _ => ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩)
  unfold adler32
  generalize data.foldl adlerStep (1, 0) = st at hP ⊢
  have h1 : st.2 * 65536 + st.1 < 65521 * 65536 + 65521 := by omega
  exact Nat.lt_of_lt_of_le h1 (by decide)

/-! ## Big-endian bytes -/

/-- The four big-endian bytes of `v` (`v % 2³²`), pushed onto `b` (PNG lengths, CRCs, the
zlib trailer). -/
@[inline] def pushBE32 (b : ByteArray) (v : UInt32) : ByteArray :=
  ((b.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8 |>.push (v >>> 8).toUInt8).push
    v.toUInt8

/-- `pushBE32` adds four bytes. -/
theorem size_pushBE32 (b : ByteArray) (v : UInt32) : (pushBE32 b v).size = b.size + 4 := by
  simp [pushBE32, ByteArray.size_push]

end Checksum
end LeanGtk
