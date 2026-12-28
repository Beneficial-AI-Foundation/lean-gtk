import LeanGtk.Graphics.PixelFormat

/-!
# In-place conversion to server pixel formats (Plan.md §4.3 R-10, §4.12 P-1, §8.4)

`appendRow` copies a run of surface pixels to the end of the output in one bulk copy, then
exchanges the channels of the new pixels in place. The loop reads and writes the output
only, so the source buffer is never written, and an unshared output is never copied. RGBA
needs the copy alone. BGRA is exchanged two pixels a round (`pairs`), the other formats one.

`toServerRow` converts a whole buffer in blocks of `block` pixels: each block is still in the
cache when its channels are exchanged. It replaces `PixelFormat.toServerRow` in every module
that imports this one (`toServerRow_eq_fast`, `@[csimp]`).

Runs outside the machine address range, or outside the source, take the reference path.
-/

namespace LeanGtk.PixelFormat.Fast

private theorem offset_add {o : USize} {n : Nat} (fits : o.toNat + n < USize.size) :
    (o + n.toUSize).toNat = o.toNat + n := by
  rw [USize.toNat_add, Nat.toUSize, USize.toNat_ofNat',
    Nat.mod_eq_of_lt (show n < USize.size by omega), Nat.mod_eq_of_lt fits]

@[inline] private def load (b : ByteArray) (o : USize) (n : Nat)
    (h : o.toNat + n < b.size ∧ b.size < USize.size) : UInt8 :=
  b.uget (o + n.toUSize) (by rw [offset_add (by omega)]; exact h.1)

@[inline] private def store (b : ByteArray) (o : USize) (n : Nat) (v : UInt8)
    (h : o.toNat + n < b.size ∧ b.size < USize.size) : ByteArray :=
  b.uset (o + n.toUSize) v (by rw [offset_add (by omega)]; exact h.1)

private theorem load_eq (b : ByteArray) (o : USize) (n : Nat) (h) :
    load b o n h = Buf.rd b (o.toNat+n) := by
  unfold load Buf.rd
  rw [dite_eq_left h.1]
  have eq : ∀ (i : USize) (h : i.toNat < b.size), b.uget i h = b[i.toNat] := by
    intros; cases b; rfl
  simp only [eq, offset_add (show o.toNat+n < USize.size by omega)]

private theorem store_eq (b : ByteArray) (o : USize) (n : Nat) (v : UInt8) (h) :
    store b o n v h = Buf.wr b (o.toNat+n) v := by
  unfold store Buf.wr
  rw [dite_eq_left h.1]
  have eq : ∀ (i : USize) (h : i.toNat < b.size), b.uset i v h = b.set i.toNat v h := by
    intros; cases b; rfl
  simp only [eq, offset_add (show o.toNat+n < USize.size by omega)]

private theorem size_store (b : ByteArray) (o : USize) (n : Nat) (v : UInt8) (h) :
    (store b o n v h).size = b.size := by rw [store_eq, Buf.size_wr]

/-- Exchange the channels of the pixel at `o`. All loads come before the first store. -/
@[inline] private def swap (fmt : PixelFormat) (b : ByteArray) (o : USize)
    (h : o.toNat + 4 ≤ b.size ∧ b.size < USize.size) : ByteArray :=
  match fmt with
  | .rgba => b
  | .bgra =>
    let r := load b o 0 (by omega)
    let u := load b o 2 (by omega)
    let b1 := store b o 0 u (by omega)
    store b1 o 2 r (by simp only [b1, size_store]; omega)
  | .bgrx =>
    let r := load b o 0 (by omega)
    let u := load b o 2 (by omega)
    let b1 := store b o 0 u (by omega)
    let b2 := store b1 o 2 r (by simp only [b1, size_store]; omega)
    store b2 o 3 255 (by simp only [b2, b1, size_store]; omega)
  | .argb =>
    let r := load b o 0 (by omega)
    let g := load b o 1 (by omega)
    let u := load b o 2 (by omega)
    let a := load b o 3 (by omega)
    let b1 := store b o 0 a (by omega)
    let b2 := store b1 o 1 r (by simp only [b1, size_store]; omega)
    let b3 := store b2 o 2 g (by simp only [b2, b1, size_store]; omega)
    store b3 o 3 u (by simp only [b3, b2, b1, size_store]; omega)
  | .xrgb =>
    let r := load b o 0 (by omega)
    let g := load b o 1 (by omega)
    let u := load b o 2 (by omega)
    let b1 := store b o 0 255 (by omega)
    let b2 := store b1 o 1 r (by simp only [b1, size_store]; omega)
    let b3 := store b2 o 2 g (by simp only [b2, b1, size_store]; omega)
    store b3 o 3 u (by simp only [b3, b2, b1, size_store]; omega)

private theorem size_swap (fmt : PixelFormat) (b : ByteArray) (o : USize) (h) :
    (swap fmt b o h).size = b.size := by
  cases fmt <;> simp only [swap, size_store]

private theorem rd_swap (fmt : PixelFormat) (b : ByteArray) (o : USize) (h) (j : Nat) :
    Buf.rd (swap fmt b o h) j = if o.toNat ≤ j ∧ j < o.toNat + 4 then
      fmt.encode (fun c => Buf.rd b (o.toNat + c)) (j - o.toNat) else Buf.rd b j := by
  by_cases hj : o.toNat ≤ j ∧ j < o.toNat + 4
  · obtain ⟨k, rfl⟩ : ∃ k, j = o.toNat + k := ⟨j - o.toNat, by omega⟩
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    have h0 : o.toNat < b.size := by omega
    have h1 : o.toNat + 1 < b.size := by omega
    have h2 : o.toNat + 2 < b.size := by omega
    have h3 : o.toNat + 3 < b.size := by omega
    rcases hk with rfl | rfl | rfl | rfl <;> cases fmt <;>
      simp [swap, load_eq, store_eq, Buf.rd_wr, encode, src, h0, h1, h2, h3]
  · rw [Buf.ite_neg hj]
    have h0 : ¬ o.toNat = j := by omega
    have h1 : ¬ o.toNat + 1 = j := by omega
    have h2 : ¬ o.toNat + 2 = j := by omega
    have h3 : ¬ o.toNat + 3 = j := by omega
    cases fmt <;> simp [swap, load_eq, store_eq, Buf.rd_wr, h0, h1, h2, h3]

/-- Exchange the channels of every pixel from `o` up to `stop`. The format does not change
in the loop, and the C compiler moves the test for it outside. -/
private def loop (fmt : PixelFormat) (stop o : USize) (b : ByteArray)
    (h : stop.toNat ≤ b.size ∧ b.size < USize.size)
    (aligned : (stop.toNat-o.toNat) % 4 = 0) : ByteArray :=
  if lt : o < stop then
    have lt' : o.toNat < stop.toNat := lt
    have advance := offset_add (o := o) (n := 4) (by omega)
    loop fmt stop (o + (4 : Nat).toUSize) (swap fmt b o (by omega))
      (by rw [size_swap]; exact h) (by omega)
  else b
termination_by stop.toNat-o.toNat
decreasing_by omega

private theorem loop_spec (fmt : PixelFormat) (stop : USize) (n : Nat) (o : USize)
    (b : ByteArray) (h) (aligned) (last : stop.toNat = o.toNat + 4*n) :
    (loop fmt stop o b h aligned).size = b.size ∧
    ∀ j, Buf.rd (loop fmt stop o b h aligned) j =
      if o.toNat ≤ j ∧ j < stop.toNat then
        fmt.encode (fun c => Buf.rd b (o.toNat + 4*((j-o.toNat)/4) + c)) ((j-o.toNat)%4)
      else Buf.rd b j := by
  induction n generalizing o b with
  | zero =>
    rw [loop, dite_eq_right (show ¬ o < stop by change ¬ o.toNat < stop.toNat; omega)]
    exact ⟨rfl, fun j => by rw [Buf.ite_neg (by omega)]⟩
  | succ n ih =>
    have adv := offset_add (o := o) (n := 4) (by omega)
    rw [loop, dite_eq_left (show o < stop by change o.toNat < stop.toNat; omega)]
    obtain ⟨size, read⟩ := ih (o + (4 : Nat).toUSize) (swap fmt b o (by omega))
      (by rw [size_swap]; exact h) (by omega) (by omega)
    refine ⟨size.trans (size_swap ..), fun j => ?_⟩
    rw [read, adv]
    by_cases tail : o.toNat + 4 ≤ j ∧ j < stop.toNat
    · rw [Buf.ite_pos tail, Buf.ite_pos (by omega)]
      have e : o.toNat + 4 + 4*((j-(o.toNat+4))/4) = o.toNat + 4*((j-o.toNat)/4) := by omega
      have m : (j-(o.toNat+4)) % 4 = (j-o.toNat) % 4 := by omega
      rw [e, m]
      unfold encode
      split
      · rename_i c hc
        dsimp only
        rw [rd_swap, Buf.ite_neg (by omega)]
      · rfl
    · rw [Buf.ite_neg tail, rd_swap]
      by_cases head : o.toNat ≤ j ∧ j < o.toNat + 4
      · have e : 4*((j-o.toNat)/4) = 0 := by omega
        have m : (j-o.toNat) % 4 = j-o.toNat := by omega
        rw [Buf.ite_pos head, Buf.ite_pos (by omega), e, m]
        rfl
      · rw [Buf.ite_neg head, Buf.ite_neg (by omega)]

/-- Exchange red and blue of the two pixels at `o`. All loads come before the first store. -/
@[inline] private def pair (b : ByteArray) (o : USize)
    (h : o.toNat + 8 ≤ b.size ∧ b.size < USize.size) : ByteArray :=
  let r := load b o 0 (by omega)
  let u := load b o 2 (by omega)
  let r' := load b o 4 (by omega)
  let u' := load b o 6 (by omega)
  let b1 := store b o 0 u (by omega)
  let b2 := store b1 o 2 r (by simp only [b1, size_store]; omega)
  let b3 := store b2 o 4 u' (by simp only [b2, b1, size_store]; omega)
  store b3 o 6 r' (by simp only [b3, b2, b1, size_store]; omega)

private theorem size_pair (b : ByteArray) (o : USize) (h) : (pair b o h).size = b.size := by
  simp only [pair, size_store]

private theorem pair_eq (b : ByteArray) (o : USize) (h) (h1) (h2) :
    pair b o h = swap .bgra (swap .bgra b o h1) (o + (4 : Nat).toUSize) h2 := by
  have adv := offset_add (o := o) (n := 4) (by omega)
  apply Buf.ext_rd (by rw [size_pair, size_swap, size_swap])
  intro j _
  have l0 : o.toNat < b.size := by omega
  have l2 : o.toNat + 2 < b.size := by omega
  have l4 : o.toNat + 4 < b.size := by omega
  have l6 : o.toNat + 6 < b.size := by omega
  simp only [pair, swap, load_eq, store_eq, Buf.rd_wr, Buf.size_wr, adv, Nat.add_assoc,
    Nat.add_zero, Nat.reduceAdd, l0, l2, l4, l6, and_true]
  repeat' split
  all_goals first | rfl | omega

/-- Exchange red and blue two pixels at a time up to `mid`, then one at a time up to `stop`.
A round of two pixels tests less often for exclusive ownership of the buffer
(`docs/perf/experiments/upload-26.md`). -/
private def pairs (stop mid o : USize) (b : ByteArray)
    (h : stop.toNat ≤ b.size ∧ b.size < USize.size)
    (aligned : (stop.toNat-o.toNat) % 4 = 0)
    (even : mid.toNat ≤ stop.toNat ∧ (mid.toNat-o.toNat) % 8 = 0) : ByteArray :=
  if lt : o < mid then
    have lt' : o.toNat < mid.toNat := lt
    have advance := offset_add (o := o) (n := 8) (by omega)
    pairs stop mid (o + (8 : Nat).toUSize) (pair b o (by omega))
      (by rw [size_pair]; exact h) (by omega) (by omega)
  else loop .bgra stop o b h aligned
termination_by mid.toNat-o.toNat
decreasing_by omega

private theorem pairs_eq (stop mid : USize) (n : Nat) (o : USize) (b : ByteArray) (h) (aligned)
    (even) (last : mid.toNat ≤ o.toNat + 8*n) :
    pairs stop mid o b h aligned even = loop .bgra stop o b h aligned := by
  induction n generalizing o b with
  | zero => rw [pairs, dite_eq_right (show ¬ o < mid by change ¬ o.toNat < mid.toNat; omega)]
  | succ n ih =>
    rw [pairs]
    split
    · rename_i lt
      have lt' : o.toNat < mid.toNat := lt
      have a4 := offset_add (o := o) (n := 4) (by omega)
      have a8 := offset_add (o := o) (n := 8) (by omega)
      have a44 := offset_add (o := o + (4 : Nat).toUSize) (n := 4) (by omega)
      have next : o + (4 : Nat).toUSize + (4 : Nat).toUSize = o + (8 : Nat).toUSize :=
        USize.toNat_inj.mp (by omega)
      rw [ih _ _ _ _ _ (by omega)]
      conv => rhs; rw [loop, dite_eq_left (show o < stop by change o.toNat < stop.toNat; omega),
        loop, dite_eq_left (show o + (4 : Nat).toUSize < stop by
          change (o + (4 : Nat).toUSize).toNat < stop.toNat; omega)]
      simp only [next, pair_eq b o (by omega) (by omega) (by rw [size_swap]; omega)]
    · rfl

/-- Skip the pass over the copied pixels for RGBA, and take BGRA in pairs up to `mid`. -/
@[inline] private def convert (fmt : PixelFormat) (stop mid o : USize) (b : ByteArray)
    (h : stop.toNat ≤ b.size ∧ b.size < USize.size)
    (aligned : (stop.toNat-o.toNat) % 4 = 0)
    (even : mid.toNat ≤ stop.toNat ∧ (mid.toNat-o.toNat) % 8 = 0) : ByteArray :=
  match fmt with
  | .rgba => b
  | .bgra => pairs stop mid o b h aligned even
  | other => loop other stop o b h aligned

private theorem convert_spec (fmt : PixelFormat) (stop mid : USize) (n : Nat) (o : USize)
    (b : ByteArray) (h) (aligned) (even) (last : stop.toNat = o.toNat + 4*n) :
    (convert fmt stop mid o b h aligned even).size = b.size ∧
    ∀ j, Buf.rd (convert fmt stop mid o b h aligned even) j =
      if o.toNat ≤ j ∧ j < stop.toNat then
        fmt.encode (fun c => Buf.rd b (o.toNat + 4*((j-o.toNat)/4) + c)) ((j-o.toNat)%4)
      else Buf.rd b j := by
  cases fmt
  case rgba =>
    refine ⟨rfl, fun j => ?_⟩
    simp only [convert]
    split
    · have lt : (j-o.toNat) % 4 < 4 := Nat.mod_lt _ (by decide)
      have e : j = o.toNat + 4*((j-o.toNat)/4) + (j-o.toNat)%4 := by omega
      have chan (f : Nat → UInt8) (k : Nat) (hk : k < 4) : encode .rgba f k = f k := by
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> rfl
      rw [chan _ _ lt, ← e]
    · rfl
  case bgra =>
    simp only [convert, pairs_eq stop mid n o b h aligned even (by omega)]
    exact loop_spec _ stop n o b h aligned last
  all_goals exact loop_spec _ stop n o b h aligned last

/-- Append server byte `i` of the pixels starting at `base`: one step of the reference. -/
private def emit (fmt : PixelFormat) (b : ByteArray) (base : Nat) (dst : ByteArray)
    (i : Nat) : ByteArray :=
  dst.push (fmt.encode (fun c => Buf.rd b (base + 4*(i/4) + c)) (i%4))

private theorem push_spec (g : Nat → UInt8) (n : Nat) (dst : ByteArray) :
    (Fold.range 0 n dst fun a i => a.push (g i)).size = dst.size + n ∧
    ∀ j, j < dst.size + n → Buf.rd (Fold.range 0 n dst fun a i => a.push (g i)) j =
      if j < dst.size then Buf.rd dst j else g (j-dst.size) :=
  Fold.range_induction (β := ByteArray)
    (fun i b => b.size = dst.size+i ∧ ∀ j, j < dst.size+i → Buf.rd b j =
      if j < dst.size then Buf.rd dst j else g (j-dst.size))
    (Nat.zero_le n) _ _ ⟨rfl, fun j hj => by rw [Buf.ite_pos (by omega)]⟩
    (fun i b _ _ ⟨size, read⟩ => by
      refine ⟨by rw [ByteArray.size_push, size]; omega, fun j hj => ?_⟩
      rw [Buf.rd_push, size]
      by_cases old : j < dst.size+i
      · rw [Buf.ite_pos old, read j old]
      · have e : j = dst.size+i := by omega
        rw [Buf.ite_neg old, Buf.ite_pos e, Buf.ite_neg (by omega), e, Nat.add_sub_cancel_left])

private theorem append_eq (src dst : ByteArray) (base n : Nat) :
    src.copySlice base dst dst.size n = dst ++ src.extract base (base+n) := by
  rw [ByteArray.copySlice_eq_append]
  have : dst.data.size = dst.size := rfl
  simp [this]

private theorem size_append (src dst : ByteArray) (base n : Nat) (fits : base+n ≤ src.size) :
    (src.copySlice base dst dst.size n).size = dst.size+n := by
  rw [append_eq, ByteArray.size_append, ByteArray.size_extract]
  omega

private theorem rd_append (src dst : ByteArray) (base n : Nat) (fits : base+n ≤ src.size)
    (j : Nat) (hj : j < dst.size+n) :
    Buf.rd (src.copySlice base dst dst.size n) j =
      if j < dst.size then Buf.rd dst j else Buf.rd src (base+(j-dst.size)) := by
  have size := size_append src dst base n fits
  rw [append_eq] at size ⊢
  have h : j < (dst ++ src.extract base (base+n)).size := by omega
  split
  · rename_i old
    simp only [Buf.rd, h, old, dite_true]
    exact ByteArray.getElem_append_left old
  · have inside : base+(j-dst.size) < src.size := by omega
    simp only [Buf.rd, h, inside, dite_true]
    rw [ByteArray.getElem_append_right (by omega), ByteArray.getElem_extract]

/-- Append `n` pixels of `src`, starting at byte `base`, in server order: a bulk copy, then
an exchange in place. Runs outside the source or the address range push byte by byte. -/
def appendRow (fmt : PixelFormat) (src : ByteArray) (base n : Nat) (dst : ByteArray) :
    ByteArray :=
  let start := dst.size
  let stop := start + 4*n
  if ok : base + 4*n ≤ src.size ∧ stop < USize.size then
    have startEq : start.toUSize.toNat = start := by
      rw [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt (show _ < USize.size by omega)]
    have stopEq : stop.toUSize.toNat = stop := by
      rw [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt ok.2]
    have midEq : (start + 8*(n/2)).toUSize.toNat = start + 8*(n/2) := by
      rw [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt (show _ < USize.size by omega)]
    convert fmt stop.toUSize (start + 8*(n/2)).toUSize start.toUSize
      (src.copySlice base dst start (4*n))
      (by rw [size_append _ _ _ _ ok.1]; omega) (by omega) (by omega)
  else Fold.range 0 (4*n) dst (emit fmt src base)

/-- Appending a run in place equals pushing its server bytes one by one. -/
theorem appendRow_eq (fmt : PixelFormat) (src : ByteArray) (base n : Nat) (dst : ByteArray) :
    appendRow fmt src base n dst = Fold.range 0 (4*n) dst fun out i =>
      out.push (fmt.encode (fun c => Buf.rd src (base + 4*(i/4) + c)) (i%4)) := by
  unfold appendRow
  dsimp only
  split
  · rename_i ok
    have startEq : dst.size.toUSize.toNat = dst.size := by
      rw [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt (show _ < USize.size by omega)]
    have stopEq : (dst.size+4*n).toUSize.toNat = dst.size+4*n := by
      rw [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt ok.2]
    have midEq : (dst.size+8*(n/2)).toUSize.toNat = dst.size+8*(n/2) := by
      rw [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt (show _ < USize.size by omega)]
    have copied := size_append src dst base (4*n) ok.1
    obtain ⟨size, read⟩ := convert_spec fmt (dst.size+4*n).toUSize (dst.size+8*(n/2)).toUSize n
      dst.size.toUSize (src.copySlice base dst dst.size (4*n)) (by omega) (by omega) (by omega)
      (by omega)
    obtain ⟨refSize, refRead⟩ := push_spec
      (fun i => fmt.encode (fun c => Buf.rd src (base + 4*(i/4) + c)) (i%4)) (4*n) dst
    apply Buf.ext_rd (size.trans (copied.trans refSize.symm))
    intro j hj
    rw [size, copied] at hj
    refine Eq.trans ?_ (refRead j hj).symm
    rw [read, startEq, stopEq]
    by_cases old : j < dst.size
    · rw [Buf.ite_neg (by omega), Buf.ite_pos old, rd_append _ _ _ _ ok.1 _ hj, Buf.ite_pos old]
    · rw [Buf.ite_pos (by omega), Buf.ite_neg old]
      have lt : (j-dst.size)%4 < 4 := Nat.mod_lt _ (by decide)
      generalize ek : (j-dst.size)%4 = k at lt
      unfold encode
      split
      · rename_i c hc
        have hc4 : c < 4 := by
          have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> cases fmt <;> simp [PixelFormat.src] at hc <;> omega
        dsimp only
        rw [rd_append _ _ _ _ ok.1 _ (by omega), Buf.ite_neg (by omega)]
        congr 1
        omega
      · rfl
  · rfl

/-- Pixels copied and then exchanged at a time by `toServerRow`: 4 KiB. -/
def block : Nat := 1024

/-- Convert a whole buffer block by block. A buffer that ends inside a pixel takes the
reference path. -/
def toServerRow (fmt : PixelFormat) (row : ByteArray) : ByteArray :=
  let n := row.size / 4
  if row.size % 4 = 0 then
    Fold.range 0 ((n + (block-1)) / block) (ByteArray.emptyWithCapacity row.size) fun dst i =>
      appendRow fmt row (4*(block*i)) (min block (n - block*i)) dst
  else PixelFormat.toServerRow fmt row

/-- P-1 and R-10. The block loop is the reference conversion, for every format and buffer. -/
@[csimp] theorem toServerRow_eq_fast : @PixelFormat.toServerRow = @toServerRow := by
  funext fmt row
  unfold toServerRow
  dsimp only
  split
  · rename_i whole
    generalize en : row.size / 4 = n
    have total : row.size = 4*n := by omega
    have key := Fold.range_induction (β := ByteArray)
      (fun i b => b.size = 4 * min (block*i) n ∧ ∀ j, j < b.size →
        Buf.rd b j = fmt.encode (fun c => Buf.rd row (j - j%4 + c)) (j%4))
      (Nat.zero_le ((n + (block-1)) / block)) (ByteArray.emptyWithCapacity row.size)
      (fun dst i => appendRow fmt row (4*(block*i)) (min block (n - block*i)) dst)
      ⟨by rw [Buf.size_emptyWithCapacity]; omega,
        fun j hj => absurd hj (by rw [Buf.size_emptyWithCapacity]; omega)⟩
      (by
        intro i b _ hi ⟨size, read⟩
        have room : block*i < n := by simp only [block] at hi ⊢; omega
        obtain ⟨size', read'⟩ := push_spec
          (fun k => fmt.encode (fun c => Buf.rd row (4*(block*i) + 4*(k/4) + c)) (k%4))
          (4 * min block (n - block*i)) b
        have next : block*(i+1) = block*i + block := Nat.mul_succ ..
        rw [appendRow_eq]
        refine ⟨size'.trans (by omega), fun j hj => ?_⟩
        have hj' : j < b.size + 4 * min block (n - block*i) := size' ▸ hj
        refine (read' j hj').trans ?_
        split
        · rename_i old
          exact read j old
        · have e : 4*(block*i) + 4*((j-b.size)/4) = j - j%4 := by omega
          have m : (j-b.size)%4 = j%4 := by omega
          simp only [e, m])
    obtain ⟨size, read⟩ := key
    have cover : n ≤ block * ((n + (block-1)) / block) := by simp only [block]; omega
    have ref := Buf.build_spec row.size
      fun j => fmt.encode (fun c => Buf.rd row (j - j%4 + c)) (j%4)
    apply Buf.ext_rd (ref.1.trans (by rw [size]; omega))
    intro j hj
    have hj' : j < row.size := ref.1 ▸ hj
    exact (ref.2 j hj').trans (read j (by rw [size]; omega)).symm
  · rfl

end LeanGtk.PixelFormat.Fast
