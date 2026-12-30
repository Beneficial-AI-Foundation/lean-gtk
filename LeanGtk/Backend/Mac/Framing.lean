import LeanGtk.Core.Bytes.Lemmas
import LeanGtk.Core.Bytes.Reader
import LeanGtk.Core.Bytes.Writer

/-! # Reading a record and writing it are the same (Plan.md §4.10 B-1; docs/readers-mac.md)

The layouts that the AppKit shim and Lean share are fixed. A decoder of such a layout is right if it reads
exactly the bytes that the writer of the table gives. `Front` relates a reader in the middle of a record to
the writer of the bytes that were read so far. Each read is one step of it in both directions: what was read
extends the writer, and what the writer wrote is read. No code uses this module.
-/
namespace LeanGtk.Mac.Framing
open Bytes

/-- The reader has read exactly what the writer wrote, from a buffer that it may read to the end. -/
structure Front (b : ByteArray) (w : Writer) (r : Reader) : Prop where
  bytes : r.bytes = b
  pos : r.pos = w.size
  stop : r.stop = b.size
  wrote : w.Extends b

variable {b v : ByteArray} {w : Writer} {r s : Reader} {n : Nat}

/-- Nothing was read yet. -/
theorem Front.start (b : ByteArray) (n : Nat) (source : String) :
    Front b (Writer.empty n) (Reader.ofBytes b source) :=
  ⟨rfl,rfl,rfl,Nat.zero_le _,fun _ h => absurd h (Nat.not_lt_zero _)⟩

private theorem push_extends {x : UInt8} (h : w.Extends b) (next : b[w.size]? = some x) :
    (w.u8 x).Extends b := by
  have room : w.size < b.size := by
    by_cases small : w.size < b.size
    · exact small
    · rw [getElem?_neg b w.size small] at next; contradiction
  refine ⟨by rw [Writer.size_u8]; omega,fun i lt => ?_⟩
  rw [Writer.size_u8] at lt
  rw [Writer.getElem?_u8]
  split
  · exact h.2 i (by assumption)
  · have same : i = w.size := by omega
    subst same
    simpa using next

private theorem byte_some (r : Reader) (at_ : r.pos = n) (i : Nat) (h : r.pos + i < r.stop) :
    r.bytes[n + i]? = some (r.byte i h) := by
  subst at_
  exact getElem?_pos r.bytes _ (Nat.lt_of_lt_of_le h r.stop_le_size)

private theorem split32 (a b c d : UInt8) :
    let x := UInt32.ofNat (((d.toNat * 256 + c.toNat) * 256 + b.toNat) * 256 + a.toNat)
    x.toUInt8 = a ∧ (x >>> 8).toUInt8 = b ∧ (x >>> 16).toUInt8 = c ∧ (x >>> 24).toUInt8 = d := by
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  refine ⟨?_,?_,?_,?_⟩ <;> apply UInt8.toNat.inj <;>
    simp [UInt32.toNat_shiftRight,Nat.shiftRight_eq_div_pow] <;> omega

/-- A word that was read is the next word of the record. -/
theorem Front.read32 {x : UInt32} (h : Front b w r) (ok : r.u32le = .ok (x,s)) : Front b (w.u32le x) s := by
  have step := Reader.u32le_step ok
  obtain ⟨rfl,pos,stop,wrote⟩ := h
  have room : r.pos + 4 ≤ r.stop := by have := s.pos_le_stop; rw [step.pos,step.stop] at this; exact this
  refine ⟨step.bytes,by rw [step.pos,pos,Writer.size_u32le],step.stop.trans stop,?_⟩
  unfold Reader.u32le at ok
  rw [Reader.take_pos _ _ _ room] at ok
  cases ok
  obtain ⟨e0,e1,e2,e3⟩ := split32 (r.byte 0 (by omega)) (r.byte 1 (by omega)) (r.byte 2 (by omega))
    (r.byte 3 (by omega))
  have b0 := byte_some r pos 0 (by omega)
  have b1 := byte_some r pos 1 (by omega)
  have b2 := byte_some r pos 2 (by omega)
  have b3 := byte_some r pos 3 (by omega)
  unfold Writer.u32le Reader.le32
  rw [e0,e1,e2,e3]
  refine push_extends (push_extends (push_extends (push_extends wrote b0) ?_) ?_) ?_
  · rw [Writer.size_u8]; exact b1
  · rw [Writer.size_u8,Writer.size_u8]; exact b2
  · rw [Writer.size_u8,Writer.size_u8,Writer.size_u8]; exact b3

/-- The next word of the record is read. -/
theorem Front.write32 {x : UInt32} (h : Front b w r) (more : (w.u32le x).Extends b) :
    ∃ s, r.u32le = .ok (x,s) ∧ Front b (w.u32le x) s := by
  obtain ⟨rfl,pos,stop,_⟩ := h
  have room := more.1
  rw [Writer.size_u32le] at room
  exact ⟨_,Reader.u32le_write pos (by omega) more,rfl,by simp [Reader.advance,pos,Writer.size_u32le],stop,more⟩

private theorem i32_word (r : Reader) : r.i32le = (r.u32le).map fun p => (p.1.toInt32,p.2) := by
  unfold Reader.i32le Reader.u32le Reader.take
  split <;> rfl

/-- A signed word that was read is the next word of the record. -/
theorem Front.readInt {x : Int32} (h : Front b w r) (ok : r.i32le = .ok (x,s)) : Front b (w.i32le x) s := by
  rw [i32_word] at ok
  cases read : r.u32le with
  | error e => rw [read] at ok; contradiction
  | ok p =>
    rw [read] at ok
    cases ok
    exact h.read32 read

/-- The next signed word of the record is read. -/
theorem Front.writeInt {x : Int32} (h : Front b w r) (more : (w.i32le x).Extends b) :
    ∃ s, r.i32le = .ok (x,s) ∧ Front b (w.i32le x) s := by
  obtain ⟨s,read,front⟩ := h.write32 (x := x.toUInt32) more
  exact ⟨s,by rw [i32_word,read]; rfl,front⟩

/-- Bytes that were read are the next bytes of the record. -/
theorem Front.readBytes (h : Front b w r) (ok : r.bytesN n = .ok (v,s)) :
    v.size = n ∧ Front b (w.append v) s := by
  have step := Reader.bytesN_step ok
  obtain ⟨size,same⟩ := Reader.bytesN_ok ok
  obtain ⟨rfl,pos,stop,wrote⟩ := h
  obtain ⟨total,keeps,adds⟩ := Writer.append_spec w v
  have room := s.pos_le_stop
  rw [step.pos,step.stop,stop,pos] at room
  refine ⟨size,step.bytes,by rw [step.pos,pos,total,size],step.stop.trans stop,by omega,fun i lt => ?_⟩
  by_cases early : i < w.size
  · rw [wrote.2 i early,keeps.2 i early]
  · have late := adds (i - w.size) (by omega)
    have at_ : w.size + (i - w.size) = i := by omega
    have inside : i - w.size < v.size := by omega
    have byte := same (i - w.size) inside
    simp only [pos,at_] at byte
    rw [at_] at late
    rw [late,getElem?_pos v _ inside,byte,getElem?_pos]

/-- The next bytes of the record are read. -/
theorem Front.writeBytes (h : Front b w r) (more : (w.append v).Extends b) :
    ∃ s, r.bytesN v.size = .ok (v,s) ∧ Front b (w.append v) s := by
  obtain ⟨total,_,adds⟩ := Writer.append_spec w v
  have room := more.1
  obtain ⟨source,pos,stop,wrote⟩ := h
  have ok := (Reader.bytesN_isOk_iff r v.size).2 (by unfold Reader.remaining; omega)
  cases read : r.bytesN v.size with
  | error e => rw [read] at ok; contradiction
  | ok p =>
    obtain ⟨u,s⟩ := p
    obtain ⟨size,same⟩ := Reader.bytesN_ok read
    have eq : u = v := by
      apply ByteArray.ext_getElem size
      intro i h1 h2
      have written := adds i h2
      rw [← more.2 _ (by omega),← pos] at written
      rw [same i h1]
      simp only [source]
      rw [getElem?_pos v i h2] at written
      rw [getElem?_pos b (r.pos + i) (by omega)] at written
      exact Option.some.inj written
    subst eq
    exact ⟨s,rfl,(Front.readBytes ⟨source,pos,stop,wrote⟩ read).2⟩

/-- A record that was read to its end is what the writer wrote, with nothing after it. -/
theorem Front.finish (h : Front b w r) (over : r.remaining = 0) : b = w.bytes := by
  obtain ⟨_,pos,stop,wrote⟩ := h
  have room := wrote.1
  unfold Reader.remaining at over
  have size : b.size = w.bytes.size := by
    have : w.size = w.bytes.size := rfl
    omega
  apply ByteArray.ext_getElem size
  intro i h1 h2
  have same := wrote.2 i h2
  rw [getElem?_pos b i h1,getElem?_pos w.bytes i h2] at same
  exact Option.some.inj same

/-- The number of bytes that are left. -/
theorem Front.left (h : Front b w r) : r.remaining = b.size - w.size := by
  unfold Reader.remaining
  rw [h.stop,h.pos]

/-- The end is accepted exactly where nothing is left. -/
theorem expectEnd_ok {u : Unit} (ok : r.expectEnd = .ok (u,s)) : r.remaining = 0 := by
  unfold Reader.expectEnd Reader.atEnd at ok
  split at ok
  next over => simp only [decide_eq_true_eq] at over; unfold Reader.remaining; omega
  next => contradiction

/-- Nothing is left, so the end is accepted. -/
theorem expectEnd_done (over : r.remaining = 0) : r.expectEnd = .ok ((),r) := by
  have := r.pos_le_stop
  unfold Reader.remaining at over
  unfold Reader.expectEnd Reader.atEnd
  rw [ite_eq_left]
  simp only [decide_eq_true_eq]
  omega

/-- Both steps of a successful computation succeed. -/
theorem bind_ok {α β : Type} {x : Result α} {f : α → Result β} {y : β} (h : (x >>= f) = .ok y) :
    ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => contradiction
  | ok a => exact ⟨a,rfl,h⟩

/-- A computation goes on with the value of its first step. -/
theorem ok_bind {α β : Type} {x : Result α} {f : α → Result β} {a : α} (h : x = .ok a) :
    (x >>= f) = f a := by rw [h]; rfl

/-- The same two facts for the end of a decoder, which drops the reader. -/
theorem discard_ok {u : Unit} (ok : (discard r.expectEnd : Result Unit) = .ok u) : r.remaining = 0 := by
  cases e : r.expectEnd with
  | error _ => rw [e] at ok; contradiction
  | ok p => exact expectEnd_ok e

/-- With nothing left the end of a decoder succeeds. -/
theorem discard_done (over : r.remaining = 0) : (discard r.expectEnd : Result Unit) = .ok () := by
  rw [expectEnd_done over]
  rfl

/-- The two words of a 64-bit number, low word first, and the number of two words. -/
theorem halves (x : UInt64) : x.toUInt32.toUInt64 ||| ((x >>> 32).toUInt32.toUInt64 <<< 32) = x := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp only [UInt64.toBitVec_or,UInt64.toBitVec_shiftLeft,UInt64.toBitVec_shiftRight,UInt32.toBitVec_toUInt64,
    UInt64.toBitVec_toUInt32,BitVec.getLsbD_or,BitVec.getLsbD_setWidth]
  have amount : UInt64.toBitVec 32 % 64 = 32#64 := rfl
  simp only [amount,BitVec.shiftLeft_eq',BitVec.ushiftRight_eq',BitVec.getLsbD_shiftLeft,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight,BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,h,decide_true,Bool.true_and]
  by_cases low : i < 32
  · simp [low]
  · have e : 32 + (i - 32) = i := by omega
    have small : i - 32 < 32 := by omega
    simp [low,e,small]
    omega

/-- The two words that a 64-bit number was read from are its low and its high word. -/
theorem joined (lo hi : UInt32) :
    let x := lo.toUInt64 ||| (hi.toUInt64 <<< 32)
    x.toUInt32 = lo ∧ (x >>> 32).toUInt32 = hi := by
  constructor <;> apply UInt32.eq_of_toBitVec_eq <;> ext i h <;> simp <;> grind

/-- The four bytes of a word at the start of a record. -/
def tag (x : UInt32) : ByteArray := ((Writer.empty 4).u32le x).bytes

/-- The first word that is read is the one whose bytes are at the start. -/
theorem first_word {x : UInt32} {source : String} (ok : (Reader.ofBytes b source).u32le = .ok (x,s)) :
    b.extract 0 4 = tag x := by
  obtain ⟨_,_,_,room,same⟩ := (Front.start b 4 source).read32 ok
  have four : ((Writer.empty 4).u32le x).size = 4 := by rw [Writer.size_u32le]; rfl
  rw [four] at room same
  apply ByteArray.ext_getElem
  · rw [ByteArray.size_extract]
    show min 4 b.size - 0 = ((Writer.empty 4).u32le x).size
    omega
  · intro i h1 h2
    have lt : i < 4 := by have : i < ((Writer.empty 4).u32le x).size := h2; omega
    have e := same i lt
    rw [getElem?_pos b i (by omega),getElem?_pos _ i h2] at e
    simp only [ByteArray.getElem_extract,Nat.zero_add]
    exact Option.some.inj e

/-- Different words have different bytes. -/
theorem tag_inj {x y : UInt32} (h : tag x = tag y) : x = y := by
  have read (z : UInt32) := (Front.start (tag z) 4 "").write32 (x := z) (Writer.Extends.refl _)
  obtain ⟨_,a,_⟩ := read x
  obtain ⟨_,b,_⟩ := read y
  rw [h,b] at a
  cases a
  rfl

end LeanGtk.Mac.Framing
