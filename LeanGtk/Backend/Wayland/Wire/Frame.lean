import LeanGtk.Core.Bytes.Lemmas

/-!
# Wayland stream frames (Plan.md §3.4, §4.10 B-1/B-2)

[Wire format](https://wayland.freedesktop.org/docs/book/Protocol.html#wire-format).
The connection supplies host byte order. Each message contains two words
followed by whole argument words. Padding inside arguments is unspecified.
The interface layer resolves object IDs and opcodes and handles ancillary
file descriptors, which contribute no bytes to the frame.
-/

namespace LeanGtk.Wayland.Wire
open Bytes

/-- Host byte order, explicit for deterministic replay. -/
inductive Endian where
  | little
  | big
  deriving DecidableEq, Repr

/-- Append a word in message order. -/
def Endian.write32 : Endian → Writer → UInt32 → Writer
  | .little => Writer.u32le
  | .big => Writer.u32be

/-- Read a word in message order. -/
def Endian.read32 : Endian → Reader → Result (UInt32 × Reader)
  | .little => Reader.u32le
  | .big => Reader.u32be

/-- A raw request or event, with argument bytes in connection order. -/
structure Frame where
  objectId : UInt32
  opcode : UInt16
  body : ByteArray
  deriving DecidableEq

namespace Frame

/-- Header with total byte count widened before doing arithmetic. -/
structure Header where
  objectId : UInt32
  opcode : UInt16
  size : Nat
  deriving DecidableEq, Repr

/-- Recompute the message size from the argument bytes. -/
def header (f : Frame) : Header := ⟨f.objectId,f.opcode,8+f.body.size⟩

/-- Zero is a null reference, never a sender. The largest multiple of
four representable in the high half of a word is 65532. -/
def Header.Valid (h : Header) (lim : Limits) : Prop :=
  h.objectId ≠ 0 ∧ 8 ≤ h.size ∧ h.size ≤ 65532 ∧ h.size % 4 = 0 ∧ h.size ≤ lim.displayReply

/-- Validate lengths before copying any argument bytes or requesting more data. -/
def Header.check (h : Header) (lim : Limits) (start : Nat) : Result Unit :=
  if h.objectId = 0 then .error (.malformed "Wayland" start "null sender")
  else if h.size < 8 ∨ h.size > 65532 ∨ h.size % 4 ≠ 0 then
    .error (.malformed "Wayland" (start+4) "invalid message size")
  else lim.check .displayReply h.size

/-- The executable validator implements the header predicate. -/
theorem Header.check_iff (h : Header) (lim : Limits) (start : Nat) :
    h.check lim start = .ok () ↔ h.Valid lim := by
  simp [check,Valid,Limits.check,Limits.get]
  grind

/-- Pack the byte size above the low sixteen opcode bits. -/
def Header.control (h : Header) : UInt32 := (h.size * 65536 + h.opcode.toNat).toUInt32

/-- Two connection-order words. Only encode after checking the full length. -/
def Header.fixed (h : Header) (e : Endian) : Writer :=
  e.write32 (e.write32 (.empty 8) h.objectId) h.control

/-- Reject an unaligned body instead of guessing an argument's padding. -/
def encode (lim : Limits) (e : Endian) (f : Frame) : Result ByteArray := do
  f.header.check lim 0
  return (f.header.fixed e).bytes ++ f.body

private def atPos {α : Type} (read : Reader → Result (α × Reader))
    (b : ByteArray) (pos : Nat) : Result α :=
  (read (.ofBytesAt b pos "Wayland")).map Prod.fst

/-- Read two words without trusting the declared length. -/
def readHeader (e : Endian) (b : ByteArray) (start : Nat := 0) : Result Header := do
  let id ← atPos e.read32 b start
  let ctrl ← atPos e.read32 b (start+4)
  return ⟨id,ctrl.toUInt16,ctrl.toNat / 65536⟩

private def slice (b : ByteArray) (pos n : Nat) : Result ByteArray :=
  atPos (fun r => r.bytesN n) b pos

/-- Both offsets are absolute. Need specifies the minimum buffer size for
the next step. Done points at the first unconsumed byte. -/
inductive Scan where
  | need (endOffset : Nat)
  | done (frame : Frame) (next : Nat)
  deriving DecidableEq

private def payload (b : ByteArray) (start : Nat) (h : Header) : Result Scan :=
  if b.size < start+h.size then .ok (.need (start+h.size))
  else match slice b (start+8) (h.size-8) with
    | .error e => .error e
    | .ok body => .ok (.done ⟨h.objectId,h.opcode,body⟩ (start+h.size))

/-- Incremental framing without copying the suffix. A partial payload
requires no allocation for the declared variable-length sections. -/
def scan (lim : Limits) (e : Endian) (b : ByteArray) (start : Nat := 0) : Result Scan :=
  if start > b.size then .error (.malformed "Wayland" start "past end")
  else match lim.check .displayReply 8 with
    | .error e => .error e
    | .ok () =>
      if b.size < start+8 then .ok (.need (start+8))
      else match readHeader e b start with
        | .error e => .error e
        | .ok h =>
          match h.check lim start with
          | .error e => .error e
          | .ok () => payload b start h

/-- Parse exactly one frame, rejecting truncation and trailing bytes. -/
def decode (lim : Limits) (e : Endian) (b : ByteArray) : Result Frame :=
  match scan lim e b with
  | .error e => .error e
  | .ok (.need _) => .error (.malformed "Wayland" b.size "incomplete message")
  | .ok (.done f next) =>
    if next ≠ b.size then .error (.malformed "Wayland" next "extra bytes")
    else .ok f

private theorem slice_size {b : ByteArray} {pos n : Nat} {v : ByteArray}
    (h : slice b pos n = .ok v) : v.size = n := by
  simp only [slice,atPos] at h
  cases eq : (Reader.ofBytesAt b pos "Wayland").bytesN n with
  | error => rw [eq] at h; contradiction
  | ok pair =>
    obtain ⟨bytes,r⟩ := pair
    rw [eq] at h
    cases h
    exact (Reader.bytesN_ok eq).1

/-- Incomplete frames require strictly more bytes within the cap.
Completed frames consume precisely the declared words, preserving the suffix. -/
def Progress (lim : Limits) (e : Endian) (b : ByteArray) (start : Nat) : Scan → Prop
  | .need n => start ≤ b.size ∧ b.size < n ∧ n ≤ start + lim.displayReply ∧ (n-start)%4 = 0
  | .done f next =>
    f.header.Valid lim ∧ readHeader e b start = .ok f.header ∧ next = start + f.header.size ∧
    start+8 ≤ next ∧ next ≤ b.size ∧ slice b (start+8) f.body.size = .ok f.body

private theorem payload_ok {lim : Limits} {e : Endian} {b : ByteArray} {start : Nat} {h : Header}
    {res : Scan} (hs : start ≤ b.size) (rh : readHeader e b start = .ok h)
    (hv : h.Valid lim) (ok : payload b start h = .ok res) : Progress lim e b start res := by
  have ⟨_,lo,_,aligned,cap⟩ := hv
  unfold payload at ok
  split at ok
  · cases ok
    exact ⟨hs,by assumption,by omega,by simpa using aligned⟩
  split at ok <;> try contradiction
  next body hb =>
    cases ok
    have sz := slice_size hb
    have he : (header ⟨h.objectId,h.opcode,body⟩) = h := by
      simp [header,show 8+body.size = h.size by omega]
    simp only [Progress,he,sz]
    exact ⟨hv,rh,trivial,by omega,by omega,hb⟩

/-- Every completed step consumes at least the fixed header and at most
one capped frame. The argument bytes are exact. -/
theorem scan_progress {lim : Limits} {e : Endian} {b : ByteArray} {start : Nat} {res : Scan}
    (h : scan lim e b start = .ok res) : Progress lim e b start res := by
  unfold scan at h
  split at h
  · contradiction
  rename_i hs
  split at h
  · contradiction
  rename_i hu
  have bound : 8 ≤ lim.displayReply := (Limits.check_eq_ok_iff ..).mp hu
  split at h
  · cases h
    exact ⟨by omega,by assumption,by omega,by simp⟩
  split at h
  · contradiction
  rename_i hd rh
  split at h
  · contradiction
  rename_i hc
  exact payload_ok (by omega) rh ((Header.check_iff ..).mp hc) h

/-- The decoder never waits for more than one message of the largest size. -/
theorem scan_need {lim : Limits} {e : Endian} {b : ByteArray} {start n : Nat}
    (h : scan lim e b start = .ok (.need n)) : n ≤ start + 65532 := by
  unfold scan at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · cases h; omega
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i hc
  have valid := ((Header.check_iff ..).mp hc).2.2.1
  unfold payload at h
  split at h
  · cases h; omega
  · split at h <;> simp at h

/-- No unconsumed bytes are accepted by the strict decoder. -/
theorem decode_ok {lim : Limits} {e : Endian} {b : ByteArray} {f : Frame}
    (h : decode lim e b = .ok f) : Progress lim e b 0 (.done f b.size) := by
  unfold decode at h
  split at h
  · contradiction
  · contradiction
  rename_i f n ok
  split at h
  · contradiction
  rename_i hn
  cases h
  rw [← show n = b.size by omega]
  exact scan_progress ok

private theorem word (e : Endian) (w : Writer) (x : UInt32) (b : ByteArray)
    (h : (e.write32 w x).Extends b) :
    w.Extends b ∧ atPos e.read32 b w.size = .ok x := by
  have hs := h.1
  cases e with
  | big =>
    refine ⟨(w.extends_u32be x).trans h,?_⟩
    simp only [Endian.write32,Writer.size_u32be] at h hs
    simp only [atPos,Endian.read32]
    rw [Reader.u32be_write (w := w) (x := x) (by simp [Reader.ofBytesAt]; omega) hs h]
    rfl
  | little =>
    refine ⟨(w.extends_u32le x).trans h,?_⟩
    simp only [Endian.write32,Writer.size_u32le] at h hs
    simp only [atPos,Endian.read32]
    rw [Reader.u32le_write (w := w) (x := x) (by simp [Reader.ofBytesAt]; omega) hs h]
    rfl

private theorem word_size (e : Endian) (w : Writer) (x : UInt32) :
    (e.write32 w x).size = w.size+4 := by
  cases e
  · exact Writer.size_u32le ..
  · exact Writer.size_u32be ..

/-- Both host orders use an eight-byte header. -/
theorem fixed_size (h : Header) (e : Endian) : (h.fixed e).bytes.size = 8 := by
  change (h.fixed e).size = 8
  simp only [Header.fixed,word_size]
  rfl

private theorem appended (w : Writer) (data : ByteArray) : w.Extends (w.bytes ++ data) := by
  constructor
  · simp [Writer.size]
  · intro i hi
    have hi' : i < w.bytes.size := hi
    simp [getElem?_def,hi']; omega

/-- Valid sizes and opcodes never overlap or overflow the packed word. -/
theorem Header.unpack {lim : Limits} {h : Header} (hv : h.Valid lim) :
    h.control.toUInt16 = h.opcode ∧ h.control.toNat / 65536 = h.size := by
  have hs := hv.2.2.1
  have ho := h.opcode.toNat_lt
  have ctrl : h.control.toNat = h.size * 65536 + h.opcode.toNat := by
    unfold control
    rw [Nat.toUInt32,UInt32.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  constructor
  · apply UInt16.toNat_inj.mp
    rw [UInt32.toNat_toUInt16,ctrl]
    omega
  · omega

/-- Exact header recovery in front of arbitrary bytes. -/
theorem read_fixed {lim : Limits} {h : Header} (hv : h.Valid lim) (e : Endian) (data : ByteArray) :
    readHeader e ((h.fixed e).bytes ++ data) = .ok h := by
  have hb := appended (h.fixed e) data
  unfold Header.fixed at hb
  obtain ⟨s,ctrl⟩ := word _ _ _ _ hb
  have obj := (word _ _ _ _ s).2
  have empty : (Writer.empty 8).size = 0 := rfl
  simp only [word_size,empty,Nat.reduceAdd] at ctrl obj
  simp [readHeader,Header.fixed,obj,ctrl,(Header.unpack hv).1,(Header.unpack hv).2,
    bind,Except.bind,pure,Except.pure]

private theorem slice_mid (pre part post : ByteArray) :
    slice (pre ++ part ++ post) pre.size part.size = .ok part := by
  let r := Reader.ofBytesAt (pre ++ part ++ post) pre.size "Wayland"
  have hp : r.pos = pre.size := by simp [r,Reader.ofBytesAt]; omega
  have hs : r.stop = pre.size + part.size + post.size := by simp [r,Reader.ofBytesAt]
  change (r.bytesN part.size).map Prod.fst = _
  rw [Reader.bytesN,Reader.take_pos _ _ _ (by omega)]
  simp only [hp,Except.map]
  rw [show r.bytes = pre ++ part ++ post from rfl,
    show pre.size + part.size = (pre ++ part).size from ByteArray.size_append.symm,
    ByteArray.extract_append_size_left,ByteArray.extract_append_eq_right rfl ByteArray.size_append]

/-- Encoding writes exactly the checked header and complete argument words. -/
theorem encoded {lim : Limits} {e : Endian} {f : Frame} {b : ByteArray}
    (ok : encode lim e f = .ok b) :
    f.header.Valid lim ∧ b = (f.header.fixed e).bytes ++ f.body ∧ b.size = f.header.size := by
  simp only [encode,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  next u hu =>
    cases u
    cases ok
    exact ⟨(Header.check_iff ..).mp hu,rfl,by simp [header,fixed_size]⟩

/-- A subsequent frame or partial header cannot change the current frame. -/
theorem scan_encode {lim : Limits} {e : Endian} {f : Frame} {b : ByteArray}
    (ok : encode lim e f = .ok b) (tail : ByteArray) :
    scan lim e (b ++ tail) = .ok (.done f b.size) := by
  obtain ⟨hv,eq,sz⟩ := encoded ok
  have rh : readHeader e (b ++ tail) = .ok f.header := by
    rw [eq,ByteArray.append_assoc]
    exact read_fixed hv _ _
  have hb := slice_mid (f.header.fixed e).bytes f.body tail
  rw [← eq,fixed_size] at hb
  have hc := (Header.check_iff f.header lim 0).mpr hv
  have ge := hv.2.1
  have c : lim.check .displayReply 8 = .ok () :=
    (Limits.check_eq_ok_iff ..).mpr (Nat.le_trans ge hv.2.2.2.2)
  have full : ¬ (b ++ tail).size < f.header.size := by rw [ByteArray.size_append]; omega
  have fixed : ¬ (b ++ tail).size < 8 := by omega
  have body : f.header.size - 8 = f.body.size := by simp [header]
  simp only [scan,Nat.not_lt_zero,gt_iff_lt,ite_false,c,Nat.zero_add,fixed,rh,hc,payload,
    full,body,hb,sz]
  rfl

/-- Strict decoding recovers every successfully encoded message. -/
theorem decode_encode {lim : Limits} {e : Endian} {f : Frame} {b : ByteArray}
    (ok : encode lim e f = .ok b) : decode lim e b = .ok f := by
  have h := scan_encode ok ByteArray.empty
  rw [ByteArray.append_empty] at h
  simp [decode,h]

end Frame
end LeanGtk.Wayland.Wire
