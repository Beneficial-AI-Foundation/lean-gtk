import LeanGtk.Core.Bytes.Lemmas

/-!
# D-Bus version 1 framing (Plan.md §4.10 B-1, B-2)

[Message format](https://dbus.freedesktop.org/doc/dbus-specification.html#message-protocol-messages):
yyyyuua(yv), then zero padding to a frame-relative 8-byte boundary, then the
unrounded body. Keep flags and unknown nonzero kinds intact for dispatch to
ignore. The two byte strings still require typed validation before dispatch.
-/

namespace LeanGtk.DBus.Wire
open Bytes

/-- Byte order applies to all fixed and variable fields in a message. -/
inductive Endian where
  | little
  | big
  deriving DecidableEq, Repr

/-- D-Bus order marker, ASCII l or B. -/
def Endian.marker : Endian → UInt8
  | .little => 108
  | .big => 66

/-- Append a word in message order. -/
def Endian.write32 : Endian → Writer → UInt32 → Writer
  | .little => Writer.u32le
  | .big => Writer.u32be

/-- Read a word in message order. -/
def Endian.read32 : Endian → Reader → Result (UInt32 × Reader)
  | .little => Reader.u32le
  | .big => Reader.u32be

/-- Raw message. Fields contain only the array elements at offset 16,
excluding the length word and final padding. -/
structure Frame where
  endian : Endian
  kind : UInt8
  flags : UInt8
  serial : UInt32
  fields : ByteArray
  body : ByteArray
  deriving DecidableEq

namespace Frame

/-- Parsed version-one control words before any variable-size reads. -/
structure Header where
  endian : Endian
  kind : UInt8
  flags : UInt8
  serial : UInt32
  fields : Nat
  body : Nat
  deriving DecidableEq, Repr

/-- Described lengths come from the actual payloads, in bytes. -/
def header (f : Frame) : Header :=
  ⟨f.endian,f.kind,f.flags,f.serial,f.fields.size,f.body.size⟩

/-- Number of zeros before the body, including for empty bodies. -/
def Header.pad (h : Header) : Nat := Reader.padTo (16+h.fields) 8

/-- Relative body offset, including header alignment padding. -/
def Header.offset (h : Header) : Nat := 16+h.fields+h.pad

/-- Total encoded bytes charged against the protocol and local limits. -/
def Header.size (h : Header) : Nat := h.offset+h.body

/-- D-Bus restricts arrays to 64 MiB and complete messages to 128 MiB. -/
def Header.Valid (h : Header) (lim : Limits) : Prop :=
  h.kind ≠ 0 ∧ h.serial ≠ 0 ∧ h.fields ≤ 67108864 ∧ h.size ≤ 134217728 ∧
    h.size ≤ lim.displayReply

/-- Validate untrusted lengths before narrowing counts or copying payloads. -/
def Header.check (h : Header) (lim : Limits) (start : Nat) : Result Unit :=
  if h.kind = 0 then .error (.malformed "D-Bus" (start+1) "invalid message type")
  else if h.serial = 0 then .error (.malformed "D-Bus" (start+8) "serial zero")
  else if h.fields > 67108864 then .error (.malformed "D-Bus" (start+12) "oversized fields")
  else if h.size > 134217728 then .error (.malformed "D-Bus" (start+4) "oversized message")
  else lim.check .displayReply h.size

/-- The header check enforces the protocol and local limits together. -/
theorem Header.check_iff (h : Header) (lim : Limits) (start : Nat) :
    h.check lim start = .ok () ↔ h.Valid lim := by
  simp [check,Valid,Limits.check,Limits.get]
  grind

/-- Exactly sixteen bytes for a validated fixed header. -/
def Header.fixed (h : Header) : Writer :=
  let w := ((((Writer.empty 16).u8 h.endian.marker).u8 h.kind).u8 h.flags).u8 1
  h.endian.write32 (h.endian.write32 (h.endian.write32 w h.body.toUInt32) h.serial) h.fields.toUInt32

/-- Materialize only the alignment bytes, at most seven. -/
def Header.zeros (h : Header) : ByteArray := ⟨Array.replicate h.pad 0⟩

/-- Check all counts before writing the header or joining buffers. -/
def encode (lim : Limits) (f : Frame) : Result ByteArray := do
  let h := f.header
  h.check lim 0
  return h.fixed.bytes ++ f.fields ++ h.zeros ++ f.body

private def atPos {α : Type} (read : Reader → Result (α × Reader))
    (b : ByteArray) (pos : Nat) : Result α :=
  (read (.ofBytesAt b pos "D-Bus")).map Prod.fst

private def order (b : ByteArray) (start : Nat) : Result Endian := do
  let flag ← atPos Reader.u8 b start
  if flag = 108 then return .little
  if flag = 66 then return .big
  throw (.malformed "D-Bus" start "unknown byte order")

/-- Decode only the fixed prefix, rejecting unknown versions and byte orders.
The caller checks the untrusted counts with Header.check before use. -/
def readHeader (b : ByteArray) (start : Nat := 0) : Result Header := do
  let e ← order b start
  let kind ← atPos Reader.u8 b (start+1)
  let flags ← atPos Reader.u8 b (start+2)
  let v ← atPos Reader.u8 b (start+3)
  if v ≠ 1 then throw (.malformed "D-Bus" (start+3) "unsupported major version")
  let body ← atPos e.read32 b (start+4)
  let serial ← atPos e.read32 b (start+8)
  let fields ← atPos e.read32 b (start+12)
  return ⟨e,kind,flags,serial,fields.toNat,body.toNat⟩

private def slice (b : ByteArray) (pos n : Nat) : Result ByteArray :=
  atPos (fun r => r.bytesN n) b pos

/-- Both offsets are absolute. Need specifies the minimum buffer size for
the next step. Done points at the first unconsumed byte. -/
inductive Scan where
  | need (endOffset : Nat)
  | done (frame : Frame) (next : Nat)
  deriving DecidableEq

private def payload (b : ByteArray) (start : Nat) (h : Header) : Result Scan := do
  if b.size < start+h.size then return .need (start+h.size)
  let padding ← slice b (start+16+h.fields) h.pad
  if padding ≠ h.zeros then throw (.malformed "D-Bus" (start+16+h.fields) "nonzero padding")
  let fields ← slice b (start+16) h.fields
  let body ← slice b (start+h.offset) h.body
  return .done ⟨h.endian,h.kind,h.flags,h.serial,fields,body⟩ (start+h.size)

/-- Incremental framing without copying the suffix. A partial payload
requires no allocation for the declared variable-length sections. -/
def scan (lim : Limits) (b : ByteArray) (start : Nat := 0) : Result Scan :=
  if start > b.size then .error (.malformed "D-Bus" start "past end")
  else match lim.check .displayReply 16 with
    | .error e => .error e
    | .ok () =>
      if b.size < start+16 then .ok (.need (start+16))
      else match readHeader b start with
        | .error e => .error e
        | .ok h =>
          match h.check lim start with
          | .error e => .error e
          | .ok () => payload b start h

/-- Parse exactly one frame, rejecting truncation and trailing bytes. -/
def decode (lim : Limits) (b : ByteArray) : Result Frame :=
  match scan lim b with
  | .error e => .error e
  | .ok (.need _) => .error (.malformed "D-Bus" b.size "incomplete message")
  | .ok (.done f next) =>
    if next ≠ b.size then .error (.malformed "D-Bus" next "extra bytes")
    else .ok f

private theorem slice_size {b : ByteArray} {pos n : Nat} {v : ByteArray}
    (h : slice b pos n = .ok v) : v.size = n := by
  simp only [slice,atPos] at h
  cases eq : (Reader.ofBytesAt b pos "D-Bus").bytesN n with
  | error => rw [eq] at h; contradiction
  | ok pair =>
    obtain ⟨bytes,r⟩ := pair
    rw [eq] at h
    cases h
    exact (Reader.bytesN_ok eq).1

/-- Result accounts for exactly the wire lengths and raw bytes at the
declared offsets. Need strictly extends the input within the per-frame cap. -/
def Progress (lim : Limits) (b : ByteArray) (start : Nat) : Scan → Prop
  | .need n => start ≤ b.size ∧ b.size < n ∧ n ≤ start + lim.displayReply
  | .done f next =>
    f.header.Valid lim ∧ readHeader b start = .ok f.header ∧
    next = start + f.header.size ∧ start + 16 ≤ next ∧ next ≤ b.size ∧
    slice b (start+16+f.fields.size) f.header.pad = .ok f.header.zeros ∧
    slice b (start+16) f.fields.size = .ok f.fields ∧
    slice b (start+f.header.offset) f.body.size = .ok f.body

private theorem payload_ok {lim : Limits} {b : ByteArray} {start : Nat} {h : Header}
    {res : Scan} (hs : start ≤ b.size) (rh : readHeader b start = .ok h)
    (hv : h.Valid lim) (ok : payload b start h = .ok res) : Progress lim b start res := by
  unfold payload at ok
  split at ok
  · cases ok
    exact ⟨hs,by assumption,Nat.add_le_add_left hv.2.2.2.2 _⟩
  rename_i complete
  simp only [bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · contradiction
  rename_i pad hp
  split at ok
  · contradiction
  rename_i hz
  split at ok
  · contradiction
  rename_i fields hf
  split at ok
  · contradiction
  rename_i body hb
  cases ok
  have he : (header ⟨h.endian,h.kind,h.flags,h.serial,fields,body⟩) = h := by
    simp [header, slice_size hf, slice_size hb]
  simp only [Progress,he, slice_size hf, slice_size hb]
  exact ⟨hv,rh,trivial,by unfold Header.size Header.offset; omega,by omega,
    by grind,hf,hb⟩

/-- Every completed step consumes at least the fixed header and at most
one capped frame. The bytes of both sections and all padding are exact. -/
theorem scan_progress {lim : Limits} {b : ByteArray} {start : Nat} {res : Scan}
    (h : scan lim b start = .ok res) : Progress lim b start res := by
  unfold scan at h
  split at h
  · contradiction
  rename_i hs
  split at h
  · contradiction
  rename_i hu
  have bound : 16 ≤ lim.displayReply := (Limits.check_eq_ok_iff ..).mp hu
  split at h
  · cases h
    exact ⟨by omega,by assumption,by omega⟩
  split at h
  · contradiction
  rename_i hd rh
  split at h
  · contradiction
  rename_i hc
  exact payload_ok (by omega) rh ((Header.check_iff ..).mp hc) h

/-- No unconsumed bytes are accepted by the strict decoder. -/
theorem decode_ok {lim : Limits} {b : ByteArray} {f : Frame}
    (h : decode lim b = .ok f) : Progress lim b 0 (.done f b.size) := by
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

private theorem read8 (w : Writer) (x : UInt8) (b : ByteArray) (h : (w.u8 x).Extends b) :
    atPos Reader.u8 b w.size = .ok x := by
  have hs := h.1
  rw [Writer.size_u8] at hs
  unfold atPos
  rw [Reader.u8_write (w := w) (x := x) (by simp [Reader.ofBytesAt]; omega) hs h]
  rfl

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

/-- Neither byte order changes the width of the prefix. -/
theorem fixed_size (h : Header) : h.fixed.bytes.size = 16 := by
  change h.fixed.size = 16
  simp only [Header.fixed,word_size,Writer.size_u8]
  rfl

private theorem appended (w : Writer) (data : ByteArray) : w.Extends (w.bytes ++ data) := by
  constructor
  · simp [Writer.size]
  · intro i hi
    have hi' : i < w.bytes.size := hi
    simp [getElem?_def,hi']; omega

/-- The actual serialized prefix reports the correct order, version,
type, flags, serial and both byte lengths on any following data. -/
theorem read_fixed {lim : Limits} {h : Header} (hv : h.Valid lim) (data : ByteArray) :
    readHeader (h.fixed.bytes ++ data) = .ok h := by
  have hb := appended h.fixed data
  change (h.endian.write32 _ h.fields.toUInt32).Extends (h.fixed.bytes ++ data) at hb
  obtain ⟨s,fields⟩ := word _ _ _ _ hb
  obtain ⟨v,serial⟩ := word _ _ _ _ s
  obtain ⟨p,body⟩ := word _ _ _ _ v
  have version := read8 _ _ _ p
  have q := (Writer.extends_u8 _ _).trans p
  have flags := read8 _ _ _ q
  have z := (Writer.extends_u8 _ _).trans q
  have kind := read8 _ _ _ z
  have marker := read8 _ _ _ ((Writer.extends_u8 _ _).trans z)
  have empty : (Writer.empty 16).size = 0 := rfl
  simp only [word_size,Writer.size_u8,empty] at fields serial body version flags kind marker
  have ho : order (h.fixed.bytes ++ data) 0 = .ok h.endian := by
    cases e : h.endian <;> simp [order,marker,e,Endian.marker,bind,Except.bind,pure,Except.pure]
  have hf := hv.2.2.1
  have ht := hv.2.2.2.1
  unfold Header.size Header.offset at ht
  have len (n : Nat) (hn : n ≤ 134217728) : n.toUInt32.toNat = n := by
    change (UInt32.ofNat n).toNat = n
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  simp only [Nat.reduceAdd] at fields serial body version flags kind
  simp [readHeader,ho,kind,flags,version,body,serial,fields,len h.fields (by omega),
    len h.body (by omega),bind,Except.bind,pure,Except.pure]

private theorem slice_mid (pre part post : ByteArray) :
    slice (pre ++ part ++ post) pre.size part.size = .ok part := by
  let r := Reader.ofBytesAt (pre ++ part ++ post) pre.size "D-Bus"
  have hp : r.pos = pre.size := by simp [r,Reader.ofBytesAt]; omega
  have hs : r.stop = pre.size + part.size + post.size := by simp [r,Reader.ofBytesAt]
  change (r.bytesN part.size).map Prod.fst = _
  rw [Reader.bytesN,Reader.take_pos _ _ _ (by omega)]
  simp only [hp,Except.map]
  rw [show r.bytes = pre ++ part ++ post from rfl,
    show pre.size + part.size = (pre ++ part).size from ByteArray.size_append.symm,
    ByteArray.extract_append_size_left,ByteArray.extract_append_eq_right rfl ByteArray.size_append]

/-- Exact alignment including the at-most-seven zero bytes. -/
theorem Header.aligned (h : Header) :
    h.pad < 8 ∧ h.offset % 8 = 0 ∧ h.zeros.size = h.pad := by
  have hp := Reader.padTo_spec (16+h.fields) 8 (by decide)
  exact ⟨hp.1,hp.2,Array.size_replicate ..⟩

/-- Every successful encoding has the checked fields and exact lengths. -/
theorem encoded {lim : Limits} {f : Frame} {b : ByteArray} (ok : encode lim f = .ok b) :
    f.header.Valid lim ∧ b = f.header.fixed.bytes ++ f.fields ++ f.header.zeros ++ f.body ∧
    b.size = f.header.size := by
  simp only [encode,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  rename_i u hu
  cases u
  cases ok
  refine ⟨(Header.check_iff ..).mp hu,rfl,?_⟩
  simp only [ByteArray.size_append,fixed_size,f.header.aligned.2.2]
  rfl

/-- Read the actual bytes of a complete encoding, even with another
message or a partial prefix following it. -/
theorem scan_encode {lim : Limits} {f : Frame} {b : ByteArray}
    (ok : encode lim f = .ok b) (tail : ByteArray) :
    scan lim (b ++ tail) = .ok (.done f b.size) := by
  obtain ⟨hv,eq,sz⟩ := encoded ok
  have rh : readHeader (b ++ tail) = .ok f.header := by
    rw [eq,ByteArray.append_assoc,ByteArray.append_assoc,ByteArray.append_assoc]
    exact read_fixed hv _
  have hf := slice_mid f.header.fixed.bytes f.fields (f.header.zeros ++ (f.body ++ tail))
  have hz := slice_mid (f.header.fixed.bytes ++ f.fields) f.header.zeros (f.body ++ tail)
  have hb := slice_mid (f.header.fixed.bytes ++ f.fields ++ f.header.zeros) f.body tail
  simp only [← ByteArray.append_assoc,ByteArray.size_append,fixed_size,f.header.aligned.2.2,
    ← eq] at hf hz hb
  have hc := (Header.check_iff f.header lim 0).mpr hv
  have ge : 16 ≤ f.header.size := by unfold Header.size Header.offset; omega
  have c : lim.check .displayReply 16 = .ok () :=
    (Limits.check_eq_ok_iff ..).mpr (Nat.le_trans ge hv.2.2.2.2)
  have full : ¬ (b ++ tail).size < f.header.size := by rw [ByteArray.size_append]; omega
  have fixed : ¬ (b ++ tail).size < 16 := by omega
  change slice (b ++ tail) f.header.offset f.header.body = .ok f.body at hb
  change slice (b ++ tail) (16+f.header.fields) f.header.pad = .ok f.header.zeros at hz
  change slice (b ++ tail) 16 f.header.fields = .ok f.fields at hf
  simp only [scan,Nat.not_lt_zero,gt_iff_lt,ite_false,c,Nat.zero_add,fixed,rh,hc,payload,
    full,hz,hf,hb,bind,Except.bind,pure,Except.pure,sz]
  simp [header]

/-- Strict decoding of an encoding recovers the complete raw frame. -/
theorem decode_encode {lim : Limits} {f : Frame} {b : ByteArray}
    (ok : encode lim f = .ok b) : decode lim b = .ok f := by
  have h := scan_encode ok ByteArray.empty
  rw [ByteArray.append_empty] at h
  simp [decode,h]

end Frame
end LeanGtk.DBus.Wire
