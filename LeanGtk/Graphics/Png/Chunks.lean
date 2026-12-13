import LeanGtk.Core.Bytes.Reader
import LeanGtk.Graphics.Png.Encode

/-!
# PNG framing and metadata (Plan.md §3.4, §3.7, §4.1 S-1, S-3, S-4 and §9)

Read the signature, IHDR, consecutive IDAT run and final IEND. Check the CRC even on
ignored ancillary chunks. Interpret PLTE and tRNS per the PNG specification (§11.2 and
§11.3.1.1, https://www.w3.org/TR/png-3/). Image data stays compressed here.

Every chunk consumes at least 12 input bytes. Reads are bounded by the input before
copying any declared payload. Total IDAT bytes cannot exceed the input size. Check the
image dimensions before accepting any IDAT and leave the exact inflation bound to the
scanline decoder, which knows about packing and Adam7.
-/

namespace LeanGtk.Png

open Bytes

/-- Metadata and compressed stream returned by parseChunks. Palette and transparency
are byte strings in PNG order, empty if absent. Gray/RGB keys have unused high bits cleared. -/
structure Chunks where
  w : Nat
  h : Nat
  depth : Nat
  colorType : Nat
  interlace : Nat
  palette : ByteArray := .empty
  transparency : ByteArray := .empty
  idat : ByteArray := .empty

namespace Chunks

/-- The PLTE type code. -/
def tPLTE : ByteArray := "PLTE".toUTF8

/-- The tRNS type code. -/
def tTRNS : ByteArray := "tRNS".toUTF8

private def upper (c : UInt8) : Bool := 65 ≤ c && c ≤ 90

private def letter (c : UInt8) : Bool := upper c || (97 ≤ c && c ≤ 122)

/-- A four-letter type with the reserved bit clear. -/
def validType (tag : ByteArray) : Bool :=
  tag.size == 4 && tag.data.all letter && upper (tag[2]?.getD 0)

/-- Read one complete chunk at absolute offset pos, including its checksum. -/
def readChunk (input : ByteArray) (pos : Nat) : Result (ByteArray × ByteArray) := do
  let (length, r) ← (Reader.ofBytesAt input pos "png").u32be
  if length.toNat ≥ 2147483648 then throw (.malformed "png" pos "chunk too large")
  let (tag, r) ← r.bytesN 4
  if !validType tag then throw (.malformed "png" (pos + 4) "invalid chunk type")
  let (payload, r) ← r.bytesN length.toNat
  let (crc, _) ← r.bytesN 4
  if crc != be32 (Checksum.crc32 (tag ++ payload)) then
    throw (.malformed "png" r.pos "chunk CRC mismatch")
  return (tag, payload)

/-- The legal sample depths for each PNG colour type, including 16-bit input. -/
def validDepth (colorType depth : Nat) : Bool :=
  let packed := depth == 1 || depth == 2 || depth == 4
  match colorType with
  | 0 => packed || depth == 8 || depth == 16
  | 2 | 4 | 6 => depth == 8 || depth == 16
  | 3 => packed || depth == 8
  | _ => false

/-- Validate the sole IHDR payload, whose first byte lies at file offset 16. -/
def header (lim : Limits) (payload : ByteArray) : Result Chunks := do
  if payload.size != 13 then throw (.malformed "png" 8 "invalid IHDR length")
  let (w, r) ← (Reader.ofBytes payload "png").u32be
  let (h, r) ← r.u32be
  let (depth, r) ← r.u8
  let (color, r) ← r.u8
  let (compression, r) ← r.u8
  let (filter, r) ← r.u8
  let (interlace, _) ← r.u8
  if !(sideOk w.toNat && sideOk h.toNat) then throw (.malformed "png" 16 "invalid dimensions")
  lim.check .imageSide w.toNat
  lim.check .imageSide h.toNat
  if !validDepth color.toNat depth.toNat then
    throw (.malformed "png" 24 "invalid colour type or bit depth")
  if compression != 0 || filter != 0 || interlace > 1 then
    throw (.malformed "png" 26 "invalid compression, filter or interlace method")
  return { w := w.toNat, h := h.toNat, depth := depth.toNat,
           colorType := color.toNat, interlace := interlace.toNat }

private def paletteOk (s : Chunks) (n : Nat) : Bool :=
  n != 0 && n % 3 == 0 && n ≤ 768 &&
    (s.colorType == 2 || s.colorType == 6 ||
      (s.colorType == 3 && n / 3 ≤ 2 ^ s.depth))

-- PNG §11.3.1.1 requires masking unused high bits in gray/RGB transparency keys.
private def transparencyKey (depth : Nat) (data : ByteArray) : ByteArray :=
  if depth == 16 then data
  else
    let mask := (2 ^ depth - 1 : Nat).toUInt8
    data.data.foldl (fun (out : ByteArray) b =>
      out.push (if out.size % 2 == 0 then 0 else b &&& mask)) ByteArray.empty

private def transparency? (s : Chunks) (data : ByteArray) : Option ByteArray :=
  if s.colorType == 3 && s.palette.size > 0 && data.size ≤ s.palette.size / 3 then
    some data
  else if (s.colorType == 0 && data.size == 2) || (s.colorType == 2 && data.size == 6) then
    some (transparencyKey s.depth data)
  else none

/-- An empty IDAT still counts as a chunk in the uninterrupted run. -/
inductive Stage where
  | beforeData
  | inData
  | afterData
  deriving DecidableEq

/-- Consume all chunks following IHDR. Track tRNS separately because a palette's
transparency table can be empty. Every recursive call skips the framing and payload. -/
def readRest (input : ByteArray) (pos : Nat) (s : Chunks) (stage : Stage)
    (seenTRNS : Bool) : Result Chunks :=
  if pos < input.size then
    match readChunk input pos with
    | .error e => .error e
    | .ok (tag, data) =>
      let next := pos + 12 + data.size
      let fail := fun msg => Except.error (α := Chunks) (.malformed "png" pos msg : Error)
      if tag == tIDAT then
        if stage == .afterData then fail "nonconsecutive IDAT"
        else if s.colorType == 3 && s.palette.size == 0 then fail "missing PLTE"
        else readRest input next { s with idat := s.idat ++ data } .inData seenTRNS
      else if tag == tIEND then
        if stage == .beforeData then fail "missing IDAT"
        else if data.size != 0 then fail "nonempty IEND"
        else if next != input.size then .error (.malformed "png" next "trailing bytes")
        else .ok s
      else if tag == tPLTE then
        if stage != .beforeData || seenTRNS || s.palette.size != 0 then fail "misplaced PLTE"
        else if !paletteOk s data.size then fail "invalid PLTE"
        else readRest input next { s with palette := data } stage seenTRNS
      else if tag == tTRNS then
        if stage != .beforeData || seenTRNS then fail "misplaced tRNS"
        else
          match transparency? s data with
          | none => fail "invalid tRNS"
          | some tr => readRest input next { s with transparency := tr } stage true
      else if tag == tIHDR then fail "duplicate IHDR"
      else if upper (tag[0]?.getD 0) then .error (.unsupported "unknown critical PNG chunk")
      else readRest input next s (if stage == .inData then .afterData else stage) seenTRNS
  else .error (.malformed "png" pos "missing IEND")
termination_by input.size - pos
decreasing_by all_goals omega

end Chunks

/-- Validate PNG framing and metadata and concatenate IDAT payloads in file order.
The caller must still validate the zlib stream and its decoded pixels. -/
def parseChunks (lim : Limits) (input : ByteArray) : Result Chunks := do
  let (sig, _) ← (Reader.ofBytes input "png").bytesN 8
  if sig != signature then throw (.malformed "png" 0 "invalid PNG signature")
  let (tag, data) ← Chunks.readChunk input 8
  if tag != tIHDR then throw (.malformed "png" 8 "expected IHDR")
  let s ← Chunks.header lim data
  Chunks.readRest input 33 s .beforeData false

end LeanGtk.Png
