import LeanGtk.Backend.X11.Wire.Types
import LeanGtk.Graphics.PixelFormat

/-! # X11 connection setup (Plan.md §3.4, §4.10 B-1)

Wire layout follows [X11 core protocol, Appendix B, Connection Setup](https://www.x.org/releases/X11R7.7/doc/xproto/x11protocol.html).
The setup byte order applies to numeric fields. Image byte order is negotiated
separately. No display access or authorization policy is involved here.
-/

namespace LeanGtk.X11.Wire.Setup

open Bytes

/-- Length of one opaque field including its own padding. -/
def paddedSize (n : Nat) := n + pad4 n

/-- Select X11 version 11.0 and little-endian wire order. Check both field counts
and the full byte budget before creating an output buffer. -/
def request (lim : Limits) (name data : ByteArray) : Result ByteArray :=
  let size := 12 + paddedSize name.size + paddedSize data.size
  if name.size > 65535 ∨ data.size > 65535 then
    .error (.invalidArgument "X11 setup field exceeds CARD16 length")
  else if size > lim.displayReply then
    .error (.limitExceeded .displayReply size lim.displayReply)
  else
    let w := ((((Writer.empty size).u8 0x6c).u8 0).u16le 11).u16le 0
    let w := ((w.u16le name.size.toUInt16).u16le data.size.toUInt16).u16le 0
    .ok (putPadded (putPadded w name) data).bytes

/-- Server pixmap storage for a particular depth. -/
structure Format where
  depth : UInt8
  bitsPerPixel : UInt8
  scanlinePad : UInt8
  deriving DecidableEq, Repr

/-- Visual class is the protocol's numeric tag, with TrueColor equal to four. -/
structure Visual where
  id : UInt32
  classTag : UInt8
  bitsPerRgb : UInt8
  entries : UInt16
  redMask : UInt32
  greenMask : UInt32
  blueMask : UInt32
  deriving DecidableEq, Repr

/-- A supported screen depth can have zero associated visuals. -/
structure Depth where
  depth : UInt8
  visuals : Array Visual

/-- One server screen and its nested allowed depths. -/
structure Screen where
  root : UInt32
  defaultColormap : UInt32
  white : UInt32
  black : UInt32
  inputMasks : UInt32
  width : UInt16
  height : UInt16
  widthMM : UInt16
  heightMM : UInt16
  minMaps : UInt16
  maxMaps : UInt16
  rootVisual : UInt32
  backingStores : UInt8
  saveUnders : Bool
  rootDepth : UInt8
  depths : Array Depth

/-- Accepted X11 setup. The maximum request length counts four-byte units. -/
structure Info where
  release : UInt32
  resourceBase : UInt32
  resourceMask : UInt32
  motionBuffer : UInt32
  vendor : ByteArray
  maxRequestLength : UInt16
  imageMSB : Bool
  bitmapMSB : Bool
  bitmapUnit : UInt8
  bitmapPad : UInt8
  minKeycode : UInt8
  maxKeycode : UInt8
  formats : Array Format
  screens : Array Screen

/-- The continuation case has no separate reason count. Retain all its bytes. -/
inductive Reply where
  | failed (major minor : UInt16) (reason : ByteArray)
  | authenticate (additional : ByteArray)
  | success (info : Info)

/-- Aggregate wire size including the outer eight-byte prefix and every item.
The decoder counts logical wire bytes, independent of object representation. -/
def Reply.wireSize : Reply → Nat
  | .failed _ _ reason => 8 + paddedSize reason.size
  | .authenticate data => 8 + data.size
  | .success info =>
    let base := 40 + paddedSize info.vendor.size + 8 * info.formats.size
    info.screens.foldl (fun n s =>
      s.depths.foldl (fun m d => m + 8 + 24 * d.visuals.size) (n + 40)) base

private def skip (n : Nat) : Decoder Unit := fun r => r.skip n

private def require (ok : Bool) (msg : String) : Decoder Unit := fun r =>
  if ok then .ok ((),r) else .error (.malformed r.source r.pos msg)

private def listOf {α : Type} (count stride : Nat) (read : Decoder α) : Decoder (Array α) := do
  let r ← get
  require (count * stride ≤ r.remaining) "setup list exceeds remaining bytes"
  let mut out := #[]
  for _ in [0:count] do
    out := out.push (← read)
  return out

private def validUnit (x : UInt8) : Bool := x == 8 || x == 16 || x == 32

private def readFormat : Decoder Format := do
  let depth ← Reader.u8
  let bits ← Reader.u8
  let pad ← Reader.u8
  require (depth > 0 && depth ≤ bits && [1,4,8,16,24,32].contains bits && validUnit pad)
    "invalid pixmap format"
  skip 5
  return ⟨depth,bits,pad⟩

private def readVisual : Decoder Visual := do
  let id ← Reader.u32le
  let tag ← Reader.u8
  require (tag ≤ 5) "unknown visual class"
  let v : Visual := ⟨id,tag,← Reader.u8,← Reader.u16le,← Reader.u32le,
    ← Reader.u32le,← Reader.u32le⟩
  skip 4
  return v

private def readDepth : Decoder Depth := do
  let depth ← Reader.u8
  require (depth > 0 && depth ≤ 32) "invalid screen depth"
  skip 1
  let count ← Reader.u16le
  skip 4
  return ⟨depth,← listOf count.toNat 24 readVisual⟩

private def readScreen : Decoder Screen := do
  let root ← Reader.u32le
  let cmap ← Reader.u32le
  let white ← Reader.u32le
  let black ← Reader.u32le
  let masks ← Reader.u32le
  let w ← Reader.u16le
  let h ← Reader.u16le
  let mmW ← Reader.u16le
  let mmH ← Reader.u16le
  let minMaps ← Reader.u16le
  let maxMaps ← Reader.u16le
  let rootVisual ← Reader.u32le
  let backing ← Reader.u8
  let save ← Reader.u8
  require (backing ≤ 2 && save ≤ 1) "invalid screen flags"
  let rootDepth ← Reader.u8
  let count ← Reader.u8
  let depths ← listOf count.toNat 8 readDepth
  require (depths.any fun d => d.depth == rootDepth && d.visuals.any (·.id == rootVisual))
    "missing root visual"
  return ⟨root,cmap,white,black,masks,w,h,mmW,mmH,minMaps,maxMaps,rootVisual,
    backing,save == 1,rootDepth,depths⟩

private def accepted (lim : Limits) : Decoder Info := do
  let release ← Reader.u32le
  let base ← Reader.u32le
  let mask ← Reader.u32le
  let motion ← Reader.u32le
  let vendorLength ← Reader.u16le
  let maxLength ← Reader.u16le
  let roots ← Reader.u8
  let formats ← Reader.u8
  let image ← Reader.u8
  let bitmap ← Reader.u8
  let unit ← Reader.u8
  let pad ← Reader.u8
  let lo ← Reader.u8
  let hi ← Reader.u8
  require (maxLength > 0 && roots > 0 && formats > 0 && image ≤ 1 && bitmap ≤ 1 &&
    validUnit unit && validUnit pad && lo ≥ 8 && lo ≤ hi) "invalid setup parameters"
  skip 4
  let vendor ← paddedField lim vendorLength.toNat
  let fs ← listOf formats.toNat 8 readFormat
  let screens ← listOf roots.toNat 40 readScreen
  return ⟨release,base,mask,motion,vendor,maxLength,image == 1,bitmap == 1,
    unit,pad,lo,hi,fs,screens⟩

private structure Header where
  status : UInt8
  reason : UInt8
  major : UInt16
  minor : UInt16
  words : UInt16

private def header (r : Reader) := r.take 8 fun s h =>
  Header.mk (s.byte 0 (by omega)) (s.byte 1 (by omega))
    ((s.advance 2 (by omega)).le16 (by simp [Reader.advance]; omega))
    ((s.advance 4 (by omega)).le16 (by simp [Reader.advance]; omega))
    ((s.advance 6 (by omega)).le16 (by simp [Reader.advance]; omega))

private def body (lim : Limits) (h : Header) : Decoder Reply := do
  match h.status with
  | 0 => return .failed h.major h.minor (← paddedField lim h.reason.toNat)
  | 1 =>
    require (h.major == 11 && h.minor == 0) "unsupported X11 protocol version"
    return .success (← accepted lim)
  | 2 =>
    let r ← get
    return .authenticate (← (fun s : Reader => s.bytesN r.remaining : Decoder ByteArray))
  | _ => throw (.protocol "X11" "unknown setup status")

/-- Read one reply from a transport stream. Slice its complete declared body
before decoding nested fields. Bytes of the next message remain untouched. -/
def read (lim : Limits) : Decoder Reply := fun r =>
  match header r with
  | .error e => .error e
  | .ok (h,s) =>
    let n := 4 * h.words.toNat
    if 8 + n > lim.displayReply then
      .error (.limitExceeded .displayReply (8+n) lim.displayReply)
    else match s.slice n with
    | .error e => .error e
    | .ok (sub,next) =>
      match body lim h sub with
      | .error e => .error e
      | .ok (reply,tail) =>
        if tail.atEnd && reply.wireSize == 8 + n then .ok (reply,next)
        else .error (.malformed r.source tail.pos "inconsistent setup length")

/-- The declared frame is checked against the limit before any payload
allocation. Every successful reply advances by exactly its aggregate size. -/
theorem read_step {lim : Limits} {r s : Reader} {reply : Reply}
    (h : read lim r = .ok (reply,s)) :
    r.Step reply.wireSize s ∧ reply.wireSize ≤ lim.displayReply ∧
    ∃ words : UInt16, reply.wireSize = 8 + 4 * words.toNat := by
  unfold read at h
  split at h
  · contradiction
  next hd after hh =>
    dsimp only at h
    split at h
    · contradiction
    next bound =>
      split at h
      · contradiction
      next sub stop hs =>
        split at h
        · contradiction
        next value tail _ =>
          split at h
          · rename_i checks
            cases h
            have size := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp checks).2
            rw [size]
            exact ⟨chain (Reader.take_step hh) (Reader.slice_step hs),
              Nat.le_of_not_gt bound, hd.words,rfl⟩
          · contradiction

/-- Decode exactly one reply, rejecting trailing transport bytes. -/
def decode (lim : Limits) (bytes : ByteArray) : Result Reply :=
  match read lim (Reader.ofBytes bytes "X11") with
  | .error e => .error e
  | .ok (reply,r) =>
    if r.atEnd then .ok reply else .error (.malformed r.source r.pos "trailing setup bytes")

/-- Currently supported packed TrueColor masks. -/
def compatible (v : Visual) : Bool :=
  v.classTag == 4 && v.redMask == 0xff0000 && v.greenMask == 0xff00 && v.blueMask == 0xff

/-- A renderable visual. A non-root choice requires a matching colormap. -/
structure Choice where
  screen : Screen
  visual : Visual
  format : Format
  pixels : PixelFormat
  supported : compatible visual
  packed : format.bitsPerPixel = 32

/-- The default colormap is usable only with its own visual. -/
def Choice.defaultColormap? (c : Choice) : Option UInt32 :=
  if c.visual.id == c.screen.rootVisual && c.format.depth == c.screen.rootDepth then
    some c.screen.defaultColormap
  else none

private def pick (info : Info) (screen : Screen) (rootOnly : Bool) : Option Choice := Id.run do
  for d in screen.depths do
    if d.depth != 24 && d.depth != 32 then continue
    let some fmt := info.formats.findSome? (fun f =>
        if h : f.depth = d.depth ∧ f.bitsPerPixel = 32 then
          some (⟨f,h.2⟩ : {f : Format // f.bitsPerPixel = 32})
        else none) | continue
    let some v := d.visuals.findSome? (fun v =>
        if h : compatible v ∧ (!rootOnly || (v.id == screen.rootVisual && d.depth == screen.rootDepth)) then
          some (⟨v,h.1⟩ : {v : Visual // compatible v})
        else none) | continue
    let pixels : PixelFormat := if d.depth == 24 then
        if info.imageMSB then .xrgb else .bgrx
      else if info.imageMSB then .argb else .bgra
    return some ⟨screen,v.val,fmt.val,pixels,v.property,fmt.property⟩
  return none

/-- Prefer a usable root visual, then try another supported TrueColor visual
on the requested screen. Never silently select a different screen. -/
def choose (info : Info) (index : Nat := 0) : Result Choice := do
  let some screen := info.screens[index]? | throw (.notFound "X11 screen")
  let some c := pick info screen true <|> pick info screen false
    | throw (.unsupported "no supported packed TrueColor visual")
  return c

end LeanGtk.X11.Wire.Setup
