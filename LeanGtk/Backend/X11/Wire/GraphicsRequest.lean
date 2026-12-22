import LeanGtk.Backend.X11.Wire.WindowRequest

/-! # X11 graphics and negotiation (Plan.md §4.10 B-2)

See the [core operation layouts](https://www.x.org/releases/X11R7.7/doc/xproto/x11protocol.html)
and [BIG-REQUESTS](https://www.x.org/releases/X11R7.7/doc/bigreqsproto/bigreq.html).
PutImage is restricted to the 32-bit packed ZPixmap layouts supported by
Setup.choose. A depth-24 pixel still occupies four bytes. SetClipRectangles
takes packed eight-byte RECTANGLEs. Enable uses the major opcode returned by
QueryExtension for BIG-REQUESTS, the only extension request in this model.
-/

namespace LeanGtk.X11.Wire

/-- Typed X11 operations. Resource IDs and timestamps use their wire widths. -/
inductive GraphicsRequest where
  | queryKeymap
  | openFont (id : UInt32) (name : ByteArray)
  | closeFont (font : UInt32)
  | createPixmap (depth : UInt8) (id : UInt32) (drawable : UInt32) (width : UInt16) (height : UInt16)
  | freePixmap (pixmap : UInt32)
  | createGC (id : UInt32) (drawable : UInt32) (attrs : Values)
  | changeGC (id : UInt32) (attrs : Values)
  | copyGC (src : UInt32) (dst : UInt32) (mask : UInt32)
  | setDashes (gc : UInt32) (offset : UInt16) (dashes : ByteArray)
  | setClipRectangles (ordering : UInt8) (gc : UInt32) (x y : Int16) (rects : ByteArray)
  | freeGC (gc : UInt32)
  | clearArea (exposures : Bool) (window : UInt32) (x : Int16) (y : Int16) (width : UInt16)
      (height : UInt16)
  | copyArea (src : UInt32) (dst : UInt32) (gc : UInt32) (srcX : Int16) (srcY : Int16)
      (dstX : Int16) (dstY : Int16) (width : UInt16) (height : UInt16)
  | putImage (format : UInt8) (drawable : UInt32) (gc : UInt32) (width : UInt16) (height : UInt16)
      (x : Int16) (y : Int16) (leftPad : UInt8) (depth : UInt8) (pixels : ByteArray)
  | getImage (format : UInt8) (drawable : UInt32) (x : Int16) (y : Int16) (width : UInt16)
      (height : UInt16) (planeMask : UInt32)
  | createCursor (id : UInt32) (source : UInt32) (mask : UInt32) (fr : UInt16) (fg : UInt16)
      (fb : UInt16) (br : UInt16) (bg : UInt16) (bb : UInt16) (x : UInt16) (y : UInt16)
  | createGlyphCursor (id : UInt32) (source : UInt32) (mask : UInt32) (sourceChar : UInt16)
      (maskChar : UInt16) (fr : UInt16) (fg : UInt16) (fb : UInt16) (br : UInt16) (bg : UInt16) (bb : UInt16)
  | freeCursor (cursor : UInt32)
  | recolorCursor (id : UInt32) (fr : UInt16) (fg : UInt16) (fb : UInt16) (br : UInt16)
      (bg : UInt16) (bb : UInt16)
  | queryBestSize (classTag : UInt8) (drawable : UInt32) (width : UInt16) (height : UInt16)
  | queryExtension (name : ByteArray)
  | getKeyboardMapping (first : UInt8) (count : UInt8)
  | getModifierMapping
  | noOperation
  | bigRequestsEnable (major : UInt8)
  deriving DecidableEq

namespace GraphicsRequest

open Fields

/-- The expected response for matching the server sequence number. -/
def reply : GraphicsRequest → Option ReplyKind
  | .queryKeymap => some .queryKeymap
  | .getImage .. => some .getImage
  | .queryBestSize .. => some .queryBestSize
  | .queryExtension .. => some .queryExtension
  | .getKeyboardMapping _ count => some (.getKeyboardMapping count)
  | .getModifierMapping => some .getModifierMapping
  | .bigRequestsEnable .. => some .bigRequestsEnable
  | _ => none

/-- Reject invalid counts, masks and discriminants before constructing packet bytes. -/
def valid : GraphicsRequest → Bool
  | .openFont _ name => short name
  | .createPixmap depth _ _ width height => depth != 0 && depth ≤ 32 && width != 0 && height != 0
  | .createGC _ _ attrs => attrs.valid 23
  | .changeGC _ attrs => attrs.valid 23
  | .copyGC _ _ mask => decide (mask.toNat < 2^23)
  | .setDashes _ _ dashes => short dashes && !dashes.isEmpty && dashes.data.all (· != 0)
  | .setClipRectangles ordering _ _ _ rects => ordering ≤ 3 && rects.size % 8 == 0
  | .putImage format _ _ width height _ _ leftPad depth pixels =>
    format == 2 && leftPad == 0 && (depth == 24 || depth == 32) &&
      width != 0 && height != 0 && pixels.size == 4 * width.toNat * height.toNat
  | .getImage format _ _ _ _ _ _ => format == 1 || format == 2
  | .queryBestSize classTag _ _ _ => decide (classTag ≤ 2)
  | .queryExtension name => short name
  | .getKeyboardMapping first count =>
    first ≥ 8 && count != 0 && decide (first.toNat + count.toNat ≤ 256)
  | .bigRequestsEnable major => decide (128 ≤ major)
  | _ => true

/-- The opcode, detail, fixed fields and trailing data in protocol order. -/
def fields : GraphicsRequest → Fields
  | .queryKeymap => ⟨44,0,.empty,.empty⟩
  | .openFont id name => ⟨45,0,w32 id ++ w16 name.size.toUInt16 ++ w16 0,name⟩
  | .closeFont font => ⟨46,0,w32 font,.empty⟩
  | .createPixmap depth id drawable width height =>
      ⟨53,depth,w32 id ++ w32 drawable ++ w16 width ++ w16 height,.empty⟩
  | .freePixmap pixmap => ⟨54,0,w32 pixmap,.empty⟩
  | .createGC id drawable attrs => ⟨55,0,w32 id ++ w32 drawable ++ w32 attrs.mask,attrs.words⟩
  | .changeGC id attrs => ⟨56,0,w32 id ++ w32 attrs.mask,attrs.words⟩
  | .copyGC src dst mask => ⟨57,0,w32 src ++ w32 dst ++ w32 mask,.empty⟩
  | .setDashes gc offset dashes =>
      ⟨58,0,w32 gc ++ w16 offset ++ w16 dashes.size.toUInt16,dashes⟩
  | .setClipRectangles ordering gc x y rects =>
      ⟨59,ordering,w32 gc ++ wS x ++ wS y,rects⟩
  | .freeGC gc => ⟨60,0,w32 gc,.empty⟩
  | .clearArea exposures window x y width height =>
      ⟨61,(flag exposures),w32 window ++ wS x ++ wS y ++ w16 width ++ w16 height,.empty⟩
  | .copyArea src dst gc srcX srcY dstX dstY width height =>
      ⟨62,0,w32 src ++ w32 dst ++ w32 gc ++ wS srcX ++ wS srcY ++ wS dstX ++ wS dstY ++ w16 width ++
        w16 height,.empty⟩
  | .putImage format drawable gc width height x y leftPad depth pixels =>
      ⟨72,format,w32 drawable ++ w32 gc ++ w16 width ++ w16 height ++ wS x ++ wS y ++ w8 leftPad ++
        w8 depth ++ w16 0,pixels⟩
  | .getImage format drawable x y width height planeMask =>
      ⟨73,format,w32 drawable ++ wS x ++ wS y ++ w16 width ++ w16 height ++ w32 planeMask,.empty⟩
  | .createCursor id source mask fr fg fb br bg bb x y =>
      ⟨93,0,w32 id ++ w32 source ++ w32 mask ++ w16 fr ++ w16 fg ++ w16 fb ++ w16 br ++ w16 bg ++
        w16 bb ++ w16 x ++ w16 y,.empty⟩
  | .createGlyphCursor id source mask sourceChar maskChar fr fg fb br bg bb =>
      ⟨94,0,w32 id ++ w32 source ++ w32 mask ++ w16 sourceChar ++ w16 maskChar ++ w16 fr ++ w16 fg ++
        w16 fb ++ w16 br ++ w16 bg ++ w16 bb,.empty⟩
  | .freeCursor cursor => ⟨95,0,w32 cursor,.empty⟩
  | .recolorCursor id fr fg fb br bg bb =>
      ⟨96,0,w32 id ++ w16 fr ++ w16 fg ++ w16 fb ++ w16 br ++ w16 bg ++ w16 bb,.empty⟩
  | .queryBestSize classTag drawable width height =>
      ⟨97,classTag,w32 drawable ++ w16 width ++ w16 height,.empty⟩
  | .queryExtension name => ⟨98,0,w16 name.size.toUInt16 ++ w16 0,name⟩
  | .getKeyboardMapping first count => ⟨101,0,w8 first ++ w8 count ++ w16 0,.empty⟩
  | .getModifierMapping => ⟨119,0,.empty,.empty⟩
  | .noOperation => ⟨127,0,.empty,.empty⟩
  | .bigRequestsEnable major => ⟨major,0,.empty,.empty⟩

/-- Major opcode assigned by the X11 operation table. -/
def opcode : GraphicsRequest → UInt8
  | .queryKeymap => 44
  | .openFont .. => 45
  | .closeFont .. => 46
  | .createPixmap .. => 53
  | .freePixmap .. => 54
  | .createGC .. => 55
  | .changeGC .. => 56
  | .copyGC .. => 57
  | .setDashes .. => 58
  | .setClipRectangles .. => 59
  | .freeGC .. => 60
  | .clearArea .. => 61
  | .copyArea .. => 62
  | .putImage .. => 72
  | .getImage .. => 73
  | .createCursor .. => 93
  | .createGlyphCursor .. => 94
  | .freeCursor .. => 95
  | .recolorCursor .. => 96
  | .queryBestSize .. => 97
  | .queryExtension .. => 98
  | .getKeyboardMapping .. => 101
  | .getModifierMapping => 119
  | .noOperation => 127
  | .bigRequestsEnable major => major

/-- The framed opcode agrees with the operation table. -/
theorem opcode_eq (op : GraphicsRequest) : op.fields.opcode = op.opcode := by cases op <;> rfl

/-- Independent field parser. The enclosing model also verifies the reserved bytes. -/
private def parseCore (r : Request) : Option GraphicsRequest := do
  let b := r.body
  match r.opcode with
  | 44 => return .queryKeymap
  | 45 =>
    let (id,b) ← r32 b
    let (count,b) ← r16 b
    let (_,b) ← r16 b
    let name ← finalField count.toNat b
    return .openFont id name
  | 46 =>
    let (font,_) ← r32 b
    return .closeFont font
  | 53 =>
    let (id,b) ← r32 b
    let (drawable,b) ← r32 b
    let (width,b) ← r16 b
    let (height,_) ← r16 b
    return .createPixmap r.detail id drawable width height
  | 54 =>
    let (pixmap,_) ← r32 b
    return .freePixmap pixmap
  | 55 =>
    let (id,b) ← r32 b
    let (drawable,b) ← r32 b
    let (mask,b) ← r32 b
    return .createGC id drawable ⟨mask,b⟩
  | 56 =>
    let (id,b) ← r32 b
    let (mask,b) ← r32 b
    return .changeGC id ⟨mask,b⟩
  | 57 =>
    let (src,b) ← r32 b
    let (dst,b) ← r32 b
    let (mask,_) ← r32 b
    return .copyGC src dst mask
  | 58 =>
    let (gc,b) ← r32 b
    let (offset,b) ← r16 b
    let (n,b) ← r16 b
    let dashes ← finalField n.toNat b
    return .setDashes gc offset dashes
  | 59 =>
    let (gc,b) ← r32 b
    let (x,b) ← rS b
    let (y,b) ← rS b
    return .setClipRectangles r.detail gc x y b
  | 60 =>
    let (gc,_) ← r32 b
    return .freeGC gc
  | 61 =>
    let (window,b) ← r32 b
    let (x,b) ← rS b
    let (y,b) ← rS b
    let (width,b) ← r16 b
    let (height,_) ← r16 b
    return .clearArea (r.detail == 1) window x y width height
  | 62 =>
    let (src,b) ← r32 b
    let (dst,b) ← r32 b
    let (gc,b) ← r32 b
    let (srcX,b) ← rS b
    let (srcY,b) ← rS b
    let (dstX,b) ← rS b
    let (dstY,b) ← rS b
    let (width,b) ← r16 b
    let (height,_) ← r16 b
    return .copyArea src dst gc srcX srcY dstX dstY width height
  | 72 =>
    let (drawable,b) ← r32 b
    let (gc,b) ← r32 b
    let (width,b) ← r16 b
    let (height,b) ← r16 b
    let (x,b) ← rS b
    let (y,b) ← rS b
    let (leftPad,b) ← r8 b
    let (depth,b) ← r8 b
    let (_,b) ← r16 b
    return .putImage r.detail drawable gc width height x y leftPad depth b
  | 73 =>
    let (drawable,b) ← r32 b
    let (x,b) ← rS b
    let (y,b) ← rS b
    let (width,b) ← r16 b
    let (height,b) ← r16 b
    let (planeMask,_) ← r32 b
    return .getImage r.detail drawable x y width height planeMask
  | 93 =>
    let (id,b) ← r32 b
    let (source,b) ← r32 b
    let (mask,b) ← r32 b
    let (fr,b) ← r16 b
    let (fg,b) ← r16 b
    let (fb,b) ← r16 b
    let (br,b) ← r16 b
    let (bg,b) ← r16 b
    let (bb,b) ← r16 b
    let (x,b) ← r16 b
    let (y,_) ← r16 b
    return .createCursor id source mask fr fg fb br bg bb x y
  | 94 =>
    let (id,b) ← r32 b
    let (source,b) ← r32 b
    let (mask,b) ← r32 b
    let (sourceChar,b) ← r16 b
    let (maskChar,b) ← r16 b
    let (fr,b) ← r16 b
    let (fg,b) ← r16 b
    let (fb,b) ← r16 b
    let (br,b) ← r16 b
    let (bg,b) ← r16 b
    let (bb,_) ← r16 b
    return .createGlyphCursor id source mask sourceChar maskChar fr fg fb br bg bb
  | 95 =>
    let (cursor,_) ← r32 b
    return .freeCursor cursor
  | 96 =>
    let (id,b) ← r32 b
    let (fr,b) ← r16 b
    let (fg,b) ← r16 b
    let (fb,b) ← r16 b
    let (br,b) ← r16 b
    let (bg,b) ← r16 b
    let (bb,_) ← r16 b
    return .recolorCursor id fr fg fb br bg bb
  | 97 =>
    let (drawable,b) ← r32 b
    let (width,b) ← r16 b
    let (height,_) ← r16 b
    return .queryBestSize r.detail drawable width height
  | 98 =>
    let (count,b) ← r16 b
    let (_,b) ← r16 b
    let name ← finalField count.toNat b
    return .queryExtension name
  | 101 =>
    let (first,b) ← r8 b
    let (count,b) ← r8 b
    let (_,_) ← r16 b
    return .getKeyboardMapping first count
  | 119 => return .getModifierMapping
  | 127 => return .noOperation
  | _ => none

private def parse (r : Request) : Option GraphicsRequest :=
  if 128 ≤ r.opcode then some (.bigRequestsEnable r.opcode) else parseCore r

/-- Only validated operations can be submitted to the wire encoder. -/
def encode (lim : Limits) (caps : Request.Caps) (op : GraphicsRequest) : Result ByteArray :=
  if op.valid then op.fields.encode lim caps
  else .error (.invalidArgument "invalid X11 GraphicsRequest")

/-- Reject trailing junk and noncanonical unused fields after recovering typed values. -/
def model (r : Request) : Option GraphicsRequest := do
  let op ← parse r
  if op.valid && decide (op.fields.packet = r) then some op else none

/-- Decode a complete packet without using the source operation as a hint. -/
def decode (lim : Limits) (caps : Request.Caps) (b : ByteArray) : Result GraphicsRequest := do
  let r ← decodeRequest lim caps b
  let some op := model r | throw (.malformed "X11 request" 0 "invalid GraphicsRequest")
  return op

/-- Successful operations meet the framing law and pass operation-specific checks. -/
theorem wire (lim : Limits) (caps : Request.Caps) (op : GraphicsRequest) (b : ByteArray)
    (h : op.encode lim caps = .ok b) : op.valid ∧ op.fields.WireLaw lim caps b := by
  unfold encode at h
  split at h
  · exact ⟨by assumption,Fields.wire _ _ _ _ h⟩
  · contradiction


set_option maxHeartbeats 1500000 in
private theorem parse_fields (op : GraphicsRequest) (h : op.valid) :
    parse op.fields.packet = some op := by
  cases op
  case bigRequestsEnable major =>
    have hm : 128 ≤ major := of_decide_eq_true h
    simp [parse,fields,Fields.packet,hm]
  all_goals
    simp only [fields,Fields.packet]
    unfold parse
    split
    · rename_i bad; simp at bad
    simp only [parseCore,ByteArray.append_assoc,read8,read16,read32,readS,
      bind,Option.bind,pure,flag_eq]
  case openFont name _ => rw [short_final name h]
  case queryExtension name _ => rw [short_final name h]
  case createGC attrs _ => rw [Values.aligned attrs 23 h]
  case changeGC attrs _ => rw [Values.aligned attrs 23 h]
  case setDashes dashes _ =>
    simp only [valid,Bool.and_eq_true] at h
    rw [short_final dashes h.1.1]
  case setClipRectangles rects _ =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at h
    rw [Fields.aligned rects (by omega)]
  case putImage pixels _ =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at h
    rw [Fields.aligned pixels (by rw [h.2,Nat.mul_assoc,Nat.mul_mod_right])]

/-- The typed model recovers every accepted operation from its bytes. -/
theorem decode_encode (lim : Limits) (caps : Request.Caps) (op : GraphicsRequest) (b : ByteArray)
    (h : op.encode lim caps = .ok b) : decode lim caps b = .ok op := by
  have hv := (wire _ _ _ _ h).1
  simp only [encode,hv,↓reduceIte,Fields.encode_eq] at h
  have hd := decodeRequest_encode _ _ _ _ h
  simp only [decode,hd,bind,Except.bind,model,parse_fields _ hv,Option.bind,hv,
    decide_true,Bool.and_self,↓reduceIte,pure,Except.pure]

end GraphicsRequest
end LeanGtk.X11.Wire
