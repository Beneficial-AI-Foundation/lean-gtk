import LeanGtk.Backend.X11.Wire.RequestModel
import LeanGtk.Backend.X11.Wire.Reply

/-!
# X11 window operations and model decoder (Plan.md §4.10 B-2)

Layouts follow [X11 protocol, Appendix B](https://www.x.org/releases/X11R7.7/doc/xproto/x11protocol.html).
Numeric fields use the little-endian setup order. Attribute values follow the
set bits in ascending order. The model decodes each field from bytes and checks
canonical reserved bytes and padding. Only the model performs that second pass.
-/

namespace LeanGtk.X11.Wire

open Bytes

/-- A value mask and a packed LISTofVALUE in increasing mask-bit order. -/
structure Values where
  mask : UInt32
  words : ByteArray
  deriving DecidableEq

/-- Pack typed values in wire byte order. The operation checks mask and count. -/
def Values.ofList (mask : UInt32) (values : List UInt32) : Values :=
  ⟨mask,(values.foldl Writer.u32le (Writer.empty 0)).bytes⟩

/-- Number of CARD32 slots selected by the mask. -/
def Values.count (v : Values) : Nat :=
  (List.range 32).foldl (fun n i => if v.mask.toNat.testBit i then n+1 else n) 0

/-- The operation supplies the number of permitted low mask bits. -/
def Values.valid (v : Values) (bits : Nat) : Bool :=
  decide (v.mask.toNat < 2^bits) && v.words.size == 4 * v.count

/-- A fixed operation header and an optional variable data field. -/
structure Fields where
  opcode : UInt8
  detail : UInt8
  fixed : ByteArray
  data : ByteArray := .empty

namespace Fields

/-- The exact aligned wire body, including the operation's zero suffix. -/
def packet (f : Fields) : Request :=
  ⟨f.opcode,f.detail,f.fixed ++ Request.pad f.data⟩

/-- Header-only size calculation, before copying variable data. -/
def bodySize (f : Fields) : Nat := f.fixed.size + (f.data.size + pad4 f.data.size)

/-- Demand a complete fixed prefix, then check size and caps before concatenation. -/
def encode (lim : Limits) (caps : Request.Caps) (f : Fields) : Result ByteArray := do
  let length ← Request.plan lim caps f.opcode f.bodySize
  return (Request.header f.opcode f.detail length).bytes ++ f.packet.body

/-- Prechecking the size gives precisely the standard request encoding. -/
theorem encode_eq (lim : Limits) (caps : Request.Caps) (f : Fields) :
    f.encode lim caps = f.packet.encode lim caps := by
  simp only [encode,Request.encode,packet,bodySize,ByteArray.size_append,(Request.pad_size f.data).1]

/-- Every encoded operation preserves the opcode and detail, carries an exact
negotiated count, and ends with the expected field padding. -/
def WireLaw (lim : Limits) (caps : Request.Caps) (f : Fields) (b : ByteArray) : Prop :=
  ∃ l, Request.readHeader b = .ok ⟨f.opcode,f.detail,l⟩ ∧
    b[0]? = some f.opcode ∧ b[1]? = some f.detail ∧ l.Fits caps ∧
    b.size = 4*l.units ∧ b.size ≤ lim.displayReply ∧
    b.size = l.headerSize + f.bodySize ∧ pad4 f.data.size < 4 ∧
    ∀ j < pad4 f.data.size, b[l.headerSize + f.fixed.size + f.data.size + j]? = some 0

/-- Derive operation-level wire facts from the framing codec. -/
theorem wire (lim : Limits) (caps : Request.Caps) (f : Fields) (b : ByteArray)
    (h : f.encode lim caps = .ok b) : f.WireLaw lim caps b := by
  rw [encode_eq] at h
  obtain ⟨l,hl,rfl,hs⟩ := Request.encoded _ _ _ _ h
  obtain ⟨_,hf,_,hb⟩ := Request.plan_ok _ _ _ _ _ hl
  have hop := Request.opcode_bytes f.opcode f.detail l f.packet.body
  refine ⟨l,Request.read_header _ _ _ _ caps hf,hop.1,hop.2,hf,hs,hs.symm ▸ hb,
    ?_,(Request.pad_size f.data).2.1,?_⟩
  · simp only [packet,ByteArray.size_append,Request.header_size,bodySize,(Request.pad_size f.data).1]
  · intro j hj
    have hp := Request.padding_byte ((Request.header f.opcode f.detail l).bytes ++ f.fixed) f.data j hj
    rw [ByteArray.size_append,Request.header_size,ByteArray.append_assoc] at hp
    exact hp

/-- Generic field read for the independent operation model. -/
def take {α : Type} (read : Reader → Result (α × Reader)) (b : ByteArray) :
    Option (α × ByteArray) :=
  match read (Reader.ofBytes b "X11 operation") with
  | .error _ => none
  | .ok (x,s) => some (x,b.extract s.pos b.size)

private theorem extension (w : Writer) (b : ByteArray) : w.Extends (w.bytes ++ b) := by
  constructor
  · simp [Writer.size]
  · intro i hi
    have hw : i < w.bytes.size := hi
    simp [getElem?_def,hw]; omega

/-- Encode one UInt8 field. -/
def w8 (x : UInt8) := ((Writer.empty 1).u8 x).bytes

/-- Read a UInt8 while preserving the following bytes. -/
def r8 := take Reader.u8

/-- A UInt8 followed by arbitrary fields is decoded exactly. -/
@[simp] theorem read8 (x : UInt8) (b : ByteArray) : r8 (w8 x ++ b) = some (x,b) := by
  have he := extension ((Writer.empty 1).u8 x) b
  have hs := he.1
  rw [Writer.size_u8] at hs
  unfold r8 take w8
  rw [Reader.u8_write (w := Writer.empty 1) (x := x) rfl hs he]
  simp only [Reader.advance,Reader.ofBytes,ByteArray.size_append,Nat.zero_add]
  rw [ByteArray.extract_append_eq_right (by rfl) rfl]

/-- Encode one UInt16 field. -/
def w16 (x : UInt16) := ((Writer.empty 2).u16le x).bytes

/-- Read a UInt16 while preserving the following bytes. -/
def r16 := take Reader.u16le

/-- A UInt16 followed by arbitrary fields is decoded exactly. -/
@[simp] theorem read16 (x : UInt16) (b : ByteArray) : r16 (w16 x ++ b) = some (x,b) := by
  have he := extension ((Writer.empty 2).u16le x) b
  have hs := he.1
  rw [Writer.size_u16le] at hs
  unfold r16 take w16
  rw [Reader.u16le_write (w := Writer.empty 2) (x := x) rfl hs he]
  simp only [Reader.advance,Reader.ofBytes,ByteArray.size_append,Nat.zero_add]
  rw [ByteArray.extract_append_eq_right (by rfl) rfl]

/-- Encode one UInt32 field. -/
def w32 (x : UInt32) := ((Writer.empty 4).u32le x).bytes

/-- Read a UInt32 while preserving the following bytes. -/
def r32 := take Reader.u32le

/-- A UInt32 followed by arbitrary fields is decoded exactly. -/
@[simp] theorem read32 (x : UInt32) (b : ByteArray) : r32 (w32 x ++ b) = some (x,b) := by
  have he := extension ((Writer.empty 4).u32le x) b
  have hs := he.1
  rw [Writer.size_u32le] at hs
  unfold r32 take w32
  rw [Reader.u32le_write (w := Writer.empty 4) (x := x) rfl hs he]
  simp only [Reader.advance,Reader.ofBytes,ByteArray.size_append,Nat.zero_add]
  rw [ByteArray.extract_append_eq_right (by rfl) rfl]

/-- Encode one Int16 field. -/
def wS (x : Int16) := ((Writer.empty 2).i16le x).bytes

/-- Read a Int16 while preserving the following bytes. -/
def rS := take Reader.i16le

/-- A Int16 followed by arbitrary fields is decoded exactly. -/
@[simp] theorem readS (x : Int16) (b : ByteArray) : rS (wS x ++ b) = some (x,b) := by
  have he := extension ((Writer.empty 2).i16le x) b
  have hs := he.1
  rw [Writer.size_i16le] at hs
  unfold rS take wS
  rw [Reader.i16le_write (w := Writer.empty 2) (x := x) rfl hs he]
  simp only [Reader.advance,Reader.ofBytes,ByteArray.size_append,Nat.zero_add]
  rw [ByteArray.extract_append_eq_right (by rfl) rfl]

/-- Decode an octet boolean, checked for canonical representation by the enclosing model. -/
def flag (b : Bool) : UInt8 := if b then 1 else 0

/-- Boolean flag round trip. -/
@[simp] theorem flag_eq (b : Bool) : (flag b == 1) = b := by cases b <;> rfl

/-- A length carried in CARD16 fits without truncation. -/
def short (data : ByteArray) : Bool := decide (data.size < 65536)

/-- Extract a counted final field, retaining any zeros that are part of the data. -/
def finalField (n : Nat) (data : ByteArray) : Option ByteArray :=
  (Request.mk 1 0 data).payload? n

/-- Recovery uses the declared count rather than searching for a terminator. -/
@[simp] theorem final_field (b : ByteArray) :
    finalField b.size (Request.pad b) = some b := Request.payload_padded 1 0 b

/-- A CARD16 count recovers an admissible final field. -/
theorem short_final (b : ByteArray) (h : short b) :
    finalField b.size.toUInt16.toNat (Request.pad b) = some b := by
  have hn : b.size < 65536 := of_decide_eq_true h
  simp [Nat.mod_eq_of_lt hn]

/-- Already aligned payloads need no added bytes. -/
theorem aligned (b : ByteArray) (h : b.size % 4 = 0) : Request.pad b = b := by
  simp [Request.pad,pad4,Reader.padTo,h]

end Fields

/-- Value lists occupy whole words. -/
theorem Values.aligned (v : Values) (bits : Nat) (h : v.valid bits) :
    Request.pad v.words = v.words := by
  apply Fields.aligned
  have hs := eq_of_beq (Bool.and_eq_true _ _ |>.mp h).2
  rw [hs,Nat.mul_mod_right]

/-- Bytes in one ChangeProperty item. Unsupported widths fail validation. -/
def unitSize (format : UInt8) : Nat := format.toNat / 8

/-- The ChangeProperty count measures items, not bytes. -/
def items (format : UInt8) (data : ByteArray) : Nat := data.size / unitSize format

@[noinline] private def card32Limit : Nat := 4294967296

/-- A CARD32 item count must account for all bytes at the declared width. -/
def validProperty (format : UInt8) (data : ByteArray) : Bool :=
  (format == 8 || format == 16 || format == 32) &&
    decide (items format data < card32Limit) && items format data * unitSize format == data.size

private theorem property_field (format : UInt8) (data : ByteArray) (h : validProperty format data) :
    Fields.finalField ((items format data).toUInt32.toNat * unitSize format) (Request.pad data) =
      some data := by
  simp only [validProperty,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have fits : items format data < 4294967296 := h.1.2
  simp [Nat.mod_eq_of_lt fits,h.2]

/-- Typed X11 operations. Resource IDs and timestamps use their wire widths. -/
inductive WindowRequest where
  | createWindow (depth : UInt8) (id : UInt32) (parent : UInt32) (x : Int16) (y : Int16)
      (width : UInt16) (height : UInt16) (border : UInt16) (classTag : UInt16) (visual : UInt32) (attrs : Values)
  | changeWindowAttributes (window : UInt32) (attrs : Values)
  | getWindowAttributes (window : UInt32)
  | destroyWindow (window : UInt32)
  | destroySubwindows (window : UInt32)
  | changeSaveSet (mode : UInt8) (window : UInt32)
  | reparentWindow (window : UInt32) (parent : UInt32) (x : Int16) (y : Int16)
  | mapWindow (window : UInt32)
  | mapSubwindows (window : UInt32)
  | unmapWindow (window : UInt32)
  | unmapSubwindows (window : UInt32)
  | configureWindow (window : UInt32) (mask : UInt16) (values : ByteArray)
  | circulateWindow (direction : UInt8) (window : UInt32)
  | getGeometry (drawable : UInt32)
  | queryTree (window : UInt32)
  | internAtom (onlyIfExists : Bool) (name : ByteArray)
  | getAtomName (atom : UInt32)
  | changeProperty (mode : UInt8) (window : UInt32) (property : UInt32) (typeAtom : UInt32)
      (format : UInt8) (data : ByteArray)
  | deleteProperty (window : UInt32) (property : UInt32)
  | getProperty (deleteAfter : Bool) (window : UInt32) (property : UInt32) (typeAtom : UInt32)
      (offset : UInt32) (count : UInt32)
  | listProperties (window : UInt32)
  | setSelectionOwner (owner : UInt32) (selection : UInt32) (time : UInt32)
  | getSelectionOwner (selection : UInt32)
  | convertSelection (requestor : UInt32) (selection : UInt32) (target : UInt32) (property : UInt32)
      (time : UInt32)
  | sendEvent (propagate : Bool) (destination : UInt32) (eventMask : UInt32) (event : ByteArray)
  | grabPointer (ownerEvents : Bool) (window : UInt32) (mask : UInt16) (pointerMode : UInt8)
      (keyboardMode : UInt8) (confineTo : UInt32) (cursor : UInt32) (time : UInt32)
  | ungrabPointer (time : UInt32)
  | grabKeyboard (ownerEvents : Bool) (window : UInt32) (time : UInt32) (pointerMode : UInt8)
      (keyboardMode : UInt8)
  | ungrabKeyboard (time : UInt32)
  | queryPointer (window : UInt32)
  | translateCoordinates (src : UInt32) (dst : UInt32) (x : Int16) (y : Int16)
  | setInputFocus (revertTo : UInt8) (focus : UInt32) (time : UInt32)
  | getInputFocus
  | createColormap (allocation : UInt8) (id : UInt32) (window : UInt32) (visual : UInt32)
  | freeColormap (id : UInt32)
  deriving DecidableEq

namespace WindowRequest

open Fields

/-- The expected response for matching the server sequence number. -/
def reply : WindowRequest → Option ReplyKind
  | .getWindowAttributes .. => some .getWindowAttributes
  | .getGeometry .. => some .getGeometry
  | .queryTree .. => some .queryTree
  | .internAtom .. => some .internAtom
  | .getAtomName .. => some .getAtomName
  | .getProperty .. => some .getProperty
  | .listProperties .. => some .listProperties
  | .getSelectionOwner .. => some .getSelectionOwner
  | .grabPointer .. => some .grabPointer
  | .grabKeyboard .. => some .grabKeyboard
  | .queryPointer .. => some .queryPointer
  | .translateCoordinates .. => some .translateCoordinates
  | .getInputFocus => some .getInputFocus
  | _ => none

/-- Reject invalid counts, masks and discriminants before constructing packet bytes. -/
def valid : WindowRequest → Bool
  | .createWindow _ _ _ _ _ width height _ classTag _ attrs =>
      width != 0 && height != 0 && decide (classTag ≤ 2) && attrs.valid 15
  | .changeWindowAttributes _ attrs => attrs.valid 15
  | .changeSaveSet mode _ => decide (mode ≤ 1)
  | .configureWindow _ mask values => (Values.mk mask.toUInt32 values).valid 7
  | .circulateWindow direction _ => decide (direction ≤ 1)
  | .internAtom _ name => short name
  | .changeProperty mode _ _ _ format data => decide (mode ≤ 2) && validProperty format data
  | .sendEvent _ _ _ event => event.size == 32
  | .grabPointer _ _ _ pointerMode keyboardMode _ _ _ => decide (pointerMode ≤ 1 ∧ keyboardMode ≤ 1)
  | .grabKeyboard _ _ _ pointerMode keyboardMode => decide (pointerMode ≤ 1 ∧ keyboardMode ≤ 1)
  | .setInputFocus revertTo _ _ => decide (revertTo ≤ 2)
  | .createColormap allocation _ _ _ => decide (allocation ≤ 1)
  | _ => true

/-- The opcode, detail, fixed fields and trailing data in protocol order. -/
def fields : WindowRequest → Fields
  | .createWindow depth id parent x y width height border classTag visual attrs =>
      ⟨1,depth,w32 id ++ w32 parent ++ wS x ++ wS y ++ w16 width ++ w16 height ++ w16 border ++
        w16 classTag ++ w32 visual ++ w32 attrs.mask,attrs.words⟩
  | .changeWindowAttributes window attrs => ⟨2,0,w32 window ++ w32 attrs.mask,attrs.words⟩
  | .getWindowAttributes window => ⟨3,0,w32 window,.empty⟩
  | .destroyWindow window => ⟨4,0,w32 window,.empty⟩
  | .destroySubwindows window => ⟨5,0,w32 window,.empty⟩
  | .changeSaveSet mode window => ⟨6,mode,w32 window,.empty⟩
  | .reparentWindow window parent x y => ⟨7,0,w32 window ++ w32 parent ++ wS x ++ wS y,.empty⟩
  | .mapWindow window => ⟨8,0,w32 window,.empty⟩
  | .mapSubwindows window => ⟨9,0,w32 window,.empty⟩
  | .unmapWindow window => ⟨10,0,w32 window,.empty⟩
  | .unmapSubwindows window => ⟨11,0,w32 window,.empty⟩
  | .configureWindow window mask values => ⟨12,0,w32 window ++ w16 mask ++ w16 0,values⟩
  | .circulateWindow direction window => ⟨13,direction,w32 window,.empty⟩
  | .getGeometry drawable => ⟨14,0,w32 drawable,.empty⟩
  | .queryTree window => ⟨15,0,w32 window,.empty⟩
  | .internAtom onlyIfExists name => ⟨16,(flag onlyIfExists),w16 name.size.toUInt16 ++ w16 0,name⟩
  | .getAtomName atom => ⟨17,0,w32 atom,.empty⟩
  | .changeProperty mode window property typeAtom format data =>
      ⟨18,mode,w32 window ++ w32 property ++ w32 typeAtom ++ w8 format ++ w8 0 ++ w16 0 ++
        w32 (items format data).toUInt32,data⟩
  | .deleteProperty window property => ⟨19,0,w32 window ++ w32 property,.empty⟩
  | .getProperty deleteAfter window property typeAtom offset count =>
      ⟨20,(flag deleteAfter),w32 window ++ w32 property ++ w32 typeAtom ++ w32 offset ++ w32 count,.empty⟩
  | .listProperties window => ⟨21,0,w32 window,.empty⟩
  | .setSelectionOwner owner selection time => ⟨22,0,w32 owner ++ w32 selection ++ w32 time,.empty⟩
  | .getSelectionOwner selection => ⟨23,0,w32 selection,.empty⟩
  | .convertSelection requestor selection target property time =>
      ⟨24,0,w32 requestor ++ w32 selection ++ w32 target ++ w32 property ++ w32 time,.empty⟩
  | .sendEvent propagate destination eventMask event =>
      ⟨25,(flag propagate),w32 destination ++ w32 eventMask,event⟩
  | .grabPointer ownerEvents window mask pointerMode keyboardMode confineTo cursor time =>
      ⟨26,(flag ownerEvents),w32 window ++ w16 mask ++ w8 pointerMode ++ w8 keyboardMode ++
        w32 confineTo ++ w32 cursor ++ w32 time,.empty⟩
  | .ungrabPointer time => ⟨27,0,w32 time,.empty⟩
  | .grabKeyboard ownerEvents window time pointerMode keyboardMode =>
      ⟨31,(flag ownerEvents),w32 window ++ w32 time ++ w8 pointerMode ++ w8 keyboardMode ++ w16 0,.empty⟩
  | .ungrabKeyboard time => ⟨32,0,w32 time,.empty⟩
  | .queryPointer window => ⟨38,0,w32 window,.empty⟩
  | .translateCoordinates src dst x y => ⟨40,0,w32 src ++ w32 dst ++ wS x ++ wS y,.empty⟩
  | .setInputFocus revertTo focus time => ⟨42,revertTo,w32 focus ++ w32 time,.empty⟩
  | .getInputFocus => ⟨43,0,.empty,.empty⟩
  | .createColormap allocation id window visual => ⟨78,allocation,w32 id ++ w32 window ++ w32 visual,.empty⟩
  | .freeColormap id => ⟨79,0,w32 id,.empty⟩

/-- Major opcode assigned by the X11 operation table. -/
def opcode : WindowRequest → UInt8
  | .createWindow .. => 1
  | .changeWindowAttributes .. => 2
  | .getWindowAttributes .. => 3
  | .destroyWindow .. => 4
  | .destroySubwindows .. => 5
  | .changeSaveSet .. => 6
  | .reparentWindow .. => 7
  | .mapWindow .. => 8
  | .mapSubwindows .. => 9
  | .unmapWindow .. => 10
  | .unmapSubwindows .. => 11
  | .configureWindow .. => 12
  | .circulateWindow .. => 13
  | .getGeometry .. => 14
  | .queryTree .. => 15
  | .internAtom .. => 16
  | .getAtomName .. => 17
  | .changeProperty .. => 18
  | .deleteProperty .. => 19
  | .getProperty .. => 20
  | .listProperties .. => 21
  | .setSelectionOwner .. => 22
  | .getSelectionOwner .. => 23
  | .convertSelection .. => 24
  | .sendEvent .. => 25
  | .grabPointer .. => 26
  | .ungrabPointer .. => 27
  | .grabKeyboard .. => 31
  | .ungrabKeyboard .. => 32
  | .queryPointer .. => 38
  | .translateCoordinates .. => 40
  | .setInputFocus .. => 42
  | .getInputFocus => 43
  | .createColormap .. => 78
  | .freeColormap .. => 79

/-- The framed opcode agrees with the operation table. -/
theorem opcode_eq (op : WindowRequest) : op.fields.opcode = op.opcode := by cases op <;> rfl

/-- Independent field parser. The enclosing model also verifies the reserved bytes. -/
private def parse (r : Request) : Option WindowRequest := do
  let b := r.body
  match r.opcode with
  | 1 =>
    let (id,b) ← r32 b
    let (parent,b) ← r32 b
    let (x,b) ← rS b
    let (y,b) ← rS b
    let (width,b) ← r16 b
    let (height,b) ← r16 b
    let (border,b) ← r16 b
    let (classTag,b) ← r16 b
    let (visual,b) ← r32 b
    let (mask,b) ← r32 b
    return .createWindow r.detail id parent x y width height border classTag visual ⟨mask,b⟩
  | 2 =>
    let (window,b) ← r32 b
    let (mask,b) ← r32 b
    return .changeWindowAttributes window ⟨mask,b⟩
  | 3 =>
    let (window,_) ← r32 b
    return .getWindowAttributes window
  | 4 =>
    let (window,_) ← r32 b
    return .destroyWindow window
  | 5 =>
    let (window,_) ← r32 b
    return .destroySubwindows window
  | 6 =>
    let (window,_) ← r32 b
    return .changeSaveSet r.detail window
  | 7 =>
    let (window,b) ← r32 b
    let (parent,b) ← r32 b
    let (x,b) ← rS b
    let (y,_) ← rS b
    return .reparentWindow window parent x y
  | 8 =>
    let (window,_) ← r32 b
    return .mapWindow window
  | 9 =>
    let (window,_) ← r32 b
    return .mapSubwindows window
  | 10 =>
    let (window,_) ← r32 b
    return .unmapWindow window
  | 11 =>
    let (window,_) ← r32 b
    return .unmapSubwindows window
  | 12 =>
    let (window,b) ← r32 b
    let (mask,b) ← r16 b
    let (_,b) ← r16 b
    return .configureWindow window mask b
  | 13 =>
    let (window,_) ← r32 b
    return .circulateWindow r.detail window
  | 14 =>
    let (drawable,_) ← r32 b
    return .getGeometry drawable
  | 15 =>
    let (window,_) ← r32 b
    return .queryTree window
  | 16 =>
    let (count,b) ← r16 b
    let (_,b) ← r16 b
    let name ← finalField count.toNat b
    return .internAtom (r.detail == 1) name
  | 17 =>
    let (atom,_) ← r32 b
    return .getAtomName atom
  | 18 =>
    let (window,b) ← r32 b
    let (property,b) ← r32 b
    let (typeAtom,b) ← r32 b
    let (format,b) ← r8 b
    let (_,b) ← r8 b
    let (_,b) ← r16 b
    let (count,b) ← r32 b
    let data ← finalField (count.toNat * unitSize format) b
    return .changeProperty r.detail window property typeAtom format data
  | 19 =>
    let (window,b) ← r32 b
    let (property,_) ← r32 b
    return .deleteProperty window property
  | 20 =>
    let (window,b) ← r32 b
    let (property,b) ← r32 b
    let (typeAtom,b) ← r32 b
    let (offset,b) ← r32 b
    let (count,_) ← r32 b
    return .getProperty (r.detail == 1) window property typeAtom offset count
  | 21 =>
    let (window,_) ← r32 b
    return .listProperties window
  | 22 =>
    let (owner,b) ← r32 b
    let (selection,b) ← r32 b
    let (time,_) ← r32 b
    return .setSelectionOwner owner selection time
  | 23 =>
    let (selection,_) ← r32 b
    return .getSelectionOwner selection
  | 24 =>
    let (requestor,b) ← r32 b
    let (selection,b) ← r32 b
    let (target,b) ← r32 b
    let (property,b) ← r32 b
    let (time,_) ← r32 b
    return .convertSelection requestor selection target property time
  | 25 =>
    let (destination,b) ← r32 b
    let (eventMask,b) ← r32 b
    return .sendEvent (r.detail == 1) destination eventMask b
  | 26 =>
    let (window,b) ← r32 b
    let (mask,b) ← r16 b
    let (pointerMode,b) ← r8 b
    let (keyboardMode,b) ← r8 b
    let (confineTo,b) ← r32 b
    let (cursor,b) ← r32 b
    let (time,_) ← r32 b
    return .grabPointer (r.detail == 1) window mask pointerMode keyboardMode confineTo cursor time
  | 27 =>
    let (time,_) ← r32 b
    return .ungrabPointer time
  | 31 =>
    let (window,b) ← r32 b
    let (time,b) ← r32 b
    let (pointerMode,b) ← r8 b
    let (keyboardMode,b) ← r8 b
    let (_,_) ← r16 b
    return .grabKeyboard (r.detail == 1) window time pointerMode keyboardMode
  | 32 =>
    let (time,_) ← r32 b
    return .ungrabKeyboard time
  | 38 =>
    let (window,_) ← r32 b
    return .queryPointer window
  | 40 =>
    let (src,b) ← r32 b
    let (dst,b) ← r32 b
    let (x,b) ← rS b
    let (y,_) ← rS b
    return .translateCoordinates src dst x y
  | 42 =>
    let (focus,b) ← r32 b
    let (time,_) ← r32 b
    return .setInputFocus r.detail focus time
  | 43 => return .getInputFocus
  | 78 =>
    let (id,b) ← r32 b
    let (window,b) ← r32 b
    let (visual,_) ← r32 b
    return .createColormap r.detail id window visual
  | 79 =>
    let (id,_) ← r32 b
    return .freeColormap id
  | _ => none

/-- Only validated operations can be submitted to the wire encoder. -/
def encode (lim : Limits) (caps : Request.Caps) (op : WindowRequest) : Result ByteArray :=
  if op.valid then op.fields.encode lim caps
  else .error (.invalidArgument "invalid X11 WindowRequest")

/-- Reject trailing junk and noncanonical unused fields after recovering typed values. -/
def model (r : Request) : Option WindowRequest := do
  let op ← parse r
  if op.valid && decide (op.fields.packet = r) then some op else none

/-- Decode a complete packet without using the source operation as a hint. -/
def decode (lim : Limits) (caps : Request.Caps) (b : ByteArray) : Result WindowRequest := do
  let r ← decodeRequest lim caps b
  let some op := model r | throw (.malformed "X11 request" 0 "invalid WindowRequest")
  return op

/-- Successful operations meet the framing law and pass operation-specific checks. -/
theorem wire (lim : Limits) (caps : Request.Caps) (op : WindowRequest) (b : ByteArray)
    (h : op.encode lim caps = .ok b) : op.valid ∧ op.fields.WireLaw lim caps b := by
  unfold encode at h
  split at h
  · exact ⟨by assumption,Fields.wire _ _ _ _ h⟩
  · contradiction


set_option maxHeartbeats 1500000 in
private theorem parse_fields (op : WindowRequest) (h : op.valid) :
    parse op.fields.packet = some op := by
  cases op <;>
    simp only [parse,fields,Fields.packet,ByteArray.append_assoc,read8,read16,read32,readS,
      bind,Option.bind,pure,flag_eq]

  case createWindow attrs =>
    simp only [valid,Bool.and_eq_true] at h
    rw [Values.aligned attrs 15 h.2]
  case changeWindowAttributes attrs => rw [Values.aligned attrs 15 h]
  case configureWindow mask values =>
    have he : Request.pad values = values := Values.aligned ⟨mask.toUInt32,values⟩ 7 h
    rw [he]
  case internAtom name => rw [short_final name h]
  case changeProperty format data =>
    simp only [valid,Bool.and_eq_true] at h
    rw [property_field format data h.2]
  case sendEvent event =>
    have he : event.size = 32 := eq_of_beq h
    rw [Fields.aligned event (by rw [he])]

/-- The typed model recovers every accepted operation from its bytes. -/
theorem decode_encode (lim : Limits) (caps : Request.Caps) (op : WindowRequest) (b : ByteArray)
    (h : op.encode lim caps = .ok b) : decode lim caps b = .ok op := by
  have hv := (wire _ _ _ _ h).1
  simp only [encode,hv,↓reduceIte,Fields.encode_eq] at h
  have hd := decodeRequest_encode _ _ _ _ h
  simp only [decode,hd,bind,Except.bind,model,parse_fields _ hv,Option.bind,hv,
    decide_true,Bool.and_self,↓reduceIte,pure,Except.pure]

end WindowRequest
end LeanGtk.X11.Wire
