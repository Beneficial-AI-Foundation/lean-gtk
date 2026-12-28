import LeanGtk.Backend.X11.Wire.RequestModel

/-! # XKB messages: turn the extension on and hear of a new layout (Plan.md §4.10 B-1, B-2)

X.Org xorgproto XKBproto.h and XKB.h. Two requests are modelled, `UseExtension` and
`SelectEvents`, with the reply to the first and the two events that report a change of the
keyboard layout. docs/requests-plan-2.md §4.2 says why both requests are needed: a server stops
sending `MappingNotify` to a client that has turned XKB on.

This file does not import the reply and event decoders of the core protocol, so that they can
import it, as with ShmReply and PresentReply.
-/

namespace LeanGtk.X11.Xkb
open Bytes Wire

/-- The name to ask for with QueryExtension. -/
def name : String := "XKEYBOARD"

/-- Connection-local codes from QueryExtension. All events of XKB share one event code. -/
structure Extension where
  opcode : UInt8
  firstEvent : UInt8
  deriving DecidableEq, Repr

/-- Extension codes lie outside the core ranges, the event below the synthetic bit. -/
def Extension.valid (e : Extension) : Bool :=
  e.opcode ≥ 128 && e.firstEvent ≥ 64 && e.firstEvent ≤ 127

/-! ## Requests -/

/-- The 16-bit number at offset `i` from the current position. -/
private def word (r : Reader) (i : Nat) (h : r.pos + i + 2 ≤ r.stop) : UInt16 :=
  (r.advance i (by omega)).le16 h

private theorem le16_write {w : Writer} {x : UInt16} {r : Reader} (hp : r.pos = w.size)
    (hs : r.pos + 2 ≤ r.stop) (hb : (w.u16le x).Extends r.bytes) : r.le16 hs = x := by
  have h := Reader.u16le_write hp (hp ▸ hs) hb
  rw [Reader.u16le,Reader.take_pos _ _ _ hs] at h
  cases h
  rfl

/-- Fields of `SelectEvents`. Bit `n` of the event masks stands for the event of kind `n`. The
defaults ask for every `NewKeyboardNotify` and `MapNotify` of the core keyboard. -/
structure Selection where
  device : UInt16 := 0x100
  affectWhich : UInt16 := 3
  clear : UInt16 := 0
  selectAll : UInt16 := 3
  affectMap : UInt16 := 0xff
  map : UInt16 := 0xff
  deriving DecidableEq, Repr

/-- The masks are consistent and need no detail fields after the fixed ones: every affected
event except `MapNotify`, which has its own two masks, is cleared or selected as a whole. -/
def Selection.valid (s : Selection) : Bool :=
  (s.clear ||| s.selectAll) &&& ~~~s.affectWhich == 0 && s.clear &&& s.selectAll == 0 &&
    s.affectWhich &&& ~~~(2 ||| s.clear ||| s.selectAll) == 0 && s.affectWhich ≤ 0xfff &&
    s.map &&& ~~~s.affectMap == 0 && s.affectMap ≤ 0xff

/-- The requests in use. Only `UseExtension` has a reply. -/
inductive Operation where
  /-- Turn XKB on for this client. The default is version 1.0, the only one there is. -/
  | useExtension (major : UInt16 := 1) (minor : UInt16 := 0)
  | selectEvents (selection : Selection := {})
  deriving DecidableEq, Repr

namespace Operation

/-- Protocol minor opcode, also used for error correlation. -/
def minor : Operation → UInt8
  | .useExtension .. => 0
  | .selectEvents _ => 1

/-- Reject a selection that the fixed fields cannot express. -/
def valid : Operation → Bool
  | .useExtension .. => true
  | .selectEvents s => s.valid

/-- Fields after the four-byte header, in protocol order. -/
def body : Operation → Writer
  | .useExtension major minor => ((Writer.empty 4).u16le major).u16le minor
  | .selectEvents s => (((((Writer.empty 12).u16le s.device).u16le s.affectWhich).u16le
      s.clear).u16le s.selectAll).u16le s.affectMap |>.u16le s.map

/-- Emit exactly one request with the negotiated major opcode. -/
def encode (lim : Limits) (caps : Request.Caps) (e : Extension) (op : Operation) :
    Result ByteArray :=
  if e.valid && op.valid then Request.encodePayload lim caps e.opcode op.minor op.body.bytes
  else .error (.invalidArgument "invalid XKB request")

private def fields (detail : UInt8) (r : Reader) : Option Operation :=
  match detail with
  | 0 => if h : r.pos + 4 ≤ r.stop then
      some (.useExtension (r.le16 (by omega)) (word r 2 (by omega))) else none
  | 1 => if h : r.pos + 12 ≤ r.stop then
      some (.selectEvents ⟨r.le16 (by omega),word r 2 (by omega),word r 4 (by omega),
        word r 6 (by omega),word r 8 (by omega),word r 10 (by omega)⟩) else none
  | _ => none

/-- Model of the server's decoder. The packet must be the encoding of the fields read. -/
def decode (lim : Limits) (caps : Request.Caps) (e : Extension) (b : ByteArray) :
    Result Operation := do
  let r ← decodeRequest lim caps b
  let some op := fields r.detail (.ofBytes r.body "XKB request")
    | throw (.malformed "X11 request" 0 "invalid XKB request")
  if op.valid && decide (Request.padded e.opcode op.minor op.body.bytes = r) then return op
  else throw (.malformed "X11 request" 0 "invalid XKB request")

/-- The body is a whole number of words, so nothing is padded. -/
theorem body_size (op : Operation) :
    op.body.bytes.size = match op with | .useExtension .. => 4 | .selectEvents _ => 12 := by
  cases op <;> rfl

private theorem fields_body (op : Operation) :
    fields op.minor (.ofBytes op.body.bytes "XKB request") = some op := by
  cases op with
  | useExtension major minor =>
    let w1 := (Writer.empty 4).u16le major
    let r := Reader.ofBytes (w1.u16le minor).bytes "XKB request"
    have stop : r.stop = 4 := rfl
    have pos : r.pos = 0 := rfl
    have a : r.le16 (by omega) = major :=
      le16_write (w := .empty 4) rfl (by omega) (Writer.extends_u16le w1 minor)
    have b : word r 2 (by omega) = minor := le16_write (w := w1) rfl _ (.refl _)
    show fields 0 r = _
    simp only [fields,a,b]
    exact dite_eq_left (by omega)
  | selectEvents s =>
    let w1 := (Writer.empty 12).u16le s.device
    let w2 := w1.u16le s.affectWhich
    let w3 := w2.u16le s.clear
    let w4 := w3.u16le s.selectAll
    let w5 := w4.u16le s.affectMap
    let w6 := w5.u16le s.map
    have e5 : w5.Extends w6.bytes := Writer.extends_u16le _ _
    have e4 : w4.Extends w6.bytes := (Writer.extends_u16le _ _).trans e5
    have e3 : w3.Extends w6.bytes := (Writer.extends_u16le _ _).trans e4
    have e2 : w2.Extends w6.bytes := (Writer.extends_u16le _ _).trans e3
    have e1 : w1.Extends w6.bytes := (Writer.extends_u16le _ _).trans e2
    let r := Reader.ofBytes w6.bytes "XKB request"
    have stop : r.stop = 12 := rfl
    have pos : r.pos = 0 := rfl
    have a : r.le16 (by omega) = s.device := le16_write (w := .empty 12) rfl (by omega) e1
    have b : word r 2 (by omega) = s.affectWhich := le16_write (w := w1) rfl _ e2
    have c : word r 4 (by omega) = s.clear := le16_write (w := w2) rfl _ e3
    have d : word r 6 (by omega) = s.selectAll := le16_write (w := w3) rfl _ e4
    have e : word r 8 (by omega) = s.affectMap := le16_write (w := w4) rfl _ e5
    have f : word r 10 (by omega) = s.map := le16_write (w := w5) rfl _ (.refl _)
    show fields 1 r = _
    simp only [fields,a,b,c,d,e,f]
    exact dite_eq_left (by omega)

/-- An accepted request is the framed body, from a valid extension and operation. -/
theorem encode_ok {lim : Limits} {caps : Request.Caps} {e : Extension} {op : Operation}
    {b : ByteArray} (h : op.encode lim caps e = .ok b) :
    e.valid ∧ op.valid ∧
      Request.encodePayload lim caps e.opcode op.minor op.body.bytes = .ok b := by
  unfold encode at h
  split at h
  · rename_i ok
    rw [Bool.and_eq_true] at ok
    exact ⟨ok.1,ok.2,h⟩
  · contradiction

/-- The model decoder recovers every accepted request from its bytes. -/
theorem decode_encode {lim : Limits} {caps : Request.Caps} {e : Extension} {op : Operation}
    {b : ByteArray} (h : op.encode lim caps e = .ok b) : decode lim caps e b = .ok op := by
  obtain ⟨_,valid,h⟩ := encode_ok h
  rw [Request.encodePayload_eq] at h
  have pad : Request.pad op.body.bytes = op.body.bytes := by
    have : pad4 op.body.bytes.size = 0 := by
      rw [body_size]
      cases op
      · exact (by decide : pad4 4 = 0)
      · exact (by decide : pad4 12 = 0)
    simp only [Request.pad,this,↓reduceIte]
  have hs := fields_body op
  have hs : fields (Request.padded e.opcode op.minor op.body.bytes).detail
      (.ofBytes (Request.padded e.opcode op.minor op.body.bytes).body "XKB request") =
        some op := by
    simpa only [Request.padded,pad] using hs
  simp only [decode,decodeRequest_encode _ _ _ _ h,bind,Except.bind,hs,valid,decide_true,
    Bool.and_self,↓reduceIte,pure,Except.pure]

end Operation

/-! ## Reply to `UseExtension` -/

/-- The server's answer. If `supported` is false the client must not use XKB. -/
structure Version where
  supported : Bool
  major : UInt16
  minor : UInt16
  deriving DecidableEq, Repr

/-- Read the 24 bytes after the standard eight-byte reply header. The header's detail byte is
the answer, passed in by the caller. The last 20 bytes are unused and not looked at. -/
def replyBody (detail : UInt8) : Decoder Version := fun r =>
  if detail > 1 then .error (.malformed r.source r.pos "invalid XKB reply boolean")
  else r.take 24 fun s h => ⟨detail == 1,s.le16 (by omega),word s 2 (by omega)⟩

/-- Read the reply to our `UseExtension` with the given sequence number, and nothing after it.
The reply has no additional words, so the length in its header must be zero. -/
def readVersion (sequence : UInt16) : Decoder Version := fun r =>
  match r.take 8 fun s h => (s.byte 0 (by omega),s.byte 1 (by omega),
      word s 2 (by omega),(s.advance 4 (by omega)).le32 (by simp only [Reader.advance]; omega)) with
  | .error err => .error err
  | .ok ((tag,detail,n,words),next) =>
    if tag != 1 || n != sequence || words != 0 then
      .error (.malformed r.source r.pos "unexpected XKB reply")
    else replyBody detail next

/-- Decode a buffer that holds exactly one reply. -/
def decodeVersion (sequence : UInt16) (b : ByteArray) : Result Version := do
  let (v,r) ← readVersion sequence (.ofBytes b "X11")
  let _ ← r.expectEnd
  return v

/-- Reply body as the server writes it, for the layout law and the test peer. -/
def Version.body (v : Version) (w : Writer := .empty 24) : Writer :=
  ((w.u16le v.major).u16le v.minor).zeros 20

/-- A whole reply as the server writes it. -/
def Version.reply (v : Version) (sequence : UInt16) : Writer :=
  v.body ((((Writer.empty 32).u8 1).u8 (if v.supported then 1 else 0)).u16le sequence |>.u32le 0)

/-- A version reply advances the input by exactly 32 bytes. -/
theorem readVersion_progress {sequence : UInt16} {r s : Reader} {v : Version}
    (ok : readVersion sequence r = .ok (v,s)) : r.Step 32 s ∧ s.remaining < r.remaining := by
  unfold readVersion at ok
  split at ok
  · contradiction
  rename_i head
  split at ok
  · contradiction
  unfold replyBody at ok
  split at ok
  · contradiction
  have step := chain (Reader.take_step head) (Reader.take_step ok)
  exact ⟨step,by have := step.remaining; omega⟩

/-- The answer depends on no byte outside the 32 of the reply. -/
theorem readVersion_local (sequence : UInt16) (r s : Reader) (source : r.source = s.source)
    (pos : r.pos = s.pos) (hr : 32 ≤ r.remaining) (hs : 32 ≤ s.remaining)
    (same : ∀ i < 32, r.bytes[r.pos+i]? = s.bytes[r.pos+i]?) :
    (readVersion sequence r).map Prod.fst = (readVersion sequence s).map Prod.fst := by
  unfold Reader.remaining at hr hs
  have byte (i : Nat) (hi : i < 32) (h₁ : r.pos + i < r.stop) (h₂ : s.pos + i < s.stop) :
      r.byte i h₁ = s.byte i h₂ := by
    have p : r.bytes[r.pos+i]? = some (r.byte i h₁) :=
      getElem?_pos r.bytes _ (Nat.lt_of_lt_of_le h₁ r.stop_le_size)
    have q : s.bytes[s.pos+i]? = some (s.byte i h₂) :=
      getElem?_pos s.bytes _ (Nat.lt_of_lt_of_le h₂ s.stop_le_size)
    rw [← pos,← same i hi,p] at q
    exact Option.some.inj q
  have word_eq (k : Nat) (hk : k + 2 ≤ 32) (h₁ : r.pos + k + 2 ≤ r.stop)
      (h₂ : s.pos + k + 2 ≤ s.stop) : word r k h₁ = word s k h₂ := by
    have a := byte k (by omega) (by omega) (by omega)
    have b := byte (k+1) (by omega) (by omega) (by omega)
    simp only [Reader.byte] at a b
    simp only [word,Reader.le16,Reader.byte,Reader.advance,Nat.add_assoc,Nat.add_zero,a,b]
  have long (h₁ : r.pos + 4 ≤ r.stop) (h₂ : s.pos + 4 ≤ s.stop)
      (g₁ : (r.advance 4 h₁).pos + 4 ≤ (r.advance 4 h₁).stop)
      (g₂ : (s.advance 4 h₂).pos + 4 ≤ (s.advance 4 h₂).stop) :
      (r.advance 4 h₁).le32 g₁ = (s.advance 4 h₂).le32 g₂ := by
    have a := byte 4 (by omega) (by omega) (by omega)
    have b := byte 5 (by omega) (by omega) (by omega)
    have c := byte 6 (by omega) (by omega) (by omega)
    have d := byte 7 (by omega) (by omega) (by omega)
    simp only [Reader.byte] at a b c d
    simp only [Reader.le32,Reader.byte,Reader.advance,Nat.add_assoc,Nat.reduceAdd,a,b,c,d]
  unfold readVersion
  rw [Reader.take_pos r 8 _ (by omega),Reader.take_pos s 8 _ (by omega)]
  dsimp only
  rw [byte 0 (by omega) (by omega) (by omega),byte 1 (by omega) (by omega) (by omega),
    word_eq 2 (by omega) (by omega) (by omega),
    long (by omega) (by omega) (by simp only [Reader.advance]; omega)
      (by simp only [Reader.advance]; omega)]
  split
  · simp only [Except.map,source,pos]
  unfold replyBody
  split
  · simp only [Except.map,Reader.advance,source,pos]
  rw [Reader.take_pos _ 24 _ (by simp only [Reader.advance]; omega),
    Reader.take_pos _ 24 _ (by simp only [Reader.advance]; omega)]
  have a : (r.advance 8 (by omega)).le16 _ = (s.advance 8 (by omega)).le16 _ :=
    word_eq 8 (by omega) (by omega) (by omega)
  have b : word (r.advance 8 (by omega)) 2 _ = word (s.advance 8 (by omega)) 2 _ :=
    word_eq 10 (by omega) (by omega) (by omega)
  simp only [Except.map,a,b]

private theorem le32_write {w : Writer} {x : UInt32} {r : Reader} (hp : r.pos = w.size)
    (hs : r.pos + 4 ≤ r.stop) (hb : (w.u32le x).Extends r.bytes) : r.le32 hs = x := by
  have h := Reader.u32le_write hp (hp ▸ hs) hb
  rw [Reader.u32le,Reader.take_pos _ _ _ hs] at h
  cases h
  rfl

private theorem byte_write {w : Writer} {x : UInt8} {r : Reader} {i : Nat} (hp : r.pos + i = w.size)
    (hs : r.pos + i < r.stop) (hb : (w.u8 x).Extends r.bytes) : r.byte i hs = x :=
  Reader.byte_of_extends hb hs (by rw [hp,Writer.size_u8]; omega)
    (by rw [hp,Writer.getElem?_u8]; simp)

private theorem body_write (v : Version) (w : Writer) (r : Reader) (hp : r.pos = w.size)
    (hs : r.pos + 24 ≤ r.stop) (hb : (v.body w).Extends r.bytes) :
    replyBody (if v.supported then 1 else 0) r = .ok (v,r.advance 24 hs) := by
  have e2 := (Writer.zeros_spec ((w.u16le v.major).u16le v.minor) 20).2.trans hb
  have e1 := (Writer.extends_u16le (w.u16le v.major) v.minor).trans e2
  have a := le16_write hp (by omega) e1
  have b : word r 2 (by omega) = v.minor := le16_write (w := w.u16le v.major)
    (by rw [Writer.size_u16le,← hp]; rfl) _ e2
  unfold replyBody
  rw [Reader.take_pos _ _ _ hs]
  simp only [a,b]
  obtain ⟨supported,major,minor⟩ := v
  cases supported <;> rfl

/-- The body decoder recovers every version the server can write and leaves nothing. -/
theorem replyBody_body (v : Version) :
    ∃ s, replyBody (if v.supported then 1 else 0) (.ofBytes v.body.bytes) = .ok (v,s) ∧
      s.remaining = 0 := by
  have size : v.body.bytes.size = 24 := (Writer.zeros_spec _ 20).1
  refine ⟨_,body_write v (.empty 24) (.ofBytes v.body.bytes) rfl
    (by simp only [Reader.ofBytes,size]; omega) (.refl _),?_⟩
  simp only [Reader.remaining,Reader.advance,Reader.ofBytes,size]

private theorem reply_write (v : Version) (sequence : UInt16) (r : Reader) (pos : r.pos = 0)
    (stop : 32 ≤ r.stop) (e : (v.reply sequence).Extends r.bytes) :
    readVersion sequence r =
      .ok (v,(r.advance 8 (by omega)).advance 24 (by simp only [Reader.advance]; omega)) := by
  let w1 := (Writer.empty 32).u8 1
  let w2 := w1.u8 (if v.supported then 1 else 0)
  let w3 := w2.u16le sequence
  let w4 := w3.u32le 0
  have e4 : w4.Extends r.bytes := (((Writer.extends_u16le w4 v.major).trans
    (Writer.extends_u16le _ v.minor)).trans (Writer.zeros_spec _ 20).2).trans e
  have e3 : w3.Extends r.bytes := (Writer.extends_u32le _ _).trans e4
  have e2 : w2.Extends r.bytes := (Writer.extends_u16le _ _).trans e3
  have e1 : w1.Extends r.bytes := (Writer.extends_u8 _ _).trans e2
  have h0 : r.byte 0 (by omega) = 1 := byte_write (w := .empty 32) (by rw [pos]; rfl) (by omega) e1
  have h1 : r.byte 1 (by omega) = if v.supported then 1 else 0 :=
    byte_write (w := w1) (by rw [pos]; rfl) (by omega) e2
  have h2 : word r 2 (by omega) = sequence :=
    le16_write (w := w2) (by simp only [Reader.advance,pos]; rfl) _ e3
  have h4 := le32_write (r := r.advance 4 (by omega)) (w := w3)
    (by simp only [Reader.advance,pos]; rfl) (by simp only [Reader.advance]; omega) e4
  have hb := body_write v w4 (r.advance 8 (by omega)) (by simp only [Reader.advance,pos]; rfl)
    (by simp only [Reader.advance]; omega) e
  unfold readVersion
  rw [Reader.take_pos _ _ _ (by omega)]
  simp only [h0,h1,h2,h4,bne_self_eq_false,Bool.or_self,Bool.false_eq_true,↓reduceIte]
  exact hb

/-- Every reply the server can write is recovered, whatever follows it. -/
theorem readVersion_reply (v : Version) (sequence : UInt16) (rest : ByteArray) :
    ∃ s, readVersion sequence (.ofBytes ((v.reply sequence).bytes ++ rest)) = .ok (v,s) ∧
      s.remaining = rest.size := by
  have size : (v.reply sequence).bytes.size = 32 := (Writer.zeros_spec _ 20).1
  have all : ((v.reply sequence).bytes ++ rest).size = 32 + rest.size := by
    rw [ByteArray.size_append,size]
  have e : (v.reply sequence).Extends ((v.reply sequence).bytes ++ rest) := by
    refine ⟨by simp only [Writer.size,all,size]; omega,fun i hi => ?_⟩
    have hi' : i < (v.reply sequence).bytes.size := hi
    simp [getElem?_def,hi']; omega
  have ok := reply_write v sequence (.ofBytes ((v.reply sequence).bytes ++ rest)) rfl
    (by simp only [Reader.ofBytes,all]; omega) e
  refine ⟨_,ok,?_⟩
  have step := (readVersion_progress ok).1.remaining
  simp only [Reader.remaining,Reader.ofBytes,all] at step ⊢
  omega

private theorem le16_bytes (r : Reader) (h : r.pos + 2 ≤ r.stop) :
    r.byte 0 (by omega) = (r.le16 h).toUInt8 ∧ r.byte 1 (by omega) = (r.le16 h >>> 8).toUInt8 := by
  have a := (r.byte 0 (by omega)).toNat_lt
  have b := (r.byte 1 (by omega)).toNat_lt
  constructor <;> apply UInt8.toNat_inj.mp <;>
    simp only [Reader.le16,UInt16.toNat_toUInt8,UInt16.toNat_shiftRight,UInt16.toNat_ofNat',
      UInt16.reduceToNat,Nat.reduceMod,Nat.shiftRight_eq_div_pow] <;> omega

private theorem le32_zero (r : Reader) (h : r.pos + 4 ≤ r.stop) (z : r.le32 h = 0) :
    r.byte 0 (by omega) = 0 ∧ r.byte 1 (by omega) = 0 ∧ r.byte 2 (by omega) = 0 ∧
      r.byte 3 (by omega) = 0 := by
  have a := (r.byte 0 (by omega)).toNat_lt
  have b := (r.byte 1 (by omega)).toNat_lt
  have c := (r.byte 2 (by omega)).toNat_lt
  have d := (r.byte 3 (by omega)).toNat_lt
  have z := congrArg UInt32.toNat z
  simp only [Reader.le32,UInt32.toNat_ofNat',UInt32.toNat_zero] at z
  refine ⟨?_,?_,?_,?_⟩ <;> apply UInt8.toNat_inj.mp <;> simp only [UInt8.toNat_zero] <;> omega

/-- The first twelve bytes of a reply, those that mean something. -/
private def start (tag answer : UInt8) (n : UInt16) (words : UInt32) (major minor : UInt16) :
    Writer :=
  ((((((Writer.empty 32).u8 tag).u8 answer).u16le n).u32le words).u16le major).u16le minor

private theorem start_minor (t a : UInt8) (n : UInt16) (w : UInt32) (x y : UInt16) :
    (start t a n w x y).bytes[10]? = some y.toUInt8 ∧
      (start t a n w x y).bytes[11]? = some (y >>> 8).toUInt8 := ⟨rfl,rfl⟩

private theorem reply_start (v : Version) (n : UInt16) (i : Nat) (hi : i < 12) :
    (v.reply n).bytes[i]? =
      (start 1 (if v.supported then 1 else 0) n 0 v.major v.minor).bytes[i]? := by
  have h : v.reply n = (start 1 (if v.supported then 1 else 0) n 0 v.major v.minor).zeros 20 := by
    simp only [Version.reply,Version.body,start]
  have s0 : (Writer.empty 32).size = 0 := rfl
  rw [h]
  exact (Writer.zeros_spec _ 20).2.2 i (by
    simp only [start,Writer.size_u16le,Writer.size_u32le,Writer.size_u8,s0]; omega)

/-- An accepted reply has the bytes that the server writes for the version read, in all twelve
bytes that mean something: the tag, the answer, the sequence number, the zero length and the
two halves of the version. -/
theorem readVersion_sound {sequence : UInt16} {r s : Reader} {v : Version}
    (ok : readVersion sequence r = .ok (v,s)) :
    ∀ i < 12, r.bytes[r.pos+i]? = (v.reply sequence).bytes[i]? := by
  have fit : r.pos + 32 ≤ r.stop := by
    have := (readVersion_progress ok).1.pos
    have := (readVersion_progress ok).1.stop
    have := s.pos_le_stop
    omega
  unfold readVersion at ok
  rw [Reader.take_pos _ _ _ (by omega)] at ok
  dsimp only at ok
  split at ok
  · contradiction
  rename_i head
  simp only [Bool.or_eq_true,bne_iff_ne,ne_eq,not_or,Decidable.not_not] at head
  obtain ⟨⟨tag,seq⟩,words⟩ := head
  unfold replyBody at ok
  split at ok
  · contradiction
  rename_i flag
  rw [Reader.take_pos _ _ _ (by simp only [Reader.advance]; omega)] at ok
  cases ok
  have q := le16_bytes (r.advance 2 (by omega)) (by simp only [Reader.advance]; omega)
  have z := le32_zero (r.advance 4 (by omega)) _ words
  have a := le16_bytes (r.advance 8 (by omega)) (by simp only [Reader.advance]; omega)
  have b := le16_bytes ((r.advance 8 (by omega)).advance 2 (by simp only [Reader.advance]; omega))
    (by simp only [Reader.advance]; omega)
  have seq' : (r.advance 2 (by omega)).le16 (by simp only [Reader.advance]; omega) = sequence := seq
  rw [seq'] at q
  have flag' : r.byte 1 (by omega) =
      if (r.byte 1 (by omega) == 1) = true then 1 else 0 := by
    have h : ¬ (r.byte 1 (by omega)).toNat > 1 := flag
    split
    · exact beq_iff_eq.mp (by assumption)
    · rename_i no
      have no : (r.byte 1 (by omega)).toNat ≠ 1 := fun h =>
        no (beq_iff_eq.mpr (UInt8.toNat_inj.mp h))
      apply UInt8.toNat_inj.mp
      show _ = 0
      omega
  have b0 : r.byte 10 (by omega) =
      (word (r.advance 8 (by omega)) 2 (by simp only [Reader.advance]; omega)).toUInt8 := b.1
  have b1 : r.byte 11 (by omega) =
      (word (r.advance 8 (by omega)) 2 (by simp only [Reader.advance]; omega) >>> 8).toUInt8 := b.2
  have get (i : Nat) (h : r.pos + i < r.stop) : r.bytes[r.pos+i]? = some (r.byte i h) :=
    getElem?_pos r.bytes _ (Nat.lt_of_lt_of_le h r.stop_le_size)
  intro i hi
  rw [reply_start _ _ i hi]
  rw [get i (by omega)]
  match i, hi with
  | 0, _ => exact congrArg some tag
  | 1, _ => exact congrArg some flag'
  | 2, _ => exact congrArg some q.1
  | 3, _ => exact congrArg some q.2
  | 4, _ => exact congrArg some z.1
  | 5, _ => exact congrArg some z.2.1
  | 6, _ => exact congrArg some z.2.2.1
  | 7, _ => exact congrArg some z.2.2.2
  | 8, _ => exact congrArg some a.1
  | 9, _ => exact congrArg some a.2
  | 10, _ => rw [(start_minor ..).1,b0]
  | 11, _ => rw [(start_minor ..).2,b1]
  | n+12, h => omega

/-! ## Events -/

/-- The two events after which the key tables must be made again. -/
inductive Notice where
  /-- `NewKeyboardNotify`: another keyboard, or another layout for it. -/
  | newKeyboard
  /-- `MapNotify`: some keys mean something else. -/
  | map
  deriving DecidableEq, Repr

/-- The kind of an event of XKB, in byte 1. -/
def Notice.kind : Notice → UInt8
  | .newKeyboard => 0
  | .map => 1

/-- Recognize an event whose first byte is already split into its code and the synthetic bit,
as in `ServerEvent`. `kind` is byte 1. An event that a client sent is not trusted. -/
def notice? (e : Extension) (code : UInt8) (sent : Bool) (kind : UInt8) : Option Notice :=
  if e.valid && !sent && code == e.firstEvent then
    if kind == 0 then some .newKeyboard else if kind == 1 then some .map else none
  else none

/-- Recognize a whole event on the wire. Only the first two of its 32 bytes are read. -/
def decodeNotice (e : Extension) (b : ByteArray) : Option Notice :=
  if h : b.size = 32 then notice? e (b[0] &&& 0x7f) (b[0] ≥ 128) b[1] else none

/-- A notice comes exactly from a real event of this extension with one of the two kinds. -/
theorem notice_iff (e : Extension) (code : UInt8) (sent : Bool) (kind : UInt8) (n : Notice) :
    notice? e code sent kind = some n ↔
      e.valid ∧ sent = false ∧ code = e.firstEvent ∧ kind = n.kind := by
  unfold notice?
  split
  · rename_i ok
    simp only [Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,beq_iff_eq] at ok
    simp only [ok,true_and]
    cases n <;> simp only [Notice.kind,beq_iff_eq] <;> split <;> simp_all
  · rename_i no
    simp only [Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,beq_iff_eq] at no
    simp only [reduceCtorEq,false_iff]
    exact fun h => no ⟨⟨h.1,h.2.1⟩,h.2.2.1⟩

end LeanGtk.X11.Xkb
