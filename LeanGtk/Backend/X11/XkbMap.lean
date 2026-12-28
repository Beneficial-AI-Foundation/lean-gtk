import LeanGtk.Backend.X11.Wire.RequestModel

/-! # XKB key symbols by layout and level (Plan.md §4.10 B-1, B-2, B-6)

`XkbGetMap` for the key symbols alone, and a total decoder of its reply. Layouts are those of
X.Org's XKBproto.h (`xkbGetMapReq`, `xkbGetMapReply`, `xkbSymMapWireDesc`), and the rule for a
layout that a key lacks is that of XKB.h and XKBstr.h. The fixed part of the reply has 40 bytes,
eight more than an ordinary reply. Then comes one record for each key: `ktIndex[4]`,
`groupInfo`, `width`, `nSyms` and the symbols, layout after layout.

The key types are not read, so the caller chooses the level. The file does not import the
session's reply decoder, so that the decoder can import it, as with RandRReply.
-/

namespace LeanGtk.X11.XkbMap
open Bytes Wire

/-! ## Request -/

/-- The fields after the four-byte header: the core keyboard, all key symbols, nothing else. -/
def requestBody : ByteArray := (((Writer.empty 24).u16le 0x100).u16le 2 |>.zeros 20).bytes

/-- `XkbGetMap` has the minor opcode 8. -/
def request (major : UInt8) : Request := ⟨major,8,requestBody⟩

/-- Emit the request with the major opcode of `QueryExtension "XKEYBOARD"`. -/
def encode (lim : Limits) (caps : Request.Caps) (major : UInt8) : Result ByteArray :=
  if major < 128 || caps.standard < 7 then
    .error (.invalidArgument "invalid XKB opcode or request limit")
  else (request major).encode lim caps

/-- An accepted request has 28 bytes, and the model of the server's decoder reads it back. -/
theorem encode_wire {lim : Limits} {caps : Request.Caps} {major : UInt8} {b : ByteArray}
    (ok : encode lim caps major = .ok b) :
    128 ≤ major ∧ b.size = 28 ∧ decodeRequest lim caps b = .ok (request major) := by
  unfold encode at ok
  split at ok
  · contradiction
  rename_i good
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,UInt8.not_lt,UInt16.not_lt] at good
  refine ⟨good.1,?_,decodeRequest_encode _ _ _ _ ok⟩
  obtain ⟨l,plan,_,size⟩ := Request.encoded _ _ _ _ ok
  have body : (request major).body.size = 24 := show requestBody.size = 24 by decide +kernel
  have fits : 7 ≤ caps.standard.toNat := UInt16.le_iff_toNat_le.mp good.2
  rw [body] at plan
  simp only [Request.plan,show 24 / 4 + 1 = 7 from rfl,fits,↓reduceIte] at plan
  repeat' split at plan
  all_goals first | contradiction | (cases plan; exact size)

/-! ## Symbols -/

/-- The symbols of one key, layout after layout, each with `width` levels. -/
structure Key where
  /-- The number of layouts and the rule for a layout that the key lacks. -/
  groupInfo : UInt8
  /-- Levels of each layout. -/
  width : UInt8
  /-- `layouts * width` symbols. A level without a symbol has 0 (`NoSymbol`). -/
  syms : Array UInt32
  deriving DecidableEq, Repr

/-- Number of layouts: the low four bits (`XkbNumGroups`). -/
def Key.layouts (k : Key) : Nat := (k.groupInfo &&& 0x0f).toNat

/-- What the server promises about each key. XKB has at most four layouts. -/
def Key.Valid (k : Key) : Prop := k.layouts ≤ 4 ∧ k.syms.size = k.layouts * k.width.toNat

/-- The layout of the key that serves the keyboard's layout `g`. One that the key lacks
follows bits 6 and 7: 1 clamps to the last, 2 goes to the layout in bits 4 and 5, or to the
first if the key lacks that too, and anything else wraps around. -/
def Key.layout? (k : Key) (g : Nat) : Option Nat :=
  let n := k.layouts
  if n = 0 then none
  else if g < n then some g
  else if k.groupInfo >>> 6 = 1 then some (n - 1)
  else if k.groupInfo >>> 6 = 2 then
    let to := ((k.groupInfo >>> 4) &&& 3).toNat
    some (if to < n then to else 0)
  else some (g % n)

/-- The symbol of a layout and a level, or `none` if the key has no such level. `NoSymbol`
is returned as 0. -/
def Key.symbol (k : Key) (g level : Nat) : Option UInt32 := do
  let g ← k.layout? g
  if level < k.width.toNat then k.syms[g * k.width.toNat + level]? else none

/-- The symbols of consecutive keycodes. -/
structure SymMap where
  /-- Keycode of the first entry. -/
  first : UInt8
  /-- One entry for each keycode from `first`. -/
  keys : Array Key
  deriving DecidableEq, Repr

/-- The entry of a keycode, if the reply has it. -/
def SymMap.key? (m : SymMap) (code : UInt8) : Option Key :=
  if m.first ≤ code then m.keys[code.toNat - m.first.toNat]? else none

/-- The symbol of a key, a layout of the keyboard and a level. -/
def SymMap.symbol (m : SymMap) (code : UInt8) (g level : Nat) : Option UInt32 := do
  (← m.key? code).symbol g level

/-- Bytes of one record. -/
def Key.wireSize (k : Key) : Nat := 8 + 4 * k.syms.size

/-- Bytes of all records. -/
def SymMap.wireSize (m : SymMap) : Nat := Fold.weigh Key.wireSize m.keys.toList

/-- Every key is valid, and all keycodes lie in the range `[lo, hi]` of the setup. -/
structure SymMap.Valid (lo hi : UInt8) (m : SymMap) : Prop where
  /-- `layouts * width` symbols for each key. -/
  keys : ∀ k ∈ m.keys, k.Valid
  /-- There is at least one key. -/
  nonempty : 0 < m.keys.size
  /-- The first keycode is not below the range. -/
  lower : lo ≤ m.first
  /-- The last keycode is not above the range. -/
  upper : m.first.toNat + m.keys.size ≤ hi.toNat + 1

/-- The map holds exactly the keycodes `first` to `last`. -/
def SymMap.covers (m : SymMap) (first last : UInt8) : Bool :=
  m.first == first && first ≤ last && m.keys.size == last.toNat + 1 - first.toNat

/-- A map that covers a range has an entry for each keycode in it, and no other. -/
theorem SymMap.covers_key {m : SymMap} {first last : UInt8} (h : m.covers first last = true)
    (code : UInt8) : (m.key? code).isSome = (first ≤ code && code ≤ last) := by
  simp only [covers,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨rfl,le⟩,size⟩ := h
  have le := UInt8.le_iff_toNat_le.mp le
  unfold key?
  by_cases low : m.first ≤ code
  · have := UInt8.le_iff_toNat_le.mp low
    rw [Bool.eq_iff_iff]
    simp only [low,↓reduceIte,isSome_getElem?,decide_true,Bool.true_and,size,
      UInt8.le_iff_toNat_le,decide_eq_true_eq]
    omega
  · simp [low]

/-- A layout that the key has serves itself. -/
theorem Key.layout_self {k : Key} {g : Nat} (h : g < k.layouts) : k.layout? g = some g := by
  simp only [layout?]
  rw [ite_eq_right (by omega),ite_eq_left h]

/-- Every rule ends at a layout that the key has. -/
theorem Key.layout_lt {k : Key} {g h : Nat} (ok : k.layout? g = some h) : h < k.layouts := by
  simp only [layout?] at ok
  split at ok
  · contradiction
  rename_i some
  have := Nat.mod_lt g (Nat.pos_of_ne_zero some)
  repeat' split at ok
  all_goals cases ok; omega

/-- A key with a layout serves every layout of the keyboard. -/
theorem Key.layout_isSome (k : Key) (g : Nat) : (k.layout? g).isSome = (k.layouts != 0) := by
  simp only [layout?]
  repeat' split
  all_goals simp_all

/-- A key without layouts has no symbol. -/
theorem Key.symbol_none {k : Key} (h : k.layouts = 0) (g level : Nat) :
    k.symbol g level = none := by
  simp [symbol,layout?,h]

/-- A layout and a level of a valid key name a position inside its symbols. -/
theorem Key.Valid.index {k : Key} (valid : k.Valid) {g level : Nat} (hg : g < k.layouts)
    (hl : level < k.width.toNat) : g * k.width.toNat + level < k.syms.size := by
  rw [valid.2]
  have := Nat.mul_le_mul_right k.width.toNat (Nat.succ_le_of_lt hg)
  rw [Nat.succ_mul] at this
  omega

/-- A layout and a level that the key has give the symbol at `g * width + level`. -/
theorem Key.Valid.symbol {k : Key} (valid : k.Valid) {g level : Nat} (hg : g < k.layouts)
    (hl : level < k.width.toNat) :
    k.symbol g level = some (k.syms[g * k.width.toNat + level]'(valid.index hg hl)) := by
  simp [Key.symbol,layout_self hg,hl,valid.index hg hl]

/-- A valid key has a symbol, possibly `NoSymbol`, for any layout exactly at its levels. -/
theorem Key.Valid.symbol_isSome {k : Key} (valid : k.Valid) (g level : Nat) :
    (k.symbol g level).isSome = (k.layouts != 0 && decide (level < k.width.toNat)) := by
  have some := k.layout_isSome g
  cases h : k.layout? g with
  | none => simp_all [Key.symbol]
  | some h' =>
    have := valid.index (level := level) (layout_lt h)
    have some : k.layouts ≠ 0 := by have := layout_lt h; omega
    have eq : k.symbol g level =
        if level < k.width.toNat then k.syms[h' * k.width.toNat + level]? else none := by
      simp [Key.symbol,h]
    rw [eq]
    by_cases hl : level < k.width.toNat
    · simp [hl,this hl,some]
    · simp [hl]

/-- The entry of a keycode is one of the keys. -/
theorem SymMap.key_mem {m : SymMap} {code : UInt8} {k : Key} (h : m.key? code = some k) :
    k ∈ m.keys := by
  unfold key? at h
  split at h
  · exact Array.mem_of_getElem? h
  · contradiction

/-- In a valid map, a layout and a level that the key has give the symbol at
`g * width + level` of its record. -/
theorem SymMap.Valid.symbol {lo hi : UInt8} {m : SymMap} (valid : m.Valid lo hi)
    {code : UInt8} {k : Key} (hk : m.key? code = some k) {g level : Nat} (hg : g < k.layouts)
    (hl : level < k.width.toNat) :
    ∃ x, k.syms[g * k.width.toNat + level]? = some x ∧ m.symbol code g level = some x := by
  have ok := valid.keys k (key_mem hk)
  exact ⟨_,Array.getElem?_eq_getElem (ok.index hg hl),by simp [SymMap.symbol,hk,ok.symbol hg hl]⟩

/-! ## Reply -/

private def check (b : Bool) (msg : String) : Decoder Unit := fun r =>
  if b then .ok ((),r) else .error (.malformed r.source r.pos msg)

private def skip (n : Nat) : Decoder Unit := fun r => r.skip n

private def left (n : Nat) (msg : String) : Decoder Unit := fun r =>
  check (r.remaining == n) msg r

/-- Read `n` items in order, as a tail call. -/
private def many {α : Type} (item : Decoder α) : Nat → Array α → Decoder (Array α)
  | 0, acc => fun r => .ok (acc,r)
  | n+1, acc => fun r =>
    match item r with
    | .error e => .error e
    | .ok (x,s) => many item n (acc.push x) s

private def key : Decoder Key := do
  skip 4
  let groupInfo ← Reader.u8
  let width ← Reader.u8
  let count ← Reader.u16le
  check ((Key.mk groupInfo width #[]).layouts ≤ 4) "too many XKB layouts"
  check (count.toNat == (Key.mk groupInfo width #[]).layouts * width.toNat)
    "inconsistent XKB symbol count"
  let syms ← many Reader.u32le count.toNat #[]
  return ⟨groupInfo,width,syms⟩

/-- Read the reply after its first eight bytes. The window must end with the reply, and
`[lo, hi]` is the keycode range of the setup. `present` must name the key symbols alone.
The server also sets fields of absent parts (`totalTypes`), so these are ignored: the size
of the reply leaves no room for another part. The limit is `displayReply`. -/
def replyBody (lim : Limits) (lo hi : UInt8) : Decoder SymMap := bounded lim do
  skip 4
  let present ← Reader.u16le
  check (present == 2) "unexpected part of an XKB map"
  skip 3
  let first ← Reader.u8
  let total ← Reader.u16le
  let count ← Reader.u8
  skip 19
  check (count != 0 && lo ≤ first && first.toNat + count.toNat ≤ hi.toNat + 1)
    "XKB keys outside the setup range"
  left (8 * count.toNat + 4 * total.toNat) "inconsistent XKB reply counts"
  let keys ← many key count.toNat #[]
  left 0 "unused XKB symbol count"
  return ⟨first,keys⟩

/-- Decode a buffer that holds exactly one reply. -/
def decode (lim : Limits) (lo hi : UInt8) (b : ByteArray) : Result SymMap :=
  (·.1) <$> (bounded lim (do
    let tag ← Reader.u8
    check (tag == 1) "expected X11 reply"
    skip 3
    let words ← Reader.u32le
    left (24 + 4 * words.toNat) "inconsistent reply size"
    replyBody lim lo hi) : Decoder SymMap) (.ofBytes b "X11")

/-! ## Bounds -/

/-- The decoder sees only its window. A success advances by `n` bytes, and `P` relates the
bytes that were left before, the value and `n`. -/
private def Reads {α : Type} (d : Decoder α) (P : Nat → α → Nat → Prop) : Prop :=
  (∀ r s, r.Agree s → Reader.SameResult (d r) (d s)) ∧
  ∀ r a s, d r = .ok (a,s) → ∃ n, r.Step n s ∧ P r.remaining a n

private theorem Reads.mono {α : Type} {d : Decoder α} {P Q : Nat → α → Nat → Prop}
    (h : Reads d P) (imp : ∀ l a n, P l a n → Q l a n) : Reads d Q :=
  ⟨h.1,fun r a s ok => let ⟨n,step,p⟩ := h.2 r a s ok; ⟨n,step,imp _ a n p⟩⟩

private theorem bind_eq {α β : Type} (d : Decoder α) (f : α → Decoder β) (r : Reader) :
    (d >>= f) r = match d r with | .error e => .error e | .ok (a,s) => f a s := by
  change (d r).bind (fun p => f p.1 p.2) = _
  cases d r <;> rfl

private theorem Reads.bind {α β : Type} {d : Decoder α} {f : α → Decoder β}
    {P : Nat → α → Nat → Prop} {Q : Nat → β → Nat → Prop} (h : Reads d P)
    (next : ∀ a, Reads (f a) (fun l b n => ∀ m, P (m+l) a m → Q (m+l) b (m+n))) :
    Reads (d >>= f) Q := by
  constructor
  · intro r s same
    have one := h.1 r s same
    rw [bind_eq,bind_eq]
    rcases hr : d r with e | ⟨a,r'⟩ <;> rcases hs : d s with e' | ⟨b,s'⟩ <;>
      simp only [hr,hs,Reader.SameResult] at one ⊢
    · exact one
    · obtain ⟨rfl,same⟩ := one
      exact (next _).1 _ _ same
  · intro r b t ok
    rw [bind_eq] at ok
    rcases hr : d r with e | ⟨a,s⟩ <;> simp only [hr] at ok
    · contradiction
    · obtain ⟨m,step,pa⟩ := h.2 _ _ _ hr
      obtain ⟨n,step',q⟩ := (next a).2 _ _ _ ok
      have eq : r.remaining = m + s.remaining := by have := step.remaining; omega
      rw [eq] at pa ⊢
      exact ⟨m+n,chain step step',q m pa⟩

private theorem Reads.pure {α : Type} {P : Nat → α → Nat → Prop} (a : α) (h : ∀ l, P l a 0) :
    Reads (pure a : Decoder α) P :=
  ⟨fun _ _ same => ⟨rfl,same⟩,fun r b s ok => by cases ok; exact ⟨0,⟨rfl,rfl,rfl,rfl⟩,h _⟩⟩

private theorem remaining_agree {r s : Reader} (same : r.Agree s) :
    r.remaining = s.remaining := by
  simp only [Reader.remaining,same.2.1,same.2.2.1]

private theorem check_reads (b : Bool) (msg : String) :
    Reads (check b msg) (fun _ _ n => n = 0 ∧ b = true) := by
  cases b
  · refine ⟨fun r s same => ?_,fun r a s ok => by contradiction⟩
    simp [check,Reader.SameResult,same.1,same.2.1]
  · exact ⟨fun _ _ same => ⟨rfl,same⟩,
      fun r a s ok => by cases ok; exact ⟨0,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩⟩

private theorem left_reads (k : Nat) (msg : String) :
    Reads (left k msg) (fun l _ n => n = 0 ∧ l = k) := by
  constructor
  · intro r s same
    simp only [left,remaining_agree same]
    exact (check_reads _ msg).1 r s same
  · intro r a s ok
    obtain ⟨n,step,zero,eq⟩ := (check_reads _ msg).2 r a s ok
    exact ⟨n,step,zero,beq_iff_eq.mp eq⟩

private theorem skip_reads (n : Nat) : Reads (skip n) (fun _ _ m => m = n) :=
  ⟨fun _ _ => Reader.skip_agree n,fun _ _ _ ok => ⟨n,Reader.skip_step ok,rfl⟩⟩

private theorem u8_reads : Reads Reader.u8 (fun _ _ m => m = 1) :=
  ⟨fun _ _ => Reader.u8_agree,fun _ _ _ ok => ⟨1,Reader.u8_step ok,rfl⟩⟩

private theorem u16_reads : Reads Reader.u16le (fun _ _ m => m = 2) :=
  ⟨fun _ _ => Reader.u16le_agree,fun _ _ _ ok => ⟨2,Reader.u16le_step ok,rfl⟩⟩

private theorem u32_reads : Reads Reader.u32le (fun _ _ m => m = 4) :=
  ⟨fun _ _ => Reader.u32le_agree,fun _ _ _ ok => ⟨4,Reader.u32le_step ok,rfl⟩⟩

private theorem bounded_reads {α : Type} {lim : Limits} {d : Decoder α}
    {P : Nat → α → Nat → Prop} (h : Reads d P) :
    Reads (bounded lim d) (fun l a n => P l a n ∧ l ≤ lim.displayReply) := by
  constructor
  · intro r s same
    simp only [bounded,remaining_agree same]
    split
    · exact h.1 r s same
    · rfl
  · intro r a s ok
    obtain ⟨fits,ok⟩ := bounded_ok ok
    obtain ⟨n,step,p⟩ := h.2 r a s ok
    exact ⟨n,step,p,fits⟩

private theorem many_reads {α : Type} {item : Decoder α} {cost : α → Nat} {P : α → Prop}
    (h : Reads item (fun _ a n => n = cost a ∧ P a)) (n : Nat) (acc : Array α) :
    Reads (many item n acc) (fun _ out m => ∃ xs : List α, out.toList = acc.toList ++ xs ∧
      xs.length = n ∧ (∀ x ∈ xs, P x) ∧ m = (xs.map cost).sum) := by
  induction n generalizing acc with
  | zero => exact Reads.pure acc fun _ => ⟨[],by simp⟩
  | succ n ih =>
    have eq : many item (n+1) acc = item >>= fun x => many item n (acc.push x) := by
      funext r
      rw [bind_eq,many]
    rw [eq]
    refine h.bind fun x => (ih (acc.push x)).mono ?_
    rintro _ out m ⟨xs,same,len,all,rfl⟩ k ⟨rfl,px⟩
    exact ⟨x::xs,by simp [same],by simp [len],by simpa using ⟨px,all⟩,by simp⟩

private theorem sum_four (xs : List UInt32) : (xs.map fun _ => 4).sum = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons]; omega

private theorem key_reads : Reads key (fun _ k n => n = k.wireSize ∧ k.Valid) := by
  unfold key
  refine (skip_reads 4).bind fun _ => u8_reads.bind fun info => u8_reads.bind fun width =>
    u16_reads.bind fun count => (check_reads _ _).bind fun _ => (check_reads _ _).bind fun _ =>
    (many_reads (cost := fun _ => 4) (P := fun _ => True)
      (u32_reads.mono fun _ _ _ h => ⟨h,trivial⟩) _ _).bind fun syms => Reads.pure _ ?_
  rintro _ m ⟨xs,same,len,-,rfl⟩ a ⟨rfl,size⟩ b ⟨rfl,few⟩ c rfl d rfl e rfl f rfl
  have total : syms.size = count.toNat := by
    rw [← Array.length_toList,same]; simpa using len
  rw [sum_four]
  refine ⟨?_,of_decide_eq_true few,?_⟩
  · simp only [Key.wireSize]; omega
  · rw [total]; exact beq_iff_eq.mp size

private theorem replyBody_reads (lim : Limits) (lo hi : UInt8) :
    Reads (replyBody lim lo hi) (fun l m n =>
      (n = 32 + m.wireSize ∧ l = n ∧ m.Valid lo hi) ∧ l ≤ lim.displayReply) := by
  unfold replyBody
  refine bounded_reads <| (skip_reads 4).bind fun _ => u16_reads.bind fun present =>
    (check_reads _ _).bind fun _ => (skip_reads 3).bind fun _ => u8_reads.bind fun first =>
    u16_reads.bind fun total => u8_reads.bind fun count => (skip_reads 19).bind fun _ =>
    (check_reads _ _).bind fun _ => (left_reads _ _).bind fun _ =>
    (many_reads key_reads _ _).bind fun keys => (left_reads _ _).bind fun _ => Reads.pure _ ?_
  rintro l a ⟨rfl,rest⟩ m ⟨xs,same,len,all,rfl⟩ b ⟨rfl,-⟩ c ⟨rfl,range⟩ d rfl e rfl f rfl g rfl
    h rfl i ⟨rfl,-⟩ j rfl k rfl
  have same : keys.toList = xs := by simpa using same
  have size : keys.size = count.toNat := by rw [← Array.length_toList,same,len]
  simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,decide_eq_true_eq] at range
  have pos : count.toNat ≠ 0 := fun h => range.1.1 (UInt8.toNat_inj.mp h)
  refine ⟨?_,?_,fun k hk => all k (same ▸ Array.mem_toList_iff.mpr hk),?_,range.1.2,?_⟩
  · simp only [SymMap.wireSize,same,Fold.weigh_eq]; omega
  · omega
  · simp only [size]; omega
  · simp only [size]; exact range.2

/-- Bytes outside the window have no influence on the result, not even on an error. -/
theorem replyBody_agree {lim : Limits} {lo hi : UInt8} {r s : Reader} (same : r.Agree s) :
    Reader.SameResult (replyBody lim lo hi r) (replyBody lim lo hi s) :=
  (replyBody_reads lim lo hi).1 r s same

/-- A success reads the whole window, which fits the display budget, and gives a valid map. -/
theorem replyBody_ok {lim : Limits} {lo hi : UInt8} {r s : Reader} {m : SymMap}
    (ok : replyBody lim lo hi r = .ok (m,s)) :
    r.Step (32 + m.wireSize) s ∧ s.pos = s.stop ∧ r.remaining ≤ lim.displayReply ∧
      m.Valid lo hi := by
  obtain ⟨n,step,⟨rfl,all,valid⟩,fits⟩ := (replyBody_reads lim lo hi).2 _ _ _ ok
  refine ⟨step,?_,fits,valid⟩
  have := step.remaining
  have := s.pos_le_stop
  simp only [Reader.remaining] at *
  omega

/-- A decoded buffer holds exactly one reply: 40 bytes and the records of the keys. -/
theorem decode_ok {lim : Limits} {lo hi : UInt8} {b : ByteArray} {m : SymMap}
    (ok : decode lim lo hi b = .ok m) :
    b.size = 40 + m.wireSize ∧ b.size ≤ lim.displayReply ∧ m.Valid lo hi := by
  have reads : Reads _ (fun l (m : SymMap) n =>
      (l = 40 + m.wireSize ∧ m.Valid lo hi) ∧ l ≤ lim.displayReply) :=
    bounded_reads (lim := lim) <| u8_reads.bind fun tag =>
      (check_reads (tag == 1) "expected X11 reply").bind fun _ => (skip_reads 3).bind fun _ =>
      u32_reads.bind fun words =>
      (left_reads (24 + 4 * words.toNat) "inconsistent reply size").bind fun _ =>
      (replyBody_reads lim lo hi).mono <| by
        rintro l m n ⟨⟨rfl,rfl,valid⟩,-⟩ a ⟨rfl,-⟩ b rfl c rfl d ⟨rfl,-⟩ e rfl
        exact ⟨by omega,valid⟩
  unfold decode at ok
  simp only [Functor.map,Except.map] at ok
  split at ok
  · contradiction
  rename_i v read
  cases ok
  obtain ⟨n,_,⟨size,valid⟩,fits⟩ := reads.2 _ _ _ read
  exact ⟨size,fits,valid⟩

end LeanGtk.X11.XkbMap
