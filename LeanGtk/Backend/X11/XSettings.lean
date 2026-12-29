import LeanGtk.Backend.X11.Wire.Types
import Std.Data.TreeMap.Lemmas

/-! # XSETTINGS property and preference snapshot (Plan.md §3.4, §4.9–10)

[Format](https://specifications.freedesktop.org/xsettings/latest/), §4.
The owner supplies the byte order independently of the X11 connection.
Consume a complete format-8 property before replacing the previous snapshot.
Retain opaque STRING8 values until a known setting requires UTF-8.
-/

namespace LeanGtk.X11.XSettings
open Bytes

/-- All three wire types. Color components retain their full 16-bit precision. -/
inductive Value where
  | integer (i : Int32)
  | string (data : ByteArray)
  | color (red green blue alpha : UInt16)
  deriving DecidableEq

/-- The per-name change serial may wrap independently of the property read. -/
structure Entry where
  changed : UInt32
  value : Value
  deriving DecidableEq

/-- All entries from one manager property, indexed by exact ASCII name. -/
structure Snapshot where
  serial : UInt32
  entries : Std.TreeMap String Entry

/-- Absent fields allow the desktop integration to apply a fallback. -/
structure Preferences where
  dark : Option Bool := none
  highContrast : Option Bool := none
  reduceMotion : Option Bool := none
  textScale : Option Rat := none
  deriving DecidableEq, Repr

/-- Words of ASCII letters, digits and underscores that start without a digit, between single slashes. -/
def nameOK (s : String) : Bool := Id.run do
  let mut first := true
  for c in s do
    if c == '/' then
      if first then return false
      first := true
    else
      if !(c.isAlpha || c == '_' || (!first && c.isDigit)) then return false
      first := false
  return !first

private def bad (pos : Nat) (reason : String) := Error.malformed "XSETTINGS" pos reason

/-- A 32-bit field in the manager's byte order. -/
def word (order : UInt8) : Decoder UInt32 :=
  if order == 0 then Reader.u32le else Reader.u32be

/-- A 16-bit field in the manager's byte order. -/
def half (order : UInt8) : Decoder UInt16 :=
  if order == 0 then Reader.u16le else Reader.u16be

/-- The value of a record by its tag, with the padding of a string. `start` is where the record began. -/
def payload (lim : Limits) (order tag : UInt8) (start : Nat) (r : Reader) :
    Result (Value × Reader) := do
  match tag with
  | 0 =>
    let (i,last) ← word order r
    return (.integer i.toInt32,last)
  | 1 =>
    let (size,next) ← word order r
    lim.check .paragraphBytes size.toNat
    let (data,next) ← next.bytesN size.toNat
    let (_,last) ← next.align 4
    return (.string data,last)
  | 2 =>
    let (red,a) ← half order r
    let (green,b) ← half order a
    let (blue,c) ← half order b
    let (alpha,last) ← half order c
    return (.color red green blue alpha,last)
  | _ => throw (bad start "unknown value type")

/-- One record whose name is not in the map yet. -/
def record (lim : Limits) (order : UInt8) (r : Reader) (entries : Std.TreeMap String Entry) :
    Result (String × Entry × Reader) := do
  let (tag,next) ← r.u8
  let (_,next) ← next.skip 1
  let (length,next) ← half order next
  lim.check .paragraphBytes length.toNat
  let (bytes,next) ← next.bytesN length.toNat
  let some name := String.fromUTF8? bytes | throw (bad (r.pos+4) "name encoding")
  if !nameOK name || entries.contains name then throw (bad (r.pos+4) "invalid or duplicate name")
  let (_,next) ← next.align 4
  let (changed,next) ← word order next
  let (value,after) ← payload lim order tag r.pos next
  return (name,⟨changed,value⟩,after)

/-- This many records, one after the other. -/
def records (lim : Limits) (order : UInt8) :
    Nat → Reader → Std.TreeMap String Entry → Result (Std.TreeMap String Entry × Reader)
  | 0,r,entries => .ok (entries,r)
  | n+1,r,entries =>
    match record lim order r entries with
    | .error e => .error e
    | .ok (name,value,next) => records lim order n next (entries.insert name value)

/-- Decode integer, string and color records with four-byte padding. Count,
aggregate wire length and individual strings are checked before allocation. -/
def decode (lim : Limits) (b : ByteArray) : Result Snapshot := do
  lim.check .displayReply b.size
  let (order,r) ← (Reader.ofBytes b "XSETTINGS").u8
  if order > 1 then throw (bad 0 "byte order")
  let (_,r) ← r.skip 3
  let (serial,r) ← word order r
  let (count,r) ← word order r
  lim.check .eventQueue count.toNat
  if count.toNat > r.remaining / 16 then throw (bad 8 "impossible record count")
  let (entries,r) ← records lim order count.toNat r ∅
  if !r.atEnd then throw (bad r.pos "trailing data")
  return ⟨serial,entries⟩

/-- The integer with this name, if there is one. -/
def integer (s : Snapshot) (name : String) : Result (Option Int) := do
  let some e := s.entries[name]? | return none
  let .integer n := e.value | throw (.protocol "XSETTINGS" ("expected integer " ++ name))
  return some n.toInt

/-- The scale of text. GNOME reports DPI in 1024ths. Avoid applying the window scale twice. -/
def textScale (s : Snapshot) : Result (Option Rat) := do
  let unscaled ← integer s "Gdk/UnscaledDPI"
  let chosen ← if unscaled.isSome then pure unscaled else integer s "Xft/DPI"
  let some dpi := chosen | return none
  if dpi == -1 then return none
  let window ← if unscaled.isSome then pure none else integer s "Gdk/WindowScalingFactor"
  let factor := window.getD 1
  if dpi ≤ 0 || factor ≤ 0 then throw (.protocol "XSETTINGS" "invalid DPI or scale")
  return some ((dpi : Rat) / (96 * 1024 * (factor : Rat)))

/-- GTK theme names are hints. Recognize the conventional dark/light suffixes
and HighContrast variants. Gtk/ColorScheme is a legacy palette. -/
def Snapshot.preferences (s : Snapshot) : Result Preferences := do
  let motion ← integer s "Gtk/EnableAnimations"
  if motion.any (fun v => v != 0 && v != 1) then throw (.protocol "XSETTINGS" "animation flag")
  let base : Preferences := {
    textScale := ← textScale s,reduceMotion := motion.map (· == 0)}
  let some e := s.entries["Net/ThemeName"]? | return base
  let .string b := e.value | throw (.protocol "XSETTINGS" "expected theme string")
  let some name := String.fromUTF8? b | throw (.protocol "XSETTINGS" "theme encoding")
  if name.contains '\x00' then throw (.protocol "XSETTINGS" "NUL in theme")
  let t := name.toLower
  let high := t == "highcontrast" || t == "highcontrastinverse" || t == "highcontrast-dark"
  let dark := if t.endsWith "-dark" || t == "highcontrastinverse" then some true
    else if t.endsWith "-light" || t == "highcontrast" || t == "adwaita" then some false else none
  return {base with dark,highContrast := if high then some true else none}

/-- A byte field with its announced length, byte budget and exact padding.
The padding itself is opaque. -/
def Padded (lim : Limits) (r : Reader) (n : Nat) (bytes : ByteArray) (s : Reader) : Prop :=
  bytes.size = n ∧ n ≤ lim.paragraphBytes ∧
  (∀ i (h : i < bytes.size), r.bytes[r.pos+i]? = some bytes[i]) ∧
  r.Step (n + Wire.pad4 n) s ∧ Wire.pad4 n < 4 ∧ s.pos % 4 = 0

/-- Tags select distinct formats. Only strings have a variable payload. -/
inductive ValueFields (lim : Limits) (order : UInt8) (r : Reader) :
    UInt8 → Value → Reader → Prop where
  | integer {i s} : word order r = .ok (i,s) → ValueFields lim order r 0 (.integer i.toInt32) s
  | string {n a bytes s} : word order r = .ok (n,a) → Padded lim a n.toNat bytes s →
    ValueFields lim order r 1 (.string bytes) s
  | color {red green blue alpha a b c s} :
    half order r = .ok (red,a) → half order a = .ok (green,b) →
    half order b = .ok (blue,c) → half order c = .ok (alpha,s) →
    ValueFields lim order r 2 (.color red green blue alpha) s

/-- The name, change serial and tagged payload of one aligned settings record. -/
def RecordFields (lim : Limits) (order : UInt8) (r : Reader) (name : String)
    (entry : Entry) (s : Reader) : Prop :=
  ∃ tag a b n c bytes d e, r.u8 = .ok (tag,a) ∧ a.skip 1 = .ok ((),b) ∧
    half order b = .ok (n,c) ∧ Padded lim c n.toNat bytes d ∧ String.fromUTF8? bytes = some name ∧
    nameOK name = true ∧ word order d = .ok (entry.changed,e) ∧
    ValueFields lim order e tag entry.value s

/-- Consecutive aligned records insert distinct names into the snapshot.
The zero-record case ends at the same cursor, with the same map. -/
inductive Rows (lim : Limits) (order : UInt8) :
    Nat → Reader → Std.TreeMap String Entry → Reader → Std.TreeMap String Entry → Prop where
  | nil {r acc} : Rows lim order 0 r acc r acc
  | cons {n r acc name entry a s entries} :
    RecordFields lim order r name entry a → acc.contains name = false →
    Rows lim order n a (acc.insert name entry) s entries →
    Rows lim order (n+1) r acc s entries

/-- One complete property, from its order byte through its final aligned record. -/
def Complete (lim : Limits) (b : ByteArray) (snap : Snapshot) : Prop :=
  let r := Reader.ofBytes b "XSETTINGS"
  b.size ≤ lim.displayReply ∧
  ∃ order a c d count e s, r.u8 = .ok (order,a) ∧ order ≤ 1 ∧ a.skip 3 = .ok ((),c) ∧
    word order c = .ok (snap.serial,d) ∧ word order d = .ok (count,e) ∧
    count.toNat = snap.entries.size ∧ count.toNat ≤ lim.eventQueue ∧
    12 + 16*count.toNat ≤ b.size ∧ Rows lim order count.toNat e ∅ s snap.entries ∧
    r.Step b.size s ∧ s.pos = s.stop

private theorem word_step {o : UInt8} {r s : Reader} {v : UInt32}
    (h : word o r = .ok (v,s)) : r.Step 4 s := by
  unfold word at h
  split at h
  · exact Reader.u32le_step h
  · exact Reader.u32be_step h

private theorem half_step {o : UInt8} {r s : Reader} {v : UInt16}
    (h : half o r = .ok (v,s)) : r.Step 2 s := by
  unfold half at h
  split at h
  · exact Reader.u16le_step h
  · exact Reader.u16be_step h

private theorem padded_ok {lim : Limits} {n : Nat} {r a s : Reader} {bytes : ByteArray}
    {u : Unit} (aligned : r.pos % 4 = 0) (bound : n ≤ lim.paragraphBytes)
    (read : r.bytesN n = .ok (bytes,a)) (pad : a.align 4 = .ok (u,s)) :
    Padded lim r n bytes s := by
  obtain ⟨len,data⟩ := Reader.bytesN_ok read
  obtain ⟨step,small,last⟩ := Reader.align_ok (by decide) pad
  have first := Reader.bytesN_step read
  have same : Reader.padTo a.pos 4 = Wire.pad4 n := by
    simp [Wire.pad4,Reader.padTo,first.pos,Nat.add_mod,aligned]
  rw [same] at step small
  refine ⟨len,bound,?_,Wire.chain first step,small,last⟩
  intro i hi
  rw [data i hi,getElem?_pos]

private theorem payload_ok {lim : Limits} {o tag : UInt8} {start : Nat} {r s : Reader} {v : Value}
    (aligned : r.pos % 4 = 0) (ok : payload lim o tag start r = .ok (v,s)) :
    ValueFields lim o r tag v s ∧ s.pos % 4 = 0 ∧ ∃ k, r.Step k s := by
  unfold payload at ok
  split at ok
  · simp only [bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · contradiction
    rename_i pair read
    cases ok
    have step := word_step read
    exact ⟨.integer read,by have := step.pos; omega,_,step⟩
  · simp only [bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · contradiction
    rename_i pair size
    split at ok
    · contradiction
    rename_i u bound
    cases u
    split at ok
    · contradiction
    rename_i data read
    split at ok
    · contradiction
    rename_i last pad
    cases ok
    have first := word_step size
    have field := padded_ok (by have := first.pos; omega)
      ((Limits.check_eq_ok_iff ..).mp bound) read pad
    exact ⟨.string size field,field.2.2.2.2.2,_,Wire.chain first field.2.2.2.1⟩
  · simp only [bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · contradiction
    rename_i a red
    split at ok
    · contradiction
    rename_i b green
    split at ok
    · contradiction
    rename_i c blue
    split at ok
    · contradiction
    rename_i d alpha
    cases ok
    have step := Wire.chain (Wire.chain (half_step red) (half_step green))
      (Wire.chain (half_step blue) (half_step alpha))
    exact ⟨.color red green blue alpha,by have := step.pos; omega,_,step⟩
  · contradiction

private theorem record_ok {lim : Limits} {o : UInt8} {r s : Reader}
    {entries : Std.TreeMap String Entry} {name : String} {entry : Entry}
    (aligned : r.pos % 4 = 0) (ok : record lim o r entries = .ok (name,entry,s)) :
    RecordFields lim o r name entry s ∧ entries.contains name = false ∧
      s.pos % 4 = 0 ∧ ∃ k, r.Step k s := by
  simp only [record,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  rename_i tag htag
  split at ok
  · contradiction
  rename_i unused skip
  split at ok
  · contradiction
  rename_i len size
  split at ok
  · contradiction
  rename_i u bound
  cases u
  split at ok
  · contradiction
  rename_i data read
  split at ok
  · rename_i key utf
    split at ok
    · contradiction
    rename_i valid
    simp only [Bool.or_eq_true,Bool.not_eq_true',not_or,Bool.not_eq_false] at valid
    split at ok
    · contradiction
    rename_i padding pad
    split at ok
    · contradiction
    rename_i serial changed
    split at ok
    · contradiction
    rename_i value parsed
    cases ok
    have first := Wire.chain (Wire.chain (Reader.u8_step htag) (Reader.skip_step skip))
      (half_step size)
    have bytes := padded_ok (by have := first.pos; omega)
      ((Limits.check_eq_ok_iff ..).mp bound) read pad
    have stamp := word_step changed
    have a := bytes.2.2.2.2.2
    obtain ⟨fields,last,k,step⟩ := payload_ok (by have := stamp.pos; omega) parsed
    exact ⟨⟨_,_,_,_,_,_,_,_,htag,skip,size,bytes,utf,valid.1,changed,fields⟩,
      (by simpa only [Bool.not_eq_true] using valid.2),last,_,Wire.chain (Wire.chain first bytes.2.2.2.1) (Wire.chain stamp step)⟩
  · contradiction

private theorem records_ok {lim : Limits} {o : UInt8} {n : Nat} {r s : Reader}
    {acc out : Std.TreeMap String Entry} (aligned : r.pos % 4 = 0)
    (ok : records lim o n r acc = .ok (out,s)) :
    Rows lim o n r acc s out ∧ out.size = acc.size + n ∧ ∃ k, r.Step k s := by
  induction n generalizing acc r with
  | zero =>
    cases ok
    exact ⟨.nil,rfl,0,⟨rfl,rfl,rfl,rfl⟩⟩
  | succ n ih =>
    rw [records] at ok
    split at ok
    · contradiction
    rename_i name entry next read
    obtain ⟨fields,fresh,last,_,step⟩ := record_ok aligned read
    obtain ⟨rows,len,_,rest⟩ := ih last ok
    rw [Std.TreeMap.size_insert,fresh] at len
    exact ⟨.cons fields fresh rows,by simp only [Bool.false_eq_true,↓reduceIte] at len; omega,
      _,Wire.chain step rest⟩

/-- Successful decoding accounts for the entire property, its header, entries
and nested string fields. No trailing bytes can survive a successful decode. -/
theorem decode_complete {lim : Limits} {b : ByteArray} {snap : Snapshot}
    (ok : decode lim b = .ok snap) : Complete lim b snap := by
  simp only [decode,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  rename_i u display
  cases u
  split at ok
  · contradiction
  rename_i order ho
  split at ok
  · contradiction
  rename_i valid
  split at ok
  · contradiction
  rename_i unused skip
  split at ok
  · contradiction
  rename_i serial hs
  split at ok
  · contradiction
  rename_i count hc
  split at ok
  · contradiction
  rename_i u budget
  cases u
  split at ok
  · contradiction
  rename_i fits
  split at ok
  · contradiction
  rename_i result read
  split at ok
  · contradiction
  rename_i done
  cases ok
  have header := Wire.chain (Wire.chain (Reader.u8_step ho) (Reader.skip_step skip))
    (Wire.chain (word_step hs) (word_step hc))
  have at12 : count.2.pos = 12 := header.pos
  obtain ⟨rows,len,k,step⟩ := records_ok (by rw [at12]) read
  have all := Wire.chain header step
  have endPos : result.2.pos = result.2.stop := by
    simp [Reader.atEnd] at done
    exact Nat.le_antisymm result.2.pos_le_stop done
  have stop : count.2.stop = b.size := header.stop
  have countOk : 12 + 16*count.1.toNat ≤ b.size := by
    have := count.2.pos_le_stop
    simp only [Reader.remaining,at12,stop] at fits
    omega
  have consumed : 1 + 3 + (4 + 4) + k = b.size := by
    have top : result.2.stop = b.size := all.stop
    have pos : result.2.pos = 1 + 3 + (4 + 4) + k := by simpa [Reader.ofBytes] using all.pos
    omega
  change result.1.size = 0 + count.1.toNat at len
  rw [Nat.zero_add] at len
  rw [consumed] at all
  exact ⟨(Limits.check_eq_ok_iff ..).mp display,order.1,_,_,_,_,_,_,ho,UInt8.not_lt.mp valid,skip,hs,hc,
    len.symm,(Limits.check_eq_ok_iff ..).mp budget,countOk,rows,all,endPos⟩

end LeanGtk.X11.XSettings
