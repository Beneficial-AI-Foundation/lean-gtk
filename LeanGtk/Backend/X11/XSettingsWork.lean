import LeanGtk.Backend.X11.XSettings
import LeanGtk.Backend.Wayland.XkbKeymap
import LeanGtk.Core.TreeWork

/-! # Work of the XSETTINGS reader (Plan.md §4.7, §4.10 B-1, review/PLAN.md §8a; docs/readers-x11.md)

The reader of `XSettings` with charges in it. One unit is one byte or character that is looked at or copied, one
field of fixed width, or one check. A search in the map or an insertion is charged, for each level of the tree, the
bytes of the new name and one more: `TreeWork` proves that one operation visits no more nodes, and a comparison of two
names stops at the end of the shorter one. The library compares for `<` and then for equality: one unit stands for both
looks at a byte. -/

namespace LeanGtk.X11.XSettings
open Bytes
open LeanGtk.Wayland (Count)
open LeanGtk.Wayland.Count (tick lump)

/-- One operation on the map with a name of this many bytes. -/
def lookupPrice (entries : Std.TreeMap String Entry) (length : Nat) : Nat :=
  TreeWork.price entries * (length + 1)

/-- `payload` with charges. -/
def payloadW (lim : Limits) (order tag : UInt8) (start : Nat) (r : Reader) : Count (Value × Reader) := do
  tick 1
  match tag with
  | 0 =>
    let (i,last) ← lump 1 (word order r)
    return (.integer i.toInt32,last)
  | 1 =>
    let (size,next) ← lump 1 (word order r)
    lump 1 (lim.check .paragraphBytes size.toNat)
    let (data,next) ← lump 1 (next.bytesN size.toNat)
    tick size.toNat
    let (_,last) ← lump 1 (next.align 4)
    return (.string data,last)
  | 2 =>
    let (red,a) ← lump 1 (half order r)
    let (green,b) ← lump 1 (half order a)
    let (blue,c) ← lump 1 (half order b)
    let (alpha,last) ← lump 1 (half order c)
    return (.color red green blue alpha,last)
  | _ => throw (.malformed "XSETTINGS" start "unknown value type")

/-- `record` with charges: the copy of the name, its decoding, its form, and one search in the map. -/
def recordW (lim : Limits) (order : UInt8) (r : Reader) (entries : Std.TreeMap String Entry) :
    Count (String × Entry × Reader) := do
  let (tag,next) ← lump 1 r.u8
  let (_,next) ← lump 1 (next.skip 1)
  let (length,next) ← lump 1 (half order next)
  lump 1 (lim.check .paragraphBytes length.toNat)
  let (bytes,next) ← lump 1 (next.bytesN length.toNat)
  tick (3*length.toNat + lookupPrice entries length.toNat)
  let some name := String.fromUTF8? bytes | throw (.malformed "XSETTINGS" (r.pos+4) "name encoding")
  if !nameOK name || entries.contains name then
    throw (.malformed "XSETTINGS" (r.pos+4) "invalid or duplicate name")
  let (_,next) ← lump 1 (next.align 4)
  let (changed,next) ← lump 1 (word order next)
  let (value,after) ← payloadW lim order tag r.pos next
  return (name,⟨changed,value⟩,after)

/-- `records` with charges: each record, and its insertion. -/
def recordsW (lim : Limits) (order : UInt8) :
    Nat → Reader → Std.TreeMap String Entry → Count (Std.TreeMap String Entry × Reader)
  | 0,r,entries => pure (entries,r)
  | n+1,r,entries => do
    let (name,value,next) ← recordW lim order r entries
    tick (1 + lookupPrice entries name.utf8ByteSize)
    recordsW lim order n next (entries.insert name value)

/-- `decode` with charges. -/
def decodeW (lim : Limits) (b : ByteArray) : Count Snapshot := do
  lump 1 (lim.check .displayReply b.size)
  let (order,r) ← lump 1 (Reader.ofBytes b "XSETTINGS").u8
  tick 1
  if order > 1 then throw (.malformed "XSETTINGS" 0 "byte order")
  let (_,r) ← lump 1 (r.skip 3)
  let (serial,r) ← lump 1 (word order r)
  let (count,r) ← lump 1 (word order r)
  lump 1 (lim.check .eventQueue count.toNat)
  tick 1
  if count.toNat > r.remaining / 16 then throw (.malformed "XSETTINGS" 8 "impossible record count")
  let (entries,r) ← recordsW lim order count.toNat r ∅
  tick 1
  if !r.atEnd then throw (.malformed "XSETTINGS" r.pos "trailing data")
  return ⟨serial,entries⟩

/-- `integer` with charges: a search with one of the fixed names, of which none is longer than 23 bytes. -/
def integerW (s : Snapshot) (name : String) : Count (Option Int) := do
  tick (1 + 24*TreeWork.price s.entries)
  lump 0 (integer s name)

/-- `textScale` with charges. -/
def textScaleW (s : Snapshot) : Count (Option Rat) := do
  let unscaled ← integerW s "Gdk/UnscaledDPI"
  let chosen ← if unscaled.isSome then pure unscaled else integerW s "Xft/DPI"
  let some dpi := chosen | return none
  if dpi == -1 then return none
  let window ← if unscaled.isSome then pure none else integerW s "Gdk/WindowScalingFactor"
  let factor := window.getD 1
  tick 1
  if dpi ≤ 0 || factor ≤ 0 then throw (.protocol "XSETTINGS" "invalid DPI or scale")
  return some ((dpi : Rat) / (96 * 1024 * (factor : Rat)))

/-- `Snapshot.preferences` with charges. The name of the theme is decoded, searched for NUL, copied in small letters
and compared with six literals of at most 19 bytes. -/
def Snapshot.preferencesW (s : Snapshot) : Count Preferences := do
  let motion ← integerW s "Gtk/EnableAnimations"
  tick 1
  if motion.any (fun v => v != 0 && v != 1) then throw (.protocol "XSETTINGS" "animation flag")
  let base : Preferences := {
    textScale := ← textScaleW s,reduceMotion := motion.map (· == 0)}
  tick (1 + 24*TreeWork.price s.entries)
  let some e := s.entries["Net/ThemeName"]? | return base
  let .string b := e.value | throw (.protocol "XSETTINGS" "expected theme string")
  tick (3*b.size + 120)
  let some name := String.fromUTF8? b | throw (.protocol "XSETTINGS" "theme encoding")
  if name.contains '\x00' then throw (.protocol "XSETTINGS" "NUL in theme")
  let t := name.toLower
  let high := t == "highcontrast" || t == "highcontrastinverse" || t == "highcontrast-dark"
  let dark := if t.endsWith "-dark" || t == "highcontrastinverse" then some true
    else if t.endsWith "-light" || t == "highcontrast" || t == "adwaita" then some false else none
  return {base with dark,highContrast := if high then some true else none}

/-! ### The same results -/

/-- The counted `payload` gives what `payload` gives. -/
theorem payloadW_result (lim : Limits) (order tag : UInt8) (start : Nat) (r : Reader) :
    (payloadW lim order tag start r).result = payload lim order tag start r := by
  unfold payloadW payload
  refine Count.twin_tick ?_
  split
  · exact Count.twin_bind rfl fun _ => rfl
  · exact Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ =>
      Count.twin_tick (Count.twin_bind rfl fun _ => rfl)
  · exact Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ =>
      Count.twin_bind rfl fun _ => rfl
  · rename_i zero one two
    split
    · exact (zero rfl).elim
    · exact (one rfl).elim
    · exact (two rfl).elim
    · rfl

/-- The counted `record` gives what `record` gives. -/
theorem recordW_result (lim : Limits) (order : UInt8) (r : Reader) (entries : Std.TreeMap String Entry) :
    (recordW lim order r entries).result = record lim order r entries := by
  unfold recordW record
  refine Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ =>
    Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => Count.twin_tick ?_
  rename_i got
  obtain ⟨bytes,next⟩ := got
  dsimp only
  cases String.fromUTF8? bytes with
  | none => rfl
  | some name =>
    dsimp only
    split
    · rfl
    · exact Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => Count.twin_bind (payloadW_result ..) fun _ => rfl

/-- The counted `records` gives what `records` gives. -/
theorem recordsW_result (lim : Limits) (order : UInt8) (n : Nat) (r : Reader)
    (entries : Std.TreeMap String Entry) : (recordsW lim order n r entries).result = records lim order n r entries := by
  induction n generalizing r entries with
  | zero => rfl
  | succ n ih =>
    unfold recordsW records
    rw [Count.result_bind,recordW_result]
    cases record lim order r entries with
    | error => rfl
    | ok x => exact ih ..

/-- The counted `decode` gives what `decode` gives. -/
theorem decodeW_result (lim : Limits) (b : ByteArray) : (decodeW lim b).result = decode lim b := by
  unfold decodeW decode
  refine Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => Count.twin_tick <|
    Count.twin_ite (fun _ => rfl) fun _ => Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ =>
    Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => Count.twin_tick <|
    Count.twin_ite (fun _ => rfl) fun _ => Count.twin_bind (recordsW_result ..) fun _ => Count.twin_tick <|
    Count.twin_ite (fun _ => rfl) fun _ => rfl

/-- The counted `integer` gives what `integer` gives. -/
theorem integerW_result (s : Snapshot) (name : String) : (integerW s name).result = integer s name :=
  Count.twin_tick rfl

/-- The counted `textScale` gives what `textScale` gives. -/
theorem textScaleW_result (s : Snapshot) : (textScaleW s).result = textScale s := by
  unfold textScaleW textScale
  refine Count.twin_bind (integerW_result ..) fun unscaled => ?_
  cases unscaled with
  | some dpi =>
    simp only [Option.isSome_some,↓reduceIte,pure_bind]
    exact Count.twin_ite (fun _ => rfl) fun _ => Count.twin_tick (Count.twin_ite (fun _ => rfl) fun _ => rfl)
  | none =>
    refine Count.twin_bind (integerW_result ..) fun chosen => ?_
    cases chosen with
    | none => rfl
    | some dpi =>
      exact Count.twin_ite (fun _ => rfl) fun _ => Count.twin_bind (integerW_result ..) fun _ =>
        Count.twin_tick (Count.twin_ite (fun _ => rfl) fun _ => rfl)

/-- The counted `Snapshot.preferences` gives what `Snapshot.preferences` gives. -/
theorem Snapshot.preferencesW_result (s : Snapshot) : s.preferencesW.result = s.preferences := by
  unfold Snapshot.preferencesW Snapshot.preferences
  refine Count.twin_bind (integerW_result ..) fun motion => Count.twin_tick <|
    Count.twin_ite (fun _ => rfl) fun _ => Count.twin_bind (textScaleW_result ..) fun _ => Count.twin_tick ?_
  cases s.entries["Net/ThemeName"]? with
  | none => rfl
  | some e =>
    obtain ⟨changed,value⟩ := e
    cases value with
    | integer | color => rfl
    | string b =>
      refine Count.twin_tick ?_
      cases text : String.fromUTF8? b with
      | none => simp only [text]; rfl
      | some name => simp only [text]; exact Count.twin_ite (fun _ => rfl) fun _ => rfl

/-! ### Bounds, for success and for failure -/

section Pays
open LeanGtk.Wayland.Count (Pays)

/-- One charged step whose result the rest of the budget is told about. -/
private theorem next {α β : Type} {x : Result α} {f : α → Count β} {n : Nat} {good : β → Prop} {left : β → Nat}
    (fits : 1 ≤ n) (k : ∀ a, x = .ok a → Pays (f a) (n-1) good left) : Pays (lump 1 x >>= f) n good left :=
  Pays.bind (good := fun a => x = .ok a) (left := fun _ => n-1) (Pays.lump fits fun _ ok => ⟨ok,by omega⟩)
    fun a _ ok => k a ok

private theorem word_rest {o : UInt8} {r : Reader} {x : UInt32 × Reader} (h : word o r = .ok x) :
    r.remaining = x.2.remaining + 4 := by
  have step : r.Step 4 x.2 := by
    unfold word at h
    split at h
    · exact Reader.u32le_step h
    · exact Reader.u32be_step h
  have := step.remaining; omega

private theorem half_rest {o : UInt8} {r : Reader} {x : UInt16 × Reader} (h : half o r = .ok x) :
    r.remaining = x.2.remaining + 2 := by
  have step : r.Step 2 x.2 := by
    unfold half at h
    split at h
    · exact Reader.u16le_step h
    · exact Reader.u16be_step h
  have := step.remaining; omega

private theorem bytes_rest {n : Nat} {r : Reader} {x : ByteArray × Reader} (h : r.bytesN n = .ok x) :
    r.remaining = x.2.remaining + n ∧ x.1.size = n := by
  have := (Reader.bytesN_step h).remaining
  exact ⟨by omega,(Reader.bytesN_ok h).1⟩

private theorem align_rest {r : Reader} {x : Unit × Reader} (h : r.align 4 = .ok x) :
    x.2.remaining ≤ r.remaining := by
  have := (Reader.align_ok (by decide) h).1.remaining; omega

private theorem name_size {bytes : ByteArray} {name : String} (h : String.fromUTF8? bytes = some name) :
    name.utf8ByteSize = bytes.size := by
  unfold String.fromUTF8? at h
  split at h
  · cases h; rfl
  · contradiction

/-- A value costs at most 6 and its bytes. -/
private theorem payloadW_pays (lim : Limits) (order tag : UInt8) (start : Nat) (r : Reader) :
    Pays (payloadW lim order tag start r) (r.remaining + 6) (fun x => x.2.remaining ≤ r.remaining)
      (fun x => x.2.remaining + 2) := by
  unfold payloadW
  refine Pays.tick (by omega) ?_
  split
  · refine next (by omega) fun x read => ?_
    have := word_rest read
    exact Pays.pure (by dsimp only; omega) (by dsimp only; omega)
  · refine next (by omega) fun x read => next (by omega) fun _ _ => next (by omega) fun y copy => ?_
    have a := word_rest read
    have b := (bytes_rest copy).1
    refine Pays.tick (by omega) (next (by omega) fun z pad => ?_)
    have := align_rest pad
    exact Pays.pure (by dsimp only; omega) (by dsimp only; omega)
  · refine next (by omega) fun x a => next (by omega) fun y b => next (by omega) fun z c =>
      next (by omega) fun w d => ?_
    have := half_rest a; have := half_rest b; have := half_rest c; have := half_rest d
    exact Pays.pure (by dsimp only; omega) (by dsimp only; omega)
  · exact Pays.throw

/-- The charge for one byte of the property when no operation on the map visits more than `m` nodes. -/
def byteCharge (m : Nat) : Nat := 2*m + 4

private theorem scale {a b k : Nat} (h : a ≤ b) (one : 1 ≤ k) : a*k + b ≤ b*k + a := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have : d*1 ≤ d*k := Nat.mul_le_mul_left _ one
  rw [Nat.add_mul]; omega

private theorem recordW_pays {lim : Limits} {order : UInt8} {r : Reader} {entries : Std.TreeMap String Entry}
    {m : Nat} (cap : TreeWork.price entries ≤ m) :
    Pays (recordW lim order r entries) (r.remaining*byteCharge m + 8) (fun _ => True)
      (fun x => x.2.2.remaining*byteCharge m + 9 + lookupPrice entries x.1.utf8ByteSize) := by
  unfold recordW
  have one : 1 ≤ byteCharge m := by unfold byteCharge; omega
  refine next (by omega) fun a tag => next (by omega) fun b skip => next (by omega) fun c length =>
    next (by omega) fun _ _ => next (by omega) fun d copy => ?_
  have h₁ := (Reader.u8_step tag).remaining
  have h₂ := (Reader.skip_step skip).remaining
  have h₃ := half_rest length
  obtain ⟨h₄,size⟩ := bytes_rest copy
  have all : r.remaining = d.2.remaining + 4 + c.1.toNat := by omega
  have price : lookupPrice entries c.1.toNat ≤ c.1.toNat*m + m := by
    unfold lookupPrice
    refine Nat.le_trans (Nat.mul_le_mul_right _ cap) ?_
    rw [Nat.mul_comm,Nat.add_mul,Nat.one_mul]; exact Nat.le_refl _
  have budget : r.remaining*byteCharge m =
      d.2.remaining*byteCharge m + (8*m + 16) + (2*(c.1.toNat*m) + 4*c.1.toNat) := by
    rw [all,Nat.add_mul,Nat.add_mul]
    unfold byteCharge
    have : c.1.toNat*(2*m + 4) = 2*(c.1.toNat*m) + 4*c.1.toNat := by
      rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm _ 4]
    omega
  refine Pays.tick (by omega) ?_
  split
  · rename_i name utf
    have same : name.utf8ByteSize = c.1.toNat := (name_size utf).trans size
    refine Pays.ite (fun _ => Pays.throw) fun _ => ?_
    refine next (by omega) fun e pad => next (by omega) fun f changed => ?_
    have h₅ := align_rest pad
    have h₆ := word_rest changed
    have less := scale (show f.2.remaining ≤ d.2.remaining by omega) one
    have room : f.2.remaining*byteCharge m + 4*byteCharge m ≤ d.2.remaining*byteCharge m := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have four : 4*byteCharge m = 8*m + 16 := by unfold byteCharge; omega
    refine Pays.bind (good := fun x => x.2.remaining ≤ f.2.remaining)
      (left := fun x => x.2.remaining*byteCharge m + 9 + lookupPrice entries c.1.toNat)
      (Pays.mono (payloadW_pays ..) ?_ fun x small => ⟨small,?_⟩) fun x _ small => Pays.pure trivial ?_
    · have := scale (Nat.zero_le f.2.remaining) one
      omega
    · have := scale small one
      omega
    · dsimp only; rw [same]; exact Nat.le_refl _
  · exact Pays.throw

private theorem recordsW_pays {lim : Limits} {order : UInt8} {m : Nat} (n : Nat) (r : Reader)
    (entries : Std.TreeMap String Entry) (cap : TreeWork.levels (entries.size + n) ≤ m) :
    Pays (recordsW lim order n r entries) (r.remaining*byteCharge m + 8) (fun _ => True) (fun _ => 0) := by
  induction n generalizing r entries with
  | zero => exact Pays.pure trivial (Nat.zero_le _)
  | succ n ih =>
    unfold recordsW
    have price : TreeWork.price entries ≤ m :=
      Nat.le_trans (TreeWork.price_le _) (Nat.le_trans (TreeWork.levels_mono (by omega)) cap)
    refine Pays.bind (recordW_pays price) fun x _ _ => Pays.tick (by omega) ?_
    refine Pays.mono (ih x.2.2 (entries.insert x.1 x.2.1) ?_) (by omega) fun _ _ => ⟨trivial,by omega⟩
    refine Nat.le_trans (TreeWork.levels_mono ?_) cap
    show (entries.insert x.1 x.2.1).size + n ≤ entries.size + (n + 1)
    have := Std.TreeMap.size_insert_le (t := entries) (k := x.1) (v := x.2.1)
    omega

/-- The number of entries that a property of this size can have: 16 bytes each, and at most `eventQueue`. -/
def entryCap (lim : Limits) (size : Nat) : Nat := min lim.eventQueue (size/16)

/-- The whole decoder: a fixed charge for each byte, which grows with the logarithm of the number of entries. -/
theorem decodeW_cost (lim : Limits) (b : ByteArray) :
    (decodeW lim b).cost ≤ b.size*byteCharge (TreeWork.levels (entryCap lim b.size)) + 18 ∧
    (b.size > lim.displayReply → (decodeW lim b).cost = 1) := by
  constructor
  · suffices Pays (decodeW lim b) (b.size*byteCharge (TreeWork.levels (entryCap lim b.size)) + 18)
      (fun _ => True) (fun _ => 0) from this.1
    unfold decodeW
    refine next (by omega) fun _ _ => next (by omega) fun x order => Pays.tick (by omega) <|
      Pays.ite (fun _ => Pays.throw) fun _ => next (by omega) fun y skip => next (by omega) fun z serial =>
      next (by omega) fun w count => next (by omega) fun _ queue => Pays.tick (by omega) <|
      Pays.ite (fun _ => Pays.throw) fun fits => ?_
    have h₁ := (Reader.u8_step order).remaining
    have h₂ := (Reader.skip_step skip).remaining
    have h₃ := word_rest serial
    have h₄ := word_rest count
    have start : (Reader.ofBytes b "XSETTINGS").remaining = b.size := rfl
    have few := (Limits.check_eq_ok_iff ..).mp queue
    have cap : TreeWork.levels ((∅ : Std.TreeMap String Entry).size + w.1.toNat) ≤
        TreeWork.levels (entryCap lim b.size) := by
      refine TreeWork.levels_mono ?_
      have : (∅ : Std.TreeMap String Entry).size = 0 := rfl
      have few : w.1.toNat ≤ lim.eventQueue := few
      unfold entryCap
      omega
    have less := Nat.mul_le_mul_right (byteCharge (TreeWork.levels (entryCap lim b.size)))
      (show w.2.remaining ≤ b.size by omega)
    refine Pays.bind (good := fun _ => True) (left := fun _ => 1)
      (Pays.mono (recordsW_pays _ _ _ cap) (by omega) fun _ _ => ⟨trivial,by omega⟩) fun _ _ _ => ?_
    exact Pays.tick (Nat.le_refl _) (Pays.ite (fun _ => Pays.throw) fun _ => Pays.pure trivial (Nat.le_refl _))
  · intro large
    unfold decodeW
    rw [Count.cost_bind,Count.result_lump]
    cases ok : lim.check .displayReply b.size with
    | error => rfl
    | ok =>
      have : b.size ≤ lim.displayReply := (Limits.check_eq_ok_iff ..).mp ok
      omega

/-- The bytes of the name of the theme. -/
def Snapshot.themeBytes (s : Snapshot) : Nat := match s.entries["Net/ThemeName"]? with
  | some ⟨_,.string b⟩ => b.size
  | _ => 0

/-- Reading the preferences: five searches, and three passes over the name of the theme. -/
theorem Snapshot.preferencesW_cost (s : Snapshot) :
    s.preferencesW.cost ≤ 120*TreeWork.levels s.entries.size + 3*s.themeBytes + 130 := by
  have price := TreeWork.price_le s.entries
  have one (name : String) : (integerW s name).cost = 1 + 24*TreeWork.price s.entries := by
    unfold integerW
    rw [Count.cost_bind]
    rfl
  have search {n : Nat} (name : String) (fits : 1 + 24*TreeWork.price s.entries ≤ n) :
      Pays (integerW s name) n (fun _ => True) (fun _ => n - (1 + 24*TreeWork.price s.entries)) :=
    ⟨by rw [one]; exact fits,fun _ _ => ⟨trivial,by rw [one]; dsimp only; omega⟩⟩
  have scale {n : Nat} (fits : 4 + 72*TreeWork.price s.entries ≤ n) :
      Pays (textScaleW s) n (fun _ => True) (fun _ => n - (4 + 72*TreeWork.price s.entries)) := by
    unfold textScaleW
    refine Pays.bind (search _ (by omega)) fun unscaled _ _ => ?_
    cases unscaled with
    | some dpi =>
      simp only [Option.isSome_some,↓reduceIte,pure_bind]
      refine Pays.ite (fun _ => Pays.pure trivial (by omega)) fun _ => Pays.tick (by omega) ?_
      exact Pays.ite (fun _ => Pays.throw) fun _ => Pays.pure trivial (by omega)
    | none =>
      refine Pays.bind (search _ (by omega)) fun chosen _ _ => ?_
      cases chosen with
      | none => exact Pays.pure trivial (by omega)
      | some dpi =>
        refine Pays.ite (fun _ => Pays.pure trivial (by omega)) fun _ => ?_
        refine Pays.bind (search _ (by omega)) fun window _ _ => Pays.tick (by omega) ?_
        exact Pays.ite (fun _ => Pays.throw) fun _ => Pays.pure trivial (by omega)
  suffices Pays s.preferencesW (120*TreeWork.price s.entries + 3*s.themeBytes + 130) (fun _ => True) (fun _ => 0) by
    have := this.1
    omega
  unfold Snapshot.preferencesW
  refine Pays.bind (search _ (by omega)) fun motion _ _ => Pays.tick (by omega) <|
    Pays.ite (fun _ => Pays.throw) fun _ => Pays.bind (scale (by omega)) fun _ _ _ =>
    Pays.tick (by omega) ?_
  split
  · rename_i e found
    obtain ⟨changed,value⟩ := e
    cases value with
    | integer | color => exact Pays.throw
    | string b =>
      have size : s.themeBytes = b.size := by unfold Snapshot.themeBytes; rw [found]
      dsimp only
      refine Pays.tick (by omega) ?_
      split
      · exact Pays.ite (fun _ => Pays.throw) fun _ => Pays.pure trivial (Nat.zero_le _)
      · exact Pays.throw
  · exact Pays.pure trivial (Nat.zero_le _)

end Pays

private theorem rows_strings {lim : Limits} {order : UInt8} {n : Nat} {r s : Reader}
    {acc out : Std.TreeMap String Entry} (rows : Rows lim order n r acc s out)
    (held : ∀ (name : String) (changed : UInt32) (b : ByteArray), acc[name]? = some ⟨changed,.string b⟩ → b.size ≤ lim.paragraphBytes) :
    ∀ (name : String) (changed : UInt32) (b : ByteArray), out[name]? = some ⟨changed,.string b⟩ → b.size ≤ lim.paragraphBytes := by
  induction rows with
  | nil => exact held
  | cons fields fresh rest ih =>
    refine ih fun name changed b found => ?_
    rw [Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,value⟩ := fields
      cases value with
      | string _ padded => exact padded.1 ▸ padded.2.1
    · exact held _ _ _ found

/-- A decoded property has few entries, and short strings. -/
theorem decode_small {lim : Limits} {b : ByteArray} {snap : Snapshot} (ok : decode lim b = .ok snap) :
    snap.entries.size ≤ entryCap lim b.size ∧ snap.themeBytes ≤ lim.paragraphBytes := by
  obtain ⟨_,_,_,_,_,count,_,_,_,_,_,_,_,same,few,bytes,rows,_⟩ := decode_complete ok
  constructor
  · unfold entryCap; omega
  · unfold Snapshot.themeBytes
    split
    · rename_i found
      exact rows_strings rows (fun _ _ _ none_ => by simp at none_) _ _ _ found
    · exact Nat.zero_le _

end LeanGtk.X11.XSettings
