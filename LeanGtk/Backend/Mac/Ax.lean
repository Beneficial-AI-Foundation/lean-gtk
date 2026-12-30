import LeanGtk.App.Runtime
import LeanGtk.A11y.Actions
import LeanGtk.Backend.Mac.Framing
import LeanGtk.Core.Bytes.Reader
import LeanGtk.Core.Bytes.Writer

/-! # AppKit accessibility publications (Plan.md §3.4, §4.9 X-1–4, X-6, X-8, §4.10 B-9)

The worker publishes only installed frames. The main thread can answer
queries from immutable bytes without re-entering Lean. Retain each action's
original revision and handle. Dispatch with Snapshot.receive after draining
continuations, before accepting another input. Keep the snapshot chain for
the host lifetime, clear on teardown and stop dispatch on publication failure.

No model key, callback, secret initializer, pointer or activation is sent.
The advertised subset is the installed A11y policy with one restriction.
A secure field provides focus and its masked public value only.
-/
namespace LeanGtk.Mac.Ax
open Bytes A11y

variable {σ μ : Type} {lim : Limits}

private def bad (detail : String) := Error.protocol "AppKit AX" detail

/-- A size against the limit of the program and that of the project. -/
def check (limits : Limits) (kind : LimitKind) (n : Nat) : Result Unit := do
  limits.check kind n
  Limits.default.check kind n

/-- The text of a value: within the limit for a paragraph, and without NUL. -/
def text (limits : Limits) (s : String) : Result Unit := do
  check limits .paragraphBytes s.utf8ByteSize
  if s.contains '\x00' then throw (bad "embedded NUL")

private def word (w : Writer) (v : UInt64) : Writer :=
  (w.u32le v.toUInt32).u32le (v >>> 32).toUInt32

/-- A number of eight bytes, low word first. -/
def readWord (r : Reader) : Result (UInt64 × Reader) := do
  let (lo,r) ← r.u32le
  let (hi,r) ← r.u32le
  return (lo.toUInt64 ||| (hi.toUInt64 <<< 32),r)

private def string (w : Writer) (s : String) :=
  (w.u32le s.utf8ByteSize.toUInt32).append s.toUTF8

-- Every coordinate is signed 26.6 in top-left, window-relative points.
private def coord (x : Len) : Result Int32 := do
  if x.units < -2147483648 || x.units > 2147483647 then throw (bad "coordinate overflow")
  return Int32.ofInt x.units

private def rect (w : Writer) (r : Rect) : Result Writer := do
  let w := (w.i32le (← coord r.x0)).i32le (← coord r.y0)
  return (w.i32le (← coord r.x1)).i32le (← coord r.y1)

/-- Stable role numbers, independent of Lean constructor order. -/
def roleCode : Role → UInt32
  | .group => 1 | .staticText => 2 | .image => 3 | .button => 4 | .link => 5
  | .textField => 6 | .secureField => 7 | .checkBox => 8 | .radioButton => 9
  | .switch => 10 | .slider => 11 | .progressBar => 12 | .separator => 13
  | .scrollView => 14 | .list => 15 | .listItem => 16 | .disclosure => 17
  | .tab => 18 | .tabGroup => 19 | .menu => 20 | .menuItem => 21 | .comboBox => 22
  | .spinButton => 23 | .toolbar => 24 | .heading => 25 | .window => 26

/-- Each action uses one bit both in the advertised mask and in requests. -/
def actionBit : ActionKind → UInt32
  | .activate => 1 | .focus => 2 | .setValue => 4 | .increment => 8 | .decrement => 16
  | .minimum => 32 | .maximum => 64 | .pageUp => 128 | .pageDown => 256
  | .point => 512 | .wheel => 1024

private def mask (e : Entry) : UInt32 :=
  if e.hidden || e.disabled then 0 else
  e.actions.foldl (fun bits a =>
    if e.role == .secureField && a != .focus then bits else bits ||| actionBit a) 0

private def flags (e : Entry) : UInt32 :=
  let bit := fun (b : Bool) (n : UInt32) => if b then n else 0
  bit e.hidden 1 ||| bit e.disabled 2 ||| bit e.focused 4 |||
  bit e.checked.isSome 8 ||| bit (e.checked == some true) 16 |||
  bit e.expanded.isSome 32 ||| bit (e.expanded == some true) 64 ||| bit e.value.isSome 128

-- Hashing is local and only for lookup. Document order determines every byte.
local instance : Hashable NodeId := ⟨fun id =>
  id.path.reversed.foldl (fun h part => mixHash h (match part with
    | .position i => hash i
    | .key (.string s) => hash s
    | .key (.int n) => hash n
    | .key v => hash v.toText)) (hash id.stateTag)⟩

private structure Target where
  owner : Lifecycle.Owner
  entry : Entry

/-- No callbacks or past layouts. The two indices contain only the
current frame. The allocation counter never recycles a retired handle. -/
structure Snapshot (lim : Limits) where
  private mk ::
  revision : UInt64
  private frame : Nat
  private last : UInt64
  private ids : Std.HashMap NodeId UInt64
  private targets : Std.HashMap UInt64 Target

/-- Begin once per host before any native accessibility objects exist. -/
def Snapshot.empty (lim : Limits) : Snapshot lim := ⟨0,0,0,∅,∅⟩

/-- Native identity of a currently published node. -/
def Snapshot.handle? (s : Snapshot lim) (id : NodeId) : Option UInt64 := s.ids[id]?

private def next (n : UInt64) : Result UInt64 :=
  if n == 0xffffffffffffffff then .error (bad "identifier exhausted") else .ok (n+1)

private def header (lim : Limits) (revision : UInt64) (count : Nat) : Result Writer := do
  check lim .nodes count
  check lim .displayReply (16 + count*64)
  return (word ((Writer.empty (16 + count*64)).u32le 0x3158414c) revision).u32le count.toUInt32

/-- Invalidate all callbacks, including when a new window starts at frame one. -/
def Snapshot.clear (s : Snapshot lim) : Result (Snapshot lim × ByteArray) := do
  let rev ← next s.revision
  return (⟨rev,0,s.last,∅,∅⟩,(← header lim rev 0).bytes)

/-- The shim can copy each 56-byte little-endian fixed prefix into a
native record and borrow the two strings without parsing the transcript. -/
abbrev Rows := Array (ByteArray × String × String)

/-- One complete, checked replacement in preorder. An empty array clears
the native tree and all its action targets. -/
structure Publication where
  revision : UInt64
  rows : Rows
  bytes : ByteArray

/-- Prepare a complete LAX1 replacement, retaining a handle only across
uninterrupted lifetimes, including when the worker skips publications.

All fields little endian, no padding. Header: ASCII LAX1, u64 revision,
u32 node count (zero clears). Root first, then depth-first preorder.
Per node: u64 handle, u32 roleCode, u32 flags, u32 action mask, u32
immediate child count, original and clipped rectangles (each x0,y0,x1,y1
as signed i32 in 1/64 window points), name, value. Strings use u32 byte
length followed by NUL-free UTF-8. Flags bits 0–7 mean hidden, disabled,
focused, checkable, checked, expandable, expanded, value present. Missing
values have zero length. Child counts delimit subtrees without raw IDs. -/
def Snapshot.prepare (s : Snapshot lim) (rt : Runtime.State σ μ lim) :
    Result (Snapshot lim × Publication) := do
  let session := rt.host.route.session
  if rt.closed || rt.closing || rt.front.isNone || session.frame < s.frame then
    throw (bad "no current presentation")
  let some tree := rt.accessibility | throw (bad "missing tree")
  let rev ← next s.revision
  let count := tree.entries.length
  let mut w ← header lim rev count
  let mut ids : Std.HashMap NodeId UInt64 := ∅
  let mut targets : Std.HashMap UInt64 Target := ∅
  let mut rows : Rows := #[]
  let mut last := s.last
  for e in tree.entries do
    check lim .children e.children.size
    let value := e.value.getD ""
    check lim .displayReply (w.size + 64 + e.name.utf8ByteSize + value.utf8ByteSize)
    text lim e.name
    text lim value
    if ids.contains e.id then throw (bad "ambiguous identity")
    let some owner := Lifecycle.owner? session e.id | throw (bad "dead node")
    let prior := s.ids[e.id]?.filter fun h => s.targets[h]?.any (·.owner == owner)
    if prior.isNone then last ← next last
    let handle := prior.getD last
    ids := ids.insert e.id handle
    targets := targets.insert handle ⟨owner,e⟩
    let start := w.size
    w := ((word w handle).u32le (roleCode e.role)).u32le (flags e)
    w := (w.u32le (mask e)).u32le e.children.size.toUInt32
    w ← rect (← rect w e.bounds) e.visibleBounds
    rows := rows.push (w.bytes.extract start w.size,e.name,value)
    w := string (string w e.name) value
  return (⟨rev,session.frame,last,ids,targets⟩,⟨rev,rows,w.bytes⟩)

/-- Return just the LAX1 transcript for byte-oriented clients. -/
def Snapshot.publish (s : Snapshot lim) (rt : Runtime.State σ μ lim) :
    Result (Snapshot lim × ByteArray) := do
  let (snapshot,publication) ← s.prepare rt
  return (snapshot,publication.bytes)

/-- An action names a specific object in a specific installed publication. -/
structure Request where
  revision : UInt64
  handle : UInt64
  action : Action
  deriving Repr, DecidableEq

/-- A place or a distance within the limit for a side. -/
def position (lim : Limits) (p : Point) : Result Unit := do
  check lim .side ((max p.x.units.natAbs p.y.units.natAbs + 63) / 64)

/-- Native action ABI. ASCII LAA1, one u32 actionBit, u64 revision and
u64 handle, little endian. Only setValue appends a length-prefixed UTF-8
string. Point and wheel append two signed 26.6 coordinates or deltas.
All other actions are exactly 24 bytes. -/
def Request.encode (q : Request) (lim : Limits) : Result ByteArray := do
  if q.revision == 0 || q.handle == 0 then throw (bad "zero identifier")
  check lim .displayReply 24
  let w := ((Writer.empty 24).u32le 0x3141414c).u32le (actionBit q.action.kind)
  let w := word (word w q.revision) q.handle
  match q.action with
  | .setValue v =>
    check lim .displayReply (28 + v.utf8ByteSize)
    text lim v
    return (string w v).bytes
  | .point p | .wheel p =>
    check lim .displayReply 32
    position lim p
    return ((w.i32le (← coord p.x)).i32le (← coord p.y)).bytes
  | _ => return w.bytes

/-- Decode one complete request. Reject mixed bits, ignored payloads,
malformed UTF-8 and point or wheel samples outside the event bounds. -/
def Request.decode (lim : Limits) (b : ByteArray) : Result Request := do
  check lim .displayReply b.size
  let r := Reader.ofBytes b "AppKit AX"
  let (magic,r) ← r.u32le
  if magic != 0x3141414c then throw (bad "action header")
  let (kind,r) ← r.u32le
  let (revision,r) ← readWord r
  let (handle,r) ← readWord r
  if revision == 0 || handle == 0 then throw (bad "zero identifier")
  let (action,r) ← match kind with
    | 1 => pure (Action.activate,r) | 2 => pure (.focus,r)
    | 4 => do
      let (n,r) ← r.u32le
      check lim .paragraphBytes n.toNat
      let (bytes,r) ← r.bytesN n.toNat
      let some v := String.fromUTF8? bytes | throw (bad "invalid UTF-8")
      text lim v
      pure (.setValue v,r)
    | 8 => pure (.increment,r) | 16 => pure (.decrement,r)
    | 32 => pure (.minimum,r) | 64 => pure (.maximum,r)
    | 128 => pure (.pageUp,r) | 256 => pure (.pageDown,r)
    | 512 | 1024 => do
      let (x,r) ← r.i32le
      let (y,r) ← r.i32le
      let p : Point := ⟨⟨x.toInt⟩,⟨y.toInt⟩⟩
      position lim p
      pure (if kind == 512 then .point p else .wheel p,r)
    | _ => throw (bad "unknown action")
  discard r.expectEnd
  return ⟨revision,handle,action⟩

private def Request.header (q : Request) : Writer :=
  word (word (((Writer.empty 24).u32le 0x3141414c).u32le (actionBit q.action.kind)) q.revision) q.handle

/-- The number of bytes of a request: 24, and for a value also its length and its text, and for a point or a
wheel also two coordinates. -/
def Request.size (q : Request) : Nat :=
  match q.action with
  | .setValue v => 28 + v.utf8ByteSize
  | .point _ | .wheel _ => 32
  | _ => 24

/-- The bytes of a request as the shim writes them: magic, action, revision and handle (low word first),
then for a value its length and its text, and for a point or a wheel two coordinates in 1/64 point. The
specification of `encode` and `decode`. -/
def Request.record (q : Request) : ByteArray :=
  let w := (((((Writer.empty 24).u32le 0x3141414c).u32le (actionBit q.action.kind)).u32le
    q.revision.toUInt32).u32le (q.revision >>> 32).toUInt32).u32le q.handle.toUInt32 |>.u32le
    (q.handle >>> 32).toUInt32
  match q.action with
  | .setValue v => ((w.u32le v.utf8ByteSize.toUInt32).append v.toUTF8).bytes
  | .point p | .wheel p => ((w.i32le (Int32.ofInt p.x.units)).i32le (Int32.ofInt p.y.units)).bytes
  | _ => w.bytes

/-- The requests that are accepted: a tree and a view are named, and size, text and coordinates are within
the limits of the program and within those of the project. A text has no zero character. -/
def Request.Fits (lim : Limits) (q : Request) : Prop :=
  q.revision ≠ 0 ∧ q.handle ≠ 0 ∧ q.size ≤ lim.displayReply ∧ q.size ≤ Limits.default.displayReply ∧
    match q.action with
    | .setValue v => v.utf8ByteSize ≤ lim.paragraphBytes ∧ v.utf8ByteSize ≤ Limits.default.paragraphBytes ∧
        v.contains '\x00' = false
    | .point p | .wheel p =>
      let sides := (max p.x.units.natAbs p.y.units.natAbs + 63) / 64
      sides ≤ lim.side ∧ sides ≤ Limits.default.side
    | _ => True

private theorem check_ok {kind : LimitKind} {n : Nat} {u : Unit} :
    check lim kind n = .ok u ↔ n ≤ lim.get kind ∧ n ≤ Limits.default.get kind := by
  simp only [check,bind,Except.bind]
  cases first : lim.check kind n with
  | error e =>
    refine ⟨fun h => by contradiction,fun h => ?_⟩
    rw [(Limits.check_eq_ok_iff ..).2 h.1] at first
    contradiction
  | ok v => exact ⟨fun h => ⟨(Limits.check_eq_ok_iff ..).1 first,(Limits.check_eq_ok_iff ..).1 h⟩,
      fun h => (Limits.check_eq_ok_iff ..).2 h.2⟩

private theorem text_ok {v : String} {u : Unit} : text lim v = .ok u ↔
    v.utf8ByteSize ≤ lim.paragraphBytes ∧ v.utf8ByteSize ≤ Limits.default.paragraphBytes ∧
      v.contains '\x00' = false := by
  simp only [text,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
  cases first : check lim .paragraphBytes v.utf8ByteSize with
  | error e =>
    refine ⟨fun h => by contradiction,fun h => ?_⟩
    rw [check_ok (u := ()) |>.2 ⟨h.1,h.2.1⟩] at first
    contradiction
  | ok w =>
    have fits := check_ok.1 first
    cases zero : v.contains '\x00'
    · exact ⟨fun _ => ⟨fits.1,fits.2,rfl⟩,fun _ => rfl⟩
    · exact ⟨fun h => by contradiction,fun h => nomatch h.2.2⟩

private theorem position_ok {p : Point} {u : Unit} : position lim p = .ok u ↔
    (max p.x.units.natAbs p.y.units.natAbs + 63) / 64 ≤ lim.side ∧
      (max p.x.units.natAbs p.y.units.natAbs + 63) / 64 ≤ Limits.default.side := check_ok

private theorem coord_ok {p : Point} (fits : (max p.x.units.natAbs p.y.units.natAbs + 63) / 64 ≤
    Limits.default.side) : coord p.x = .ok (Int32.ofInt p.x.units) ∧ coord p.y = .ok (Int32.ofInt p.y.units) ∧
      (Int32.ofInt p.x.units).toInt = p.x.units ∧ (Int32.ofInt p.y.units).toInt = p.y.units := by
  have side : Limits.default.side = 16384 := rfl
  have x : ¬ (p.x.units < -2147483648 ∨ p.x.units > 2147483647) := by omega
  have y : ¬ (p.y.units < -2147483648 ∨ p.y.units > 2147483647) := by omega
  refine ⟨by simp only [coord,Bool.or_eq_true,decide_eq_true_eq,x]; rfl,
    by simp only [coord,Bool.or_eq_true,decide_eq_true_eq,y]; rfl,?_,?_⟩
  · exact Int32.toInt_ofInt_of_le (by omega) (by omega)
  · exact Int32.toInt_ofInt_of_le (by omega) (by omega)

/-- What `encode` gives is the record, for exactly the requests that fit. -/
theorem Request.encode_iff (lim : Limits) (q : Request) (b : ByteArray) :
    q.encode lim = .ok b ↔ b = q.record ∧ q.Fits lim := by
  have record : ∀ v : ByteArray, (Except.ok v : Result ByteArray) = .ok b ↔ b = v :=
    fun v => ⟨fun h => (Except.ok.inj h).symm,fun h => h ▸ rfl⟩
  rcases q with ⟨revision,handle,action⟩
  by_cases named : (revision == 0 || handle == 0) = true
  · refine iff_of_false ?_ ?_
    · simp only [Request.encode,named,↓reduceIte]
      exact fun h => by contradiction
    · simp only [Bool.or_eq_true,beq_iff_eq] at named
      rintro ⟨_,one,two,_⟩
      exact named.elim one two
  · simp only [Request.encode,named,Bool.false_eq_true,↓reduceIte]
    simp only [Bool.or_eq_true,beq_iff_eq,not_or] at named
    cases action with
    | setValue v =>
      constructor
      · intro h
        obtain ⟨_,_,h⟩ := Framing.bind_ok h
        dsimp only at h
        obtain ⟨_,full,h⟩ := Framing.bind_ok h
        obtain ⟨_,clean,h⟩ := Framing.bind_ok h
        have room := check_ok.1 full
        exact ⟨(record _).1 h,named.1,named.2,room.1,room.2,text_ok.1 clean⟩
      · rintro ⟨rfl,_,_,room1,room2,clean⟩
        have full : check lim .displayReply (28 + v.utf8ByteSize) = .ok () := check_ok.2 ⟨room1,room2⟩
        have small : 24 ≤ 28 + v.utf8ByteSize := by omega
        have head : check lim .displayReply 24 = .ok () :=
          check_ok.2 ⟨Nat.le_trans small room1,Nat.le_trans small room2⟩
        have clean : text lim v = .ok () := text_ok.2 clean
        rw [head]
        simp only [bind,Except.bind,full,clean]
        rfl
    | point p =>
      constructor
      · intro h
        obtain ⟨_,_,h⟩ := Framing.bind_ok h
        dsimp only at h
        obtain ⟨_,full,h⟩ := Framing.bind_ok h
        obtain ⟨_,near,h⟩ := Framing.bind_ok h
        have near := position_ok.1 near
        obtain ⟨x,y,_⟩ := coord_ok near.2
        rw [x,y] at h
        have room := check_ok.1 full
        exact ⟨(record _).1 h,named.1,named.2,room.1,room.2,near⟩
      · rintro ⟨rfl,_,_,room1,room2,near⟩
        have full : check lim .displayReply 32 = .ok () := check_ok.2 ⟨room1,room2⟩
        have head : check lim .displayReply 24 = .ok () :=
          check_ok.2 ⟨Nat.le_trans (show 24 ≤ 32 by decide) room1,Nat.le_trans (show 24 ≤ 32 by decide) room2⟩
        obtain ⟨x,y,_⟩ := coord_ok near.2
        have near : position lim p = .ok () := position_ok.2 near
        rw [head]
        simp only [bind,Except.bind,full,near,x,y]
        rfl
    | wheel p =>
      constructor
      · intro h
        obtain ⟨_,_,h⟩ := Framing.bind_ok h
        dsimp only at h
        obtain ⟨_,full,h⟩ := Framing.bind_ok h
        obtain ⟨_,near,h⟩ := Framing.bind_ok h
        have near := position_ok.1 near
        obtain ⟨x,y,_⟩ := coord_ok near.2
        rw [x,y] at h
        have room := check_ok.1 full
        exact ⟨(record _).1 h,named.1,named.2,room.1,room.2,near⟩
      · rintro ⟨rfl,_,_,room1,room2,near⟩
        have full : check lim .displayReply 32 = .ok () := check_ok.2 ⟨room1,room2⟩
        have head : check lim .displayReply 24 = .ok () :=
          check_ok.2 ⟨Nat.le_trans (show 24 ≤ 32 by decide) room1,Nat.le_trans (show 24 ≤ 32 by decide) room2⟩
        obtain ⟨x,y,_⟩ := coord_ok near.2
        have near : position lim p = .ok () := position_ok.2 near
        rw [head]
        simp only [bind,Except.bind,full,near,x,y]
        rfl
    | _ =>
      constructor
      · intro h
        obtain ⟨_,full,h⟩ := Framing.bind_ok h
        have room := check_ok.1 full
        exact ⟨(record _).1 h,named.1,named.2,room.1,room.2,trivial⟩
      · rintro ⟨rfl,_,_,room1,room2,_⟩
        have full : check lim .displayReply 24 = .ok () := check_ok.2 ⟨room1,room2⟩
        rw [full]
        rfl

private theorem Request.header_size (q : Request) : q.header.size = 24 := by
  have empty : (Writer.empty 24).size = 0 := rfl
  simp only [Request.header,word,Writer.size_u32le,empty]

private theorem Request.header_extends (q : Request) : q.header.Extends q.record := by
  rcases q with ⟨revision,handle,action⟩
  cases action with
  | setValue v => exact (Writer.extends_u32le _ _).trans (Writer.append_spec _ _).2.1
  | point p | wheel p => exact (Writer.extends_i32le _ _).trans (Writer.extends_i32le _ _)
  | _ => exact Writer.Extends.refl _

/-- The size of a record. -/
theorem Request.record_size (q : Request) : q.record.size = q.size := by
  have head := q.header_size
  rcases q with ⟨revision,handle,action⟩
  cases action with
  | setValue v =>
    refine (Writer.append_spec _ _).1.trans ?_
    rw [Writer.size_u32le]
    refine (congrArg (· + 4 + v.toUTF8.size) head).trans ?_
    simp [Request.size]
  | point p | wheel p =>
    refine (Writer.size_i32le _ _).trans ?_
    rw [Writer.size_i32le]
    exact congrArg (· + 4 + 4) head
  | _ => exact head

private theorem word_read {b : ByteArray} {w : Writer} {r s : Reader} {x : UInt64} (h : Framing.Front b w r)
    (ok : readWord r = .ok (x,s)) : Framing.Front b (word w x) s := by
  simp only [readWord,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  next lo first =>
    split at ok
    · contradiction
    next hi second =>
      cases ok
      have e := Framing.joined lo.1 hi.1
      have back : ∀ y : UInt64, word w y = (w.u32le y.toUInt32).u32le (y >>> 32).toUInt32 := fun _ => rfl
      rw [back,e.1,e.2]
      exact (h.read32 first).read32 second

private theorem word_write {b : ByteArray} {w : Writer} {r : Reader} {x : UInt64} (h : Framing.Front b w r)
    (more : (word w x).Extends b) : ∃ s, readWord r = .ok (x,s) ∧ Framing.Front b (word w x) s := by
  obtain ⟨r1,t1,f1⟩ := h.write32 ((Writer.extends_u32le _ _).trans more)
  obtain ⟨r2,t2,f2⟩ := f1.write32 more
  exact ⟨r2,by simp only [readWord,t1,t2,bind,Except.bind,pure,Except.pure,Framing.halves],f2⟩

private theorem finish {b : ByteArray} {q : Request} {u : Unit} (fits : check lim .displayReply b.size = .ok u)
    (named : ¬ q.revision = 0 ∧ ¬ q.handle = 0) (whole : b = q.record)
    (rest : match q.action with
      | .setValue v => v.utf8ByteSize ≤ lim.paragraphBytes ∧ v.utf8ByteSize ≤ Limits.default.paragraphBytes ∧
          v.contains '\x00' = false
      | .point p | .wheel p => (max p.x.units.natAbs p.y.units.natAbs + 63) / 64 ≤ lim.side ∧
          (max p.x.units.natAbs p.y.units.natAbs + 63) / 64 ≤ Limits.default.side
      | _ => True) : b = q.record ∧ q.Fits lim := by
  have room := check_ok.1 fits
  rw [whole,q.record_size] at room
  exact ⟨whole,named.1,named.2,room.1,room.2,rest⟩

private theorem place_record (revision handle : UInt64) (x y : Int32) (a : Action)
    {k : UInt32} (bit : actionBit a.kind = k)
    (kind : a = .point ⟨⟨x.toInt⟩,⟨y.toInt⟩⟩ ∨ a = .wheel ⟨⟨x.toInt⟩,⟨y.toInt⟩⟩) :
    ((((word (word (((Writer.empty 24).u32le 0x3141414c).u32le k) revision) handle).i32le
      x).i32le y).bytes) = (⟨revision,handle,a⟩ : Request).record := by
  have ex := Int32.ofInt_toInt x
  have ey := Int32.ofInt_toInt y
  subst bit
  rcases kind with rfl | rfl
  all_goals
    unfold Request.record
    dsimp only
    rw [ex,ey]
    rfl

private theorem utf8_text {bytes : ByteArray} {v : String} (h : String.fromUTF8? bytes = some v) :
    v.toUTF8 = bytes := by
  unfold String.fromUTF8? at h
  split at h
  · cases h; rfl
  · contradiction

private theorem text_utf8 (v : String) : String.fromUTF8? v.toUTF8 = some v := by
  unfold String.fromUTF8?
  split
  · rfl
  next no => exact absurd v.isValidUTF8 no

/-- What is accepted is exactly the record of the request that is returned. So the magic, the action, the
length and the end are all checked, and no byte is ignored. -/
theorem Request.decode_iff (lim : Limits) (b : ByteArray) (q : Request) :
    Request.decode lim b = .ok q ↔ b = q.record ∧ q.Fits lim := by
  constructor
  · intro h
    unfold Request.decode at h
    obtain ⟨_,fits,h⟩ := Framing.bind_ok h
    obtain ⟨⟨magic,r1⟩,t1,h⟩ := Framing.bind_ok h
    dsimp only at h
    split at h
    · contradiction
    rename_i known
    obtain ⟨⟨kind,r2⟩,t2,h⟩ := Framing.bind_ok h
    dsimp only at h
    obtain ⟨⟨revision,r3⟩,t3,h⟩ := Framing.bind_ok h
    dsimp only at h
    obtain ⟨⟨handle,r4⟩,t4,h⟩ := Framing.bind_ok h
    dsimp only at h
    split at h
    · contradiction
    rename_i named
    have known : magic = 0x3141414c := by simpa using known
    subst known
    simp only [Bool.or_eq_true,beq_iff_eq,not_or] at named
    have front := word_read (word_read (((Framing.Front.start b 24 "AppKit AX").read32 t1).read32 t2) t3) t4
    split at h
    case h_3 =>
      obtain ⟨⟨n,r5⟩,t5,h⟩ := Framing.bind_ok h
      dsimp only at h
      obtain ⟨_,_,h⟩ := Framing.bind_ok h
      obtain ⟨⟨bytes,r6⟩,t6,h⟩ := Framing.bind_ok h
      dsimp only at h
      split at h
      · rename_i v utf8
        obtain ⟨_,clean,h⟩ := Framing.bind_ok h
        obtain ⟨_,e,h⟩ := Framing.bind_ok h
        cases e
        obtain ⟨_,over,h⟩ := Framing.bind_ok h
        cases h
        obtain ⟨long,front⟩ := (front.read32 t5).readBytes t6
        have same := utf8_text utf8
        subst same
        have length : v.utf8ByteSize.toUInt32 = n := by
          have size : v.toUTF8.size = v.utf8ByteSize := by simp
          rw [← size,long]
          exact UInt32.ofNat_toNat
        subst length
        exact finish fits named (front.finish (Framing.discard_ok over)) (text_ok.1 clean)
      · obtain ⟨_,e,_⟩ := Framing.bind_ok h
        cases e
    case h_10 =>
      obtain ⟨⟨x,r5⟩,t5,h⟩ := Framing.bind_ok h
      dsimp only at h
      obtain ⟨⟨y,r6⟩,t6,h⟩ := Framing.bind_ok h
      simp (decide := true) only [↓reduceIte] at h
      obtain ⟨_,near,h⟩ := Framing.bind_ok h
      obtain ⟨⟨a,r7⟩,e,h⟩ := Framing.bind_ok h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj e)
      obtain ⟨_,over,h⟩ := Framing.bind_ok h
      obtain rfl := Except.ok.inj h
      have whole := ((front.readInt t5).readInt t6).finish (Framing.discard_ok over)
      have near := (position_ok (p := ⟨⟨x.toInt⟩,⟨y.toInt⟩⟩)).1 near
      exact finish fits named (whole.trans (place_record revision handle x y _ rfl (.inl rfl))) near
    case h_11 =>
      obtain ⟨⟨x,r5⟩,t5,h⟩ := Framing.bind_ok h
      dsimp only at h
      obtain ⟨⟨y,r6⟩,t6,h⟩ := Framing.bind_ok h
      simp (decide := true) only [↓reduceIte] at h
      obtain ⟨_,near,h⟩ := Framing.bind_ok h
      obtain ⟨⟨a,r7⟩,e,h⟩ := Framing.bind_ok h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj e)
      obtain ⟨_,over,h⟩ := Framing.bind_ok h
      obtain rfl := Except.ok.inj h
      have whole := ((front.readInt t5).readInt t6).finish (Framing.discard_ok over)
      have near := (position_ok (p := ⟨⟨x.toInt⟩,⟨y.toInt⟩⟩)).1 near
      exact finish fits named (whole.trans (place_record revision handle x y _ rfl (.inr rfl))) near
    case h_12 =>
      obtain ⟨_,e,_⟩ := Framing.bind_ok h
      cases e
    all_goals
      obtain ⟨_,e,h⟩ := Framing.bind_ok h
      cases e
      obtain ⟨_,over,h⟩ := Framing.bind_ok h
      cases h
      exact finish fits named (front.finish (Framing.discard_ok over)) trivial
  · rintro ⟨same,named,held,room1,room2,rest⟩
    have total : b.size = q.size := by rw [same,q.record_size]
    have fits : check lim .displayReply b.size = .ok () := check_ok.2 (by rw [total]; exact ⟨room1,room2⟩)
    have start : q.header.Extends b := by rw [same]; exact q.header_extends
    unfold Request.header at start
    have e2 := ((Writer.extends_u32le _ _).trans (Writer.extends_u32le _ _)).trans
      (((Writer.extends_u32le _ _).trans (Writer.extends_u32le _ _)).trans start)
    have e1 := (Writer.extends_u32le _ _).trans e2
    have e3 := ((Writer.extends_u32le _ _).trans (Writer.extends_u32le _ _)).trans start
    obtain ⟨r1,t1,f1⟩ := (Framing.Front.start b 24 "AppKit AX").write32 e1
    obtain ⟨r2,t2,f2⟩ := f1.write32 e2
    obtain ⟨r3,t3,f3⟩ := word_write f2 e3
    obtain ⟨r4,t4,f4⟩ := word_write f3 start
    clear e1 e2 e3 start f1 f2 f3
    have head := q.header_size
    have gone : r4.remaining = q.size - 24 := by rw [f4.left,total]; exact congrArg (q.size - ·) head
    rcases q with ⟨revision,handle,action⟩
    dsimp only at t2 t3 t4 named held rest
    unfold Request.decode
    cases action with
    | setValue v =>
      have size : v.toUTF8.size = v.utf8ByteSize := by simp
      have length : v.utf8ByteSize.toUInt32.toNat = v.utf8ByteSize := by
        have most : Limits.default.paragraphBytes = 16777216 := rfl
        have := rest.2.1
        simp only [Nat.toUInt32,UInt32.toNat_ofNat']
        omega
      have e6 : ((Writer.u32le (Request.header ⟨revision,handle,.setValue v⟩)
          v.utf8ByteSize.toUInt32).append v.toUTF8).Extends b := by rw [same]; exact Writer.Extends.refl _
      obtain ⟨r5,t5,f5⟩ := f4.write32 ((Writer.append_spec _ _).2.1.trans e6)
      obtain ⟨r6,t6,f6⟩ := f5.writeBytes e6
      rw [size] at t6
      have over := Framing.discard_done (r := r6) (by
        rw [f6.left,(Writer.append_spec _ _).1,Writer.size_u32le,total,size]
        refine (congrArg (fun k => 28 + v.utf8ByteSize - (k + 4 + v.utf8ByteSize)) head).trans ?_
        omega)
      have small : check lim .paragraphBytes v.utf8ByteSize = .ok () := check_ok.2 ⟨rest.1,rest.2.1⟩
      have clean : text lim v = .ok () := text_ok.2 rest
      have utf8 := text_utf8 v
      generalize v.toUTF8 = bytes at t6 utf8
      simp [fits,t1,t2,t3,t4,t5,t6,named,held,actionBit,A11y.Action.kind,length,small,utf8,clean,over,
        bind,Except.bind,pure,Except.pure]
    | point p =>
      obtain ⟨_,_,x,y⟩ := coord_ok rest.2
      have near : position lim p = .ok () := position_ok.2 rest
      have e6 : ((Writer.i32le (Request.header ⟨revision,handle,.point p⟩) (Int32.ofInt p.x.units)).i32le
        (Int32.ofInt p.y.units)).Extends b := by rw [same]; exact Writer.Extends.refl _
      obtain ⟨r5,t5,f5⟩ := f4.writeInt ((Writer.extends_i32le _ _).trans e6)
      obtain ⟨r6,t6,f6⟩ := f5.writeInt e6
      have over := Framing.discard_done (r := r6) (by
        rw [f6.left,Writer.size_i32le,Writer.size_i32le,total]
        exact congrArg (fun k => 32 - (k + 4 + 4)) head)
      have there : (⟨⟨p.x.units⟩,⟨p.y.units⟩⟩ : Point) = p := rfl
      simp [fits,t1,t2,t3,t4,t5,t6,named,held,actionBit,A11y.Action.kind,x,y,there,near,over,bind,Except.bind,
        pure,Except.pure]
    | wheel p =>
      obtain ⟨_,_,x,y⟩ := coord_ok rest.2
      have near : position lim p = .ok () := position_ok.2 rest
      have e6 : ((Writer.i32le (Request.header ⟨revision,handle,.wheel p⟩) (Int32.ofInt p.x.units)).i32le
        (Int32.ofInt p.y.units)).Extends b := by rw [same]; exact Writer.Extends.refl _
      obtain ⟨r5,t5,f5⟩ := f4.writeInt ((Writer.extends_i32le _ _).trans e6)
      obtain ⟨r6,t6,f6⟩ := f5.writeInt e6
      have over := Framing.discard_done (r := r6) (by
        rw [f6.left,Writer.size_i32le,Writer.size_i32le,total]
        exact congrArg (fun k => 32 - (k + 4 + 4)) head)
      have there : (⟨⟨p.x.units⟩,⟨p.y.units⟩⟩ : Point) = p := rfl
      simp [fits,t1,t2,t3,t4,t5,t6,named,held,actionBit,A11y.Action.kind,x,y,there,near,over,bind,Except.bind,
        pure,Except.pure]
    | _ =>
      have over := Framing.discard_done (r := r4) gone
      simp [fits,t1,t2,t3,t4,named,held,actionBit,A11y.Action.kind,over,bind,Except.bind,pure,Except.pure]

/-- The decoder accepts exactly what `encode` gives, and gives back what was encoded. -/
theorem Request.decode_encode (lim : Limits) (b : ByteArray) (q : Request) :
    Request.decode lim b = .ok q ↔ q.encode lim = .ok b := by
  rw [Request.decode_iff,Request.encode_iff]

/-- The first four bytes of a record are "LAA1". -/
theorem Request.record_tag (q : Request) : q.record.extract 0 4 = "LAA1".toUTF8 := by
  have start : ((Writer.empty 24).u32le 0x3141414c).Extends q.record := by
    refine Writer.Extends.trans ?_ q.header_extends
    exact ((Writer.extends_u32le _ _).trans (Writer.extends_u32le _ _)).trans
      ((Writer.extends_u32le _ _).trans ((Writer.extends_u32le _ _).trans (Writer.extends_u32le _ _)))
  obtain ⟨_,read,_⟩ := (Framing.Front.start q.record 24 "").write32 start
  rw [Framing.first_word read]
  rfl

/-- The host queues the message with its lifetime and tap animation, or
applies the checked focus request to the same runtime. Neither mints activation. -/
inductive Delivery (μ : Type) where
  | message (pending : Host.Pending μ)
  | focus (id : NodeId)

/-- Resolve against the installed presentation at delivery. Even with a
valid revision, a changed or replaced target cannot inherit an old action. -/
private def resolve (s : Snapshot lim) (rt : Runtime.State σ μ lim) (q : Request) :
    Result (Delivery μ) := do
  let route := rt.host.route
  if q.revision != s.revision || rt.closed || rt.closing || rt.front.isNone ||
      route.session.frame != s.frame then throw (bad "obsolete presentation")
  let some target := s.targets[q.handle]? | throw (bad "unknown handle")
  let id := target.owner.id
  if Lifecycle.owner? route.session id != some target.owner then throw (bad "retired owner")
  let some root := route.root | throw (bad "missing tree")
  let some node := (nodes root).find? (·.id == id) | throw (bad "missing target")
  let policy := rt.accessibilityPolicy
  let e := describe route.focus policy node
  if e != target.entry || mask e &&& actionBit q.action.kind == 0 then
    throw (.unsupported "unavailable AX action")
  if let .point p := q.action then
    unless e.bounds.contains p ∧ e.visibleBounds.contains p do throw (bad "point outside control")
  let (reply,animation) ← performTransaction root id q.action policy
  match reply with
  | .message msg => return .message ⟨msg,some target.owner,animation⟩
  | .focus id =>
    if route.scope.request id != some id then throw (bad "focus outside current scope")
    return .focus id

/-- Require a valid action against this exact installed presentation. -/
def Snapshot.receive (s : Snapshot lim) (rt : Runtime.State σ μ lim) (b : ByteArray) :
    Result (Delivery μ) := do
  resolve s rt (← Request.decode lim b)

/-- A callback queued before a redraw can legitimately name an older tree.
Validate the entire record before discarding an obsolete revision. -/
def Snapshot.current (s : Snapshot lim) (rt : Runtime.State σ μ lim) (b : ByteArray) :
    Result (Option (Delivery μ)) := do
  let q ← Request.decode lim b
  if q.revision < s.revision then return none
  some <$> resolve s rt q

/-- The view with this handle in the tree of now. -/
def Snapshot.view? (s : Snapshot lim) (handle : UInt64) : Option NodeId :=
  s.targets[handle]?.map (·.owner.id)

/-- Like `current`, but a request for an older tree goes to the same view, if that is still there.
A handle belongs to one lifetime of one view, and all checks are made against the tree of now. For
systems where a client moves the focus to a control before it presses it, so that the press is
always late (Windows). -/
def Snapshot.late (s : Snapshot lim) (rt : Runtime.State σ μ lim) (b : ByteArray) :
    Result (Option (Delivery μ)) := do
  let q ← Request.decode lim b
  if q.revision < s.revision then
    if (s.view? q.handle).isNone then return none
    return some (← resolve s rt { q with revision := s.revision })
  some <$> resolve s rt q

private theorem resolve_some (s : Snapshot lim) (rt : Runtime.State σ μ lim) (q : Request)
    (d : Delivery μ) (h : resolve s rt q = .ok d) :
    ∃ root id reply animation, q.revision = s.revision ∧ s.view? q.handle = some id ∧
      rt.closed = false ∧ rt.closing = false ∧ rt.host.route.root = some root ∧
      performTransaction root id q.action rt.accessibilityPolicy = .ok (reply, animation) ∧
      match (generalizing := false) d with
      | .message p => reply = .message p.message
      | .focus i => reply = .focus i ∧ rt.host.route.scope.request i = some i := by
  unfold resolve at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       refine ⟨_, _, _, _, ?_, ?_, ?_, ?_, by assumption, by assumption, ?_⟩ <;>
         simp_all [Snapshot.view?])

/-- What is delivered comes from the action policy of the tree on the screen, for the view that the
request names. -/
theorem Snapshot.late_some (s : Snapshot lim) (rt : Runtime.State σ μ lim) (b : ByteArray)
    (d : Delivery μ) (h : s.late rt b = .ok (some d)) :
    ∃ q root id reply animation, Request.decode lim b = .ok q ∧ q.revision ≤ s.revision ∧
      s.view? q.handle = some id ∧ rt.closed = false ∧ rt.closing = false ∧
      rt.host.route.root = some root ∧
      performTransaction root id q.action rt.accessibilityPolicy = .ok (reply, animation) ∧
      match (generalizing := false) d with
      | .message p => reply = .message p.message
      | .focus i => reply = .focus i ∧ rt.host.route.scope.request i = some i := by
  unfold Snapshot.late at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  next => contradiction
  next q decoded =>
    split at h
    next old =>
      split at h
      next => cases h
      next =>
        split at h
        next => contradiction
        next d' resolved =>
          cases h
          obtain ⟨root, id, reply, animation, _, rest⟩ := resolve_some s rt _ _ resolved
          exact ⟨q, root, id, reply, animation, decoded, UInt64.le_of_lt old, rest⟩
    next =>
      simp only [Functor.map, Except.map] at h
      split at h
      next => contradiction
      next d' resolved =>
        cases h
        obtain ⟨root, id, reply, animation, same, rest⟩ := resolve_some s rt _ _ resolved
        exact ⟨q, root, id, reply, animation, decoded, by rw [same]; exact UInt64.le_refl _, rest⟩

/-- The lifetime of the view that got this handle, in the tree of now. -/
def Snapshot.owner? (s : Snapshot lim) (handle : UInt64) : Option Lifecycle.Owner :=
  s.targets[handle]?.map (·.owner)

private theorem owner_of {s : Snapshot lim} {handle : UInt64} {t : Target} (h : s.targets[handle]? = some t) :
    s.owner? handle = some t.owner := by
  simp only [Snapshot.owner?,h,Option.map_some]

private theorem resolve_owner (s : Snapshot lim) (rt : Runtime.State σ μ lim) (q : Request)
    (d : Delivery μ) (h : resolve s rt q = .ok d) :
    ∃ owner, s.owner? q.handle = some owner ∧ Lifecycle.owner? rt.host.route.session owner.id = some owner ∧
      ∀ p, d = .message p → p.owner = some owner := by
  unfold resolve at h
  simp only [bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       refine ⟨_,owner_of ‹s.targets[q.handle]? = some _›,?_,?_⟩
       · simp_all
       · intro p same
         cases same <;> rfl)

/-- What is delivered goes to the lifetime of the view that got the handle: it is still the one of now, and a
message carries it. So a view that was replaced by another one never gets the action. -/
theorem Snapshot.late_owner (s : Snapshot lim) (rt : Runtime.State σ μ lim) (b : ByteArray)
    (d : Delivery μ) (h : s.late rt b = .ok (some d)) :
    ∃ q owner, Request.decode lim b = .ok q ∧ s.owner? q.handle = some owner ∧
      Lifecycle.owner? rt.host.route.session owner.id = some owner ∧
      ∀ p, d = .message p → p.owner = some owner := by
  unfold Snapshot.late at h
  obtain ⟨q,read,h⟩ := Framing.bind_ok h
  split at h
  · split at h
    · cases h
    · obtain ⟨d',found,h⟩ := Framing.bind_ok h
      cases h
      obtain ⟨owner,rest⟩ := resolve_owner s rt _ _ found
      exact ⟨q,owner,read,rest⟩
  · cases found : resolve s rt q with
    | error e => rw [found] at h; contradiction
    | ok d' =>
      rw [found] at h
      cases h
      obtain ⟨owner,rest⟩ := resolve_owner s rt _ _ found
      exact ⟨q,owner,read,rest⟩

private theorem resolve_error (s : Snapshot lim) (rt : Runtime.State σ μ lim) (q : Request)
    (h : q.revision ≠ s.revision ∨ s.view? q.handle = none) :
    ∃ e, (resolve s rt q : Result (Delivery μ)) = .error e := by
  cases found : (resolve s rt q : Result (Delivery μ)) with
  | error e => exact ⟨e,rfl⟩
  | ok d =>
    obtain ⟨_,_,_,_,same,view,_⟩ := resolve_some s rt q d found
    rcases h with h | h
    · exact absurd same h
    · rw [h] at view; contradiction

/-- What is not delivered. An action of a tree that was never published is an error. One for a view that is not
there is an error if it names the tree of now, and nothing if it names an older one. -/
theorem Snapshot.late_missing (s : Snapshot lim) (rt : Runtime.State σ μ lim) (b : ByteArray) (q : Request)
    (read : Request.decode lim b = .ok q) :
    (s.revision < q.revision → ∃ e, s.late rt b = .error e) ∧
    (q.revision = s.revision → s.view? q.handle = none → ∃ e, s.late rt b = .error e) ∧
    (q.revision < s.revision → s.view? q.handle = none → s.late rt b = .ok none) := by
  refine ⟨fun new => ?_,fun now gone => ?_,fun old gone => ?_⟩
  · obtain ⟨e,h⟩ := resolve_error s rt q (.inl (UInt64.ne_of_lt new).symm)
    have : ¬ q.revision < s.revision := UInt64.lt_asymm new
    exact ⟨e,by simp only [Snapshot.late,read,bind,Except.bind,this,↓reduceIte,h]; rfl⟩
  · obtain ⟨e,h⟩ := resolve_error s rt q (.inr gone)
    have : ¬ q.revision < s.revision := by rw [now]; exact UInt64.lt_irrefl _
    exact ⟨e,by simp only [Snapshot.late,read,bind,Except.bind,this,↓reduceIte,h]; rfl⟩
  · simp only [Snapshot.late,read,bind,Except.bind,old,↓reduceIte,gone,Option.isNone_none]
    rfl

/-- An older revision alone changes nothing. If a view has the handle in the tree of now, the action has the
outcome of the same action with the revision of now. -/
theorem Snapshot.late_same (s : Snapshot lim) (rt : Runtime.State σ μ lim) (q : Request) (fits : q.Fits lim)
    (old : q.revision ≤ s.revision) (there : (s.view? q.handle).isSome = true) :
    s.late rt q.record = some <$> s.receive rt ({q with revision := s.revision} : Request).record := by
  have now : s.revision ≠ 0 := by
    intro zero
    rw [zero] at old
    exact fits.1 (UInt64.le_zero_iff.1 old)
  have again : ({q with revision := s.revision} : Request).Fits lim := ⟨now,fits.2⟩
  have read := (Request.decode_iff lim _ q).2 ⟨rfl,fits⟩
  have reread := (Request.decode_iff lim _ _).2 ⟨rfl,again⟩
  have some_ : (s.view? q.handle).isNone = false := by
    cases e : s.view? q.handle <;> simp_all
  simp only [Snapshot.late,Snapshot.receive,read,reread,bind,Except.bind,some_,Bool.false_eq_true,↓reduceIte]
  split
  · cases (resolve s rt {q with revision := s.revision} : Result (Delivery μ)) <;> rfl
  · next h =>
    have same : q.revision = s.revision := UInt64.le_antisymm old (UInt64.not_lt.1 h)
    rw [← same]

end LeanGtk.Mac.Ax
