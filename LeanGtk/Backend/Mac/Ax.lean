import LeanGtk.App.Runtime
import LeanGtk.A11y.Actions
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

private def check (limits : Limits) (kind : LimitKind) (n : Nat) : Result Unit := do
  limits.check kind n
  Limits.default.check kind n

private def text (limits : Limits) (s : String) : Result Unit := do
  check limits .paragraphBytes s.utf8ByteSize
  if s.contains '\x00' then throw (bad "embedded NUL")

private def word (w : Writer) (v : UInt64) : Writer :=
  (w.u32le v.toUInt32).u32le (v >>> 32).toUInt32

private def readWord (r : Reader) : Result (UInt64 × Reader) := do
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

private def position (lim : Limits) (p : Point) : Result Unit := do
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

end LeanGtk.Mac.Ax
