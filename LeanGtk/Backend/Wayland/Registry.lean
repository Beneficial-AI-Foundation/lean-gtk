import LeanGtk.Backend.Wayland.Wire.ArgumentsWork
import LeanGtk.Core.TreeWork
import Std.Data.TreeMap.Lemmas

/-! # Wayland object and global registry (Plan.md §3.4, §4.10 B-4)

[Object creation](https://wayland.freedesktop.org/docs/book/Protocol.html#creating-objects)
and [core protocol](https://wayland.freedesktop.org/docs/html/apa.html).
Allocate fresh IDs densely in each namespace. A retired client ID remains
occupied until delete_id. Generations prevent stale handles after reuse.
Global names belong to a separate namespace. Removing a global withdraws
the offer while existing bindings stay valid until explicitly destroyed.
-/

namespace LeanGtk.Wayland.Registry
open Wire

/-- Interface-indexed connection-local identity. -/
structure Handle (iface : String) where
  private mk ::
  id : UInt32
  generation : Nat
  deriving DecidableEq, Repr

/-- One offer from wl_registry.global, including a local announcement generation. -/
structure Global where
  name : UInt32
  iface : String
  version : UInt32
  generation : Nat
  deriving DecidableEq, Repr

/-- Retain interface and version even after destruction for in-flight events. -/
structure Entry where
  iface : String
  version : UInt32
  generation : Nat
  origin : Option Global := none
  retired : Bool := false
  deriving DecidableEq, Repr

/-- Connection state. The two initial slots are wl_display and the one
wl_registry created on startup. All high-water marks use widened counts.
No state has more objects than the limit: `small` is a part of it. -/
structure State (lim : Limits) where
  private mk ::
  endian : Endian
  private entries : Std.TreeMap UInt32 Entry
  private free : List UInt32 := []
  private clientNext : Nat := 3
  private serverNext : Nat := 0xff000000
  private generation : Nat := 3
  private offers : Std.TreeMap UInt32 Global := ∅
  private nameBytes : Nat := 0
  private small : entries.size ≤ lim.nodes

variable {lim : Limits} {iface : String}

/-- The implicit singleton. -/
def display : Handle "wl_display" := ⟨1,1⟩

/-- The registry requested by start. -/
def registry : Handle "wl_registry" := ⟨2,2⟩

private def singletons : Std.TreeMap UInt32 Entry :=
  (Std.TreeMap.insert ∅ 1 {iface := "wl_display",version := 1,generation := 1}).insert 2
    {iface := "wl_registry",version := 1,generation := 2}

private theorem singletons_size : singletons.size ≤ 2 := by
  unfold singletons
  exact Nat.le_trans Std.TreeMap.size_insert_le (Nat.succ_le_succ Std.TreeMap.size_insert_le)

/-- Reserve both singleton slots and send wl_display.get_registry. -/
def start (lim : Limits) (e : Endian) : Result (State lim × ByteArray) := do
  if room : 2 ≤ lim.nodes then
    let bytes ← Arguments.encode lim e ⟨1,1,[.newId]⟩ [.newId 2]
    return ({endian := e,entries := singletons,small := Nat.le_trans singletons_size room},bytes)
  else throw (.limitExceeded .nodes 2 lim.nodes)

/-- Includes tombstones reserved for pending delete_id acknowledgements. -/
def State.lookup (s : State lim) (id : UInt32) := s.entries[id]?

/-- A current handle matches the interface, generation and live status. -/
def State.resolve (s : State lim) (h : Handle iface) : Option Entry :=
  match s.lookup h.id with
  | none => none
  | some x =>
    if h.id ≠ 0 ∧ x.iface = iface ∧ x.generation = h.generation ∧ x.retired = false then some x
    else none

/-- A live handle has a unique nonzero wire identity. -/
theorem State.resolved {s : State lim} {h : Handle iface} {x : Entry}
    (ok : s.resolve h = some x) :
    s.lookup h.id = some x ∧ h.id ≠ 0 ∧ x.iface = iface ∧
    x.generation = h.generation ∧ x.retired = false := by
  unfold resolve at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨by assumption,by assumption⟩

/-- Two live handles for the same wire ID cannot refer to different generations
or interfaces. -/
theorem State.unique {other : String} {s : State lim} {h : Handle iface} {k : Handle other}
    {x y : Entry} (a : s.resolve h = some x) (b : s.resolve k = some y) (eq : h.id = k.id) :
    x = y ∧ iface = other ∧ h.generation = k.generation := by
  obtain ⟨ha,_,ia,ga,_⟩ := resolved a
  obtain ⟨hb,_,ib,gb,_⟩ := resolved b
  rw [eq,hb] at ha
  cases ha
  exact ⟨rfl,ia.symm.trans ib,ga.symm.trans gb⟩

private def bad := Error.protocol "Wayland"

private def checkInterface (iface : String) : Result Unit := do
  if iface.isEmpty || iface.utf8ByteSize > 255 ||
      !iface.toList.all (fun c => c.isAlpha || c.isDigit || c == '_') then
    throw (bad "invalid interface name")
  if iface == "wl_display" || iface == "wl_registry" then throw (bad "reserved singleton")

/-- An allocation occupies a previously unassigned client slot and leaves
all other IDs unchanged, including retired IDs. -/
def Allocated (s t : State lim) (h : Handle iface) (version : UInt32) : Prop :=
  2 ≤ h.id.toNat ∧ h.id.toNat < 0xff000000 ∧ s.lookup h.id = none ∧
  (∃ x, t.resolve h = some x ∧ x.version = version) ∧
  ∀ id, id ≠ h.id → t.lookup id = s.lookup id

private theorem other_insert (table : Std.TreeMap UInt32 Entry) (a b : UInt32)
    (x : Entry) (ne : b ≠ a) : (table.insert a x)[b]? = table[b]? := by
  rw [Std.TreeMap.getElem?_insert]
  split
  · next eq => exact False.elim (ne (Std.LawfulEqCmp.eq_of_compare eq).symm)
  · rfl

private def choose (s : State lim) : Nat × List UInt32 × Nat :=
  match s.free with
  | id::tail => (id.toNat,tail,s.clientNext)
  | [] => (s.clientNext,[],s.clientNext+1)

/-- Allocate one client object. The caller commits the resulting state
along with the corresponding constructor request. -/
def State.allocate (s : State lim) (name : String) (version : UInt32)
    (origin : Option Global := none) : Result (State lim × Handle name) := do
  checkInterface name
  if version == 0 then throw (bad "zero interface version")
  if room : s.entries.size+1 ≤ lim.nodes then
    let (n,free,next) := choose s
    let id := n.toUInt32
    if n ≥ 0xff000000 || id.toNat < 3 then throw (bad "client ID range")
    if (s.lookup id).isSome then throw (bad "occupied client ID")
    let x : Entry := ⟨name,version,s.generation,origin,false⟩
    return ({s with
      entries := s.entries.insert id x,free,clientNext := next,
      generation := s.generation+1,small := Nat.le_trans Std.TreeMap.size_insert_le room},⟨id,s.generation⟩)
  else throw (.limitExceeded .nodes (s.entries.size+1) lim.nodes)

/-- Allocation never issues a reserved, live or unacknowledged ID. -/
theorem State.allocated {s t : State lim} {h : Handle iface} {v : UInt32} {o : Option Global}
    (ok : s.allocate iface v o = .ok (t,h)) : Allocated s t h v := by
  simp only [allocate,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases hc : choose s with
  | mk n p =>
    obtain ⟨free,next⟩ := p
    rw [hc] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i bounds
    split at ok <;> try contradiction
    rename_i fresh
    cases ok
    simp only [Bool.or_eq_true,decide_eq_true_eq] at bounds
    have exactId : n.toUInt32.toNat = n := by
      rw [Nat.toUInt32,UInt32.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
    have nz : n.toUInt32 ≠ 0 := by
      intro eq
      rw [eq] at exactId
      change 0 = n at exactId
      subst n
      contradiction
    refine ⟨by change 2 ≤ n.toUInt32.toNat; omega,by change n.toUInt32.toNat < 0xff000000; omega,?_,?_,?_⟩
    · simpa using fresh
    · simp [resolve,lookup,nz]
    · intro id ne
      exact other_insert _ _ _ _ ne

/-- Child interfaces inherit the parent's negotiated version up to the
child's own supported maximum. -/
def State.child (s : State lim) (parent : Handle iface) (name : String) (maxVersion : UInt32) :
    Result (State lim × Handle name) := do
  let some x := s.resolve parent | throw (bad "stale parent")
  s.allocate name (min x.version maxVersion)

/-- Server-created objects occupy the high ID range, also densely on first use. -/
def State.server (s : State lim) (id : UInt32) (name : String) (version : UInt32) :
    Result (State lim × Handle name) := do
  checkInterface name
  if room : s.entries.size+1 ≤ lim.nodes then
    if id < 0xff000000 || id.toNat > s.serverNext || version == 0 || (s.lookup id).isSome then
      throw (bad "invalid server ID or version")
    let x : Entry := ⟨name,version,s.generation,none,false⟩
    return ({s with
      entries := s.entries.insert id x,serverNext := max s.serverNext (id.toNat+1),
      generation := s.generation+1,small := Nat.le_trans Std.TreeMap.size_insert_le room},⟨id,s.generation⟩)
  else throw (.limitExceeded .nodes (s.entries.size+1) lim.nodes)

-- An entry that is there is replaced.
private theorem replaced_size {s : State lim} {h : Handle iface} {x y : Entry} (found : s.resolve h = some x) :
    (s.entries.insert h.id y).size ≤ s.entries.size := by
  have there : h.id ∈ s.entries := by
    rw [Std.TreeMap.mem_iff_isSome_getElem?]
    have := (State.resolved found).1
    unfold State.lookup at this
    rw [this]; rfl
  rw [Std.TreeMap.size_insert,ite_eq_left (Std.TreeMap.mem_iff_contains.mp there)]
  exact Nat.le_refl _

/-- A client destructor reserves the slot until acknowledgement. A
server-allocated object needs no delete_id and leaves immediately. -/
def State.retire (s : State lim) (h : Handle iface) : Result (State lim) :=
  match found : s.resolve h with
  | none => .error (bad "stale object")
  | some x =>
    if h.id < 3 then .error (bad "cannot retire singleton")
    else if h.id.toNat < 0xff000000 then
      .ok {s with
        entries := s.entries.insert h.id {x with retired := true}
        small := Nat.le_trans (replaced_size found) s.small}
    else .ok {s with entries := s.entries.erase h.id,small := Nat.le_trans Std.TreeMap.size_erase_le s.small}

/-- A retired client object stops resolving but remains in the occupied table. -/
theorem State.retired {s t : State lim} {h : Handle iface} (client : h.id.toNat < 0xff000000)
    (ok : s.retire h = .ok t) :
    t.resolve h = none ∧ ∃ x, t.lookup h.id = some x ∧ x.retired = true := by
  unfold retire at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  simp [resolve,lookup]

/-- Consume a display.delete_id event. Never free a live, unknown or server ID. -/
def State.deleteId (s : State lim) (id : UInt32) : Result (State lim) :=
  match s.lookup id with
  | none => .error (bad "unknown delete_id")
  | some x =>
    if 3 ≤ id.toNat ∧ id.toNat < 0xff000000 ∧ x.retired = true then
      .ok {s with
        entries := s.entries.erase id,free := id :: s.free
        small := Nat.le_trans Std.TreeMap.size_erase_le s.small}
    else .error (bad "unexpected delete_id")

/-- Removal needs a tombstone in the client namespace. -/
theorem State.deleted {s t : State lim} {id : UInt32} (ok : s.deleteId id = .ok t) :
    3 ≤ id.toNat ∧ id.toNat < 0xff000000 ∧ t.lookup id = none ∧
    ∃ x, s.lookup id = some x ∧ x.retired = true := by
  unfold deleteId at ok
  split at ok <;> try contradiction
  next x hx =>
    split at ok <;> try contradiction
    next h =>
      cases ok
      exact ⟨h.1,h.2.1,by simp [lookup],x,hx,h.2.2⟩

/-- Current offer for a compositor-assigned name. -/
def State.global? (s : State lim) (name : UInt32) := s.offers[name]?

/-- Select the first compatible global in increasing numeric name order. -/
def State.find? (s : State lim) (name : String) (minimum : UInt32 := 1) : Option Global :=
  (s.offers.toList.find? fun (_,g) => g.iface == name && g.version ≥ minimum).map Prod.snd

/-- Announcements have an aggregate text budget and a count cap. -/
def State.announce (s : State lim) (name : UInt32) (iface : String) (version : UInt32) :
    Result (State lim × Global) := do
  checkInterface iface
  if version == 0 || (s.global? name).isSome then throw (bad "invalid or duplicate global")
  lim.check .nodes (s.offers.size+1)
  let total := s.nameBytes + iface.utf8ByteSize
  lim.check .displayReply total
  let g := Global.mk name iface version s.generation
  return ({s with
    offers := s.offers.insert name g,nameBytes := total,generation := s.generation+1},g)

/-- Removing an offer never recycles IDs for existing bindings. -/
def State.withdraw (s : State lim) (name : UInt32) : Result (State lim × Global) := do
  let some g := s.global? name | throw (bad "unknown global_remove")
  return ({s with
    offers := s.offers.erase name,nameBytes := s.nameBytes-g.iface.utf8ByteSize},g)

/-- Chosen version is the highest shared by this implementation and server. -/
def negotiate (g : Global) (iface : String) (minimum maximum : UInt32) : Result UInt32 :=
  let v := min g.version maximum
  if g.iface = iface ∧ minimum ≠ 0 ∧ minimum ≤ v then .ok v
  else .error (.unsupported "Wayland global interface or version")

/-- Bind the exact announcement, guarding against withdraw/reannounce races. -/
def State.bindGlobal (s : State lim) (g : Global) (name : String) (minimum maximum : UInt32) :
    Result (State lim × Handle name × ByteArray) := do
  if s.global? g.name != some g then throw (bad "stale global")
  let v ← negotiate g name minimum maximum
  let (t,h) ← s.allocate name v (some g)
  let bytes ← Arguments.encode lim s.endian ⟨registry.id,0,[.uint,.dynamicId]⟩
    [.uint g.name,.dynamicId name v h.id]
  return (t,h,bytes)

/-- A new object changes no offer. -/
theorem State.allocate_offers {s t : State lim} {name : String} {h : Handle name} {v : UInt32}
    {o : Option Global} (ok : s.allocate name v o = .ok (t,h)) (n : UInt32) :
    t.global? n = s.global? n := by
  simp only [allocate,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  cases ok
  rfl

/-- A child changes no offer. -/
theorem State.child_offers {s t : State lim} {parent : Handle iface} {name : String}
    {h : Handle name} {v : UInt32} (ok : s.child parent name v = .ok (t,h)) (n : UInt32) :
    t.global? n = s.global? n := by
  unfold child at ok
  split at ok <;> try contradiction
  exact allocate_offers ok n

/-- To bind a global does not use up the offer. -/
theorem State.bindGlobal_offers {s t : State lim} {g : Global} {name : String} {h : Handle name}
    {lo hi : UInt32} {b : ByteArray} (ok : s.bindGlobal g name lo hi = .ok (t,h,b)) (n : UInt32) :
    t.global? n = s.global? n := by
  simp only [bindGlobal,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i made
  split at ok <;> try contradiction
  cases ok
  exact allocate_offers made n

/-- A successful bind uses the negotiated version and a fresh client ID. -/
theorem State.bound_global {s t : State lim} {g : Global} {lo hi : UInt32}
    {h : Handle iface} {b : ByteArray} (ok : s.bindGlobal g iface lo hi = .ok (t,h,b)) :
    s.global? g.name = some g ∧ g.iface = iface ∧ lo ≠ 0 ∧ lo ≤ min g.version hi ∧
    Allocated s t h (min g.version hi) ∧
    Arguments.decode lim s.endian ⟨registry.id,0,[.uint,.dynamicId]⟩ b =
      .ok [.uint g.name,.dynamicId iface (min g.version hi) h.id] := by
  simp only [bindGlobal,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i current
  split at ok <;> try contradiction
  rename_i v hv
  split at ok <;> try contradiction
  rename_i pair ha
  obtain ⟨next,handle⟩ := pair
  dsimp only at ok
  split at ok <;> try contradiction
  next data encoded =>
    cases ok
    unfold negotiate at hv
    dsimp only at hv
    split at hv <;> try contradiction
    next valid =>
      cases hv
      exact ⟨by simpa using current,valid.1,valid.2.1,valid.2.2,allocated ha,
        (Arguments.encoded encoded).2.2⟩

/-- Events for the two core objects. All other objects use their own handlers. -/
inductive Event where
  | announced (offer : Global)
  | removed (offer : Global)
  | deleted (id : UInt32)
  deriving DecidableEq, Repr

/-- Consume one framed wl_display or wl_registry event. A display error
is fatal and must close the connection. No core event consumes descriptors. -/
def State.receive (s : State lim) (f : Frame) : Result (State lim × Event) := do
  let args := fun types => Arguments.unpack lim s.endian ⟨f.objectId,f.opcode,types⟩ f
  match f.objectId,f.opcode with
  | 1,0 =>
    let [.object id,.uint code,.string (some _)] ← args [.object true,.uint,.string false]
      | throw (bad "invalid display.error")
    throw (bad s!"display.error {code} on object {id}")
  | 1,1 =>
    let [.uint id] ← args [.uint] | throw (bad "invalid delete_id")
    return (← s.deleteId id,.deleted id)
  | 2,0 =>
    let [.uint name,.string (some interfaceName),.uint version] ← args [.uint,.string false,.uint]
      | throw (bad "invalid global announcement")
    let (t,g) ← s.announce name interfaceName version
    return (t,.announced g)
  | 2,1 =>
    let [.uint name] ← args [.uint] | throw (bad "invalid global removal")
    let (t,g) ← s.withdraw name
    return (t,.removed g)
  | _,_ => throw (bad "unknown core event")

/-- Server-side creation cannot occupy a client slot or replace a live ID. -/
theorem State.server_allocated {s t : State lim} {h : Handle iface} {id v : UInt32}
    (ok : s.server id iface v = .ok (t,h)) :
    0xff000000 ≤ id ∧ h.id = id ∧ s.lookup id = none ∧
    (∃ x, t.resolve h = some x ∧ x.version = v) ∧
    ∀ other, other ≠ id → t.lookup other = s.lookup other := by
  simp only [server,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  next good =>
    cases ok
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at good
    have ge : 0xff000000 ≤ id := UInt32.not_lt.mp good.1.1.1
    have nz : id ≠ 0 := by
      intro eq
      subst id
      contradiction
    refine ⟨ge,rfl,by simpa using good.2,?_,?_⟩
    · simp [resolve,lookup,nz]
    · intro other ne
      exact other_insert _ _ _ _ ne

/-- Acknowledgement of a different ID leaves a pending tombstone intact. -/
theorem State.delete_other {s t : State lim} {id other : UInt32}
    (ok : s.deleteId id = .ok t) (ne : other ≠ id) : t.lookup other = s.lookup other := by
  unfold deleteId at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  simp only [lookup,Std.TreeMap.getElem?_erase]
  split
  · next eq => exact False.elim (ne (Std.LawfulEqCmp.eq_of_compare eq).symm)
  · rfl

/-! ## Work (Plan.md §4.10 B-1, review/PLAN.md §8b)

The operations on the table of objects with charges in them. One unit is one visited entry of the tree, one
character of the name of an interface, or a fixed number of operations on words. -/

open TreeWork (sought placed erased levels visits_le)
open Count (tick lump Pays)

/-- `checkInterface` with charges: the length, one pass over the characters, two comparisons. -/
private def checkInterfaceW (name : String) : Count Unit := lump (2 * name.length + 24) (checkInterface name)

/-- `State.resolve` with charges. -/
def State.resolveW (s : State lim) (h : Handle iface) : Count (Option Entry) := do
  tick (sought s.entries h.id + 1)
  match s.lookup h.id with
  | none => return none
  | some x =>
    tick (iface.utf8ByteSize + 4)
    if h.id ≠ 0 ∧ x.iface = iface ∧ x.generation = h.generation ∧ x.retired = false then return some x
    else return none

/-- `State.allocate` with charges. -/
def State.allocateW (s : State lim) (name : String) (version : UInt32)
    (origin : Option Global := none) : Count (State lim × Handle name) := do
  checkInterfaceW name
  tick 2
  if version == 0 then throw (bad "zero interface version")
  if room : s.entries.size+1 ≤ lim.nodes then
    let (n,free,next) := choose s
    let id := n.toUInt32
    tick (sought s.entries id + 8)
    if n ≥ 0xff000000 || id.toNat < 3 then throw (bad "client ID range")
    if (s.lookup id).isSome then throw (bad "occupied client ID")
    let x : Entry := ⟨name,version,s.generation,origin,false⟩
    tick (placed s.entries id x)
    return ({s with
      entries := s.entries.insert id x,free,clientNext := next,
      generation := s.generation+1,small := Nat.le_trans Std.TreeMap.size_insert_le room},⟨id,s.generation⟩)
  else throw (.limitExceeded .nodes (s.entries.size+1) lim.nodes)

/-- `State.child` with charges. -/
def State.childW (s : State lim) (parent : Handle iface) (name : String) (maxVersion : UInt32) :
    Count (State lim × Handle name) := do
  let some x ← s.resolveW parent | throw (bad "stale parent")
  s.allocateW name (min x.version maxVersion)

/-- `State.server` with charges. -/
def State.serverW (s : State lim) (id : UInt32) (name : String) (version : UInt32) :
    Count (State lim × Handle name) := do
  checkInterfaceW name
  tick (sought s.entries id + 8)
  if room : s.entries.size+1 ≤ lim.nodes then
    if id < 0xff000000 || id.toNat > s.serverNext || version == 0 || (s.lookup id).isSome then
      throw (bad "invalid server ID or version")
    let x : Entry := ⟨name,version,s.generation,none,false⟩
    tick (placed s.entries id x)
    return ({s with
      entries := s.entries.insert id x,serverNext := max s.serverNext (id.toNat+1),
      generation := s.generation+1,small := Nat.le_trans Std.TreeMap.size_insert_le room},⟨id,s.generation⟩)
  else throw (.limitExceeded .nodes (s.entries.size+1) lim.nodes)

/-- `State.retire` with charges. -/
def State.retireW (s : State lim) (h : Handle iface) : Count (State lim) := do
  let _ ← s.resolveW h
  tick 2
  match found : s.resolve h with
  | none => throw (bad "stale object")
  | some x =>
    if h.id < 3 then throw (bad "cannot retire singleton")
    else if h.id.toNat < 0xff000000 then
      tick (placed s.entries h.id {x with retired := true})
      return {s with
        entries := s.entries.insert h.id {x with retired := true}
        small := Nat.le_trans (replaced_size found) s.small}
    else
      tick (erased s.entries h.id)
      return {s with entries := s.entries.erase h.id,small := Nat.le_trans Std.TreeMap.size_erase_le s.small}

/-- `State.deleteId` with charges. -/
def State.deleteIdW (s : State lim) (id : UInt32) : Count (State lim) := do
  tick (sought s.entries id + 4)
  match s.lookup id with
  | none => throw (bad "unknown delete_id")
  | some x =>
    if 3 ≤ id.toNat ∧ id.toNat < 0xff000000 ∧ x.retired = true then
      tick (erased s.entries id)
      return {s with
        entries := s.entries.erase id,free := id :: s.free
        small := Nat.le_trans Std.TreeMap.size_erase_le s.small}
    else throw (bad "unexpected delete_id")

/-- The counted search gives what the search gives. -/
theorem State.resolveW_result (s : State lim) (h : Handle iface) : (s.resolveW h).result = .ok (s.resolve h) := by
  unfold resolveW resolve
  refine Count.twin_tick ?_
  split
  · rfl
  · refine Count.twin_tick ?_
    split <;> rfl

/-- The same for a new object of the client, -/
theorem State.allocateW_result (s : State lim) (name : String) (v : UInt32) (origin : Option Global) :
    (s.allocateW name v origin).result = s.allocate name v origin := by
  unfold allocateW allocate
  refine Count.twin_bind rfl fun _ => Count.twin_tick <| Count.twin_ite (fun _ => rfl) fun _ => ?_
  split
  · exact Count.twin_tick <| Count.twin_ite (fun _ => rfl) fun _ => Count.twin_ite (fun _ => rfl) fun _ => rfl
  · rfl

/-- for a child, -/
theorem State.childW_result (s : State lim) (h : Handle iface) (name : String) (v : UInt32) :
    (s.childW h name v).result = s.child h name v := by
  unfold childW child
  rw [Count.result_bind,resolveW_result]
  cases s.resolve h with
  | none => rfl
  | some => exact allocateW_result ..

/-- for an object of the server, -/
theorem State.serverW_result (s : State lim) (id : UInt32) (name : String) (v : UInt32) :
    (s.serverW id name v).result = s.server id name v := by
  unfold serverW server
  refine Count.twin_bind rfl fun _ => Count.twin_tick ?_
  split
  · exact Count.twin_ite (fun _ => rfl) fun _ => rfl
  · rfl

/-- for a destroyed object -/
theorem State.retireW_result (s : State lim) (h : Handle iface) : (s.retireW h).result = s.retire h := by
  unfold retireW retire
  rw [Count.result_bind,resolveW_result]
  rw [show ∀ g : Option Entry → Result (State lim), ((.ok (s.resolve h) : Result _) >>= g) = g (s.resolve h) from
    fun _ => rfl]
  refine Count.twin_tick ?_
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- and for an acknowledged one. -/
theorem State.deleteIdW_result (s : State lim) (id : UInt32) : (s.deleteIdW id).result = s.deleteId id := by
  unfold deleteIdW deleteId
  refine Count.twin_tick ?_
  split
  · rfl
  · split <;> rfl

/-- A search visits one path of the tree. -/
theorem State.resolveW_cost (s : State lim) (h : Handle iface) :
    (s.resolveW h).cost ≤ levels lim.nodes + iface.utf8ByteSize + 5 := by
  suffices Pays (s.resolveW h) (levels lim.nodes + iface.utf8ByteSize + 5) (fun _ => True) (fun _ => 0) from this.1
  have visits := (visits_le s.entries h.id ⟨"",0,0,none,false⟩ s.small).1
  unfold resolveW
  refine Pays.tick (by omega) ?_
  split
  · exact Pays.pure trivial (Nat.zero_le _)
  · exact Pays.tick (by omega) (Pays.ite (fun _ => Pays.pure trivial (Nat.zero_le _))
      fun _ => Pays.pure trivial (Nat.zero_le _))

private theorem allocateW_cost (s : State lim) (name : String) (v : UInt32) (origin : Option Global) :
    (s.allocateW name v origin).cost ≤ 2 * levels lim.nodes + 2 * name.length + 34 := by
  suffices Pays (s.allocateW name v origin) (2 * levels lim.nodes + 2 * name.length + 34) (fun _ => True)
    (fun _ => 0) from this.1
  unfold State.allocateW
  refine Pays.next (by omega) fun _ _ => Pays.tick (by omega) <| Pays.ite (fun _ => Pays.throw) fun _ => ?_
  split
  · generalize choose s = q
    obtain ⟨n,free,next⟩ := q
    have a := (visits_le s.entries n.toUInt32 ⟨name,v,s.generation,origin,false⟩ s.small).1
    have b := (visits_le s.entries n.toUInt32 ⟨name,v,s.generation,origin,false⟩ s.small).2.1
    exact Pays.tick (by omega) <| Pays.ite (fun _ => Pays.throw) fun _ => Pays.ite (fun _ => Pays.throw)
      fun _ => Pays.tick (by omega) (Pays.pure trivial (Nat.zero_le _))
  · exact Pays.throw

/-- A new child is three paths and two passes over its name. -/
theorem State.childW_cost (s : State lim) (h : Handle iface) (name : String) (v : UInt32) :
    (s.childW h name v).cost ≤ 3 * levels lim.nodes + iface.utf8ByteSize + 2 * name.length + 39 := by
  suffices Pays (s.childW h name v) (levels lim.nodes + iface.utf8ByteSize + 5 +
    (2 * levels lim.nodes + 2 * name.length + 34)) (fun _ => True) (fun _ => 0) from
    Nat.le_trans this.1 (by omega)
  unfold childW
  refine Pays.seq _ (Pays.of (good := fun _ => True) (resolveW_cost s h) fun _ _ => trivial) fun x _ _ => ?_
  cases x with
  | none => exact Pays.throw
  | some => exact Pays.of (allocateW_cost ..) fun _ _ => trivial

/-- An object of the server is two paths. -/
theorem State.serverW_cost (s : State lim) (id : UInt32) (name : String) (v : UInt32) :
    (s.serverW id name v).cost ≤ 2 * levels lim.nodes + 2 * name.length + 32 := by
  suffices Pays (s.serverW id name v) (2 * levels lim.nodes + 2 * name.length + 32) (fun _ => True)
    (fun _ => 0) from this.1
  have a := (visits_le s.entries id ⟨"",0,0,none,false⟩ s.small).1
  have b := (visits_le s.entries id ⟨name,v,s.generation,none,false⟩ s.small).2.1
  unfold serverW
  refine Pays.next (by omega) fun _ _ => Pays.tick (by omega) ?_
  split
  · exact Pays.ite (fun _ => Pays.throw) fun _ => Pays.tick (by omega) (Pays.pure trivial (Nat.zero_le _))
  · exact Pays.throw

/-- A destroyed object is two paths. -/
theorem State.retireW_cost (s : State lim) (h : Handle iface) :
    (s.retireW h).cost ≤ 2 * levels lim.nodes + iface.utf8ByteSize + 7 := by
  suffices Pays (s.retireW h) (levels lim.nodes + iface.utf8ByteSize + 5 + (levels lim.nodes + 2)) (fun _ => True)
    (fun _ => 0) from Nat.le_trans this.1 (by omega)
  unfold retireW
  refine Pays.seq _ (Pays.of (good := fun _ => True) (resolveW_cost s h) fun _ _ => trivial) fun _ _ _ =>
    Pays.tick (by omega) ?_
  split
  · exact Pays.throw
  · rename_i x _
    have := (visits_le s.entries h.id {x with retired := true} s.small).2
    exact Pays.ite (fun _ => Pays.throw) fun _ => Pays.ite
      (fun _ => Pays.tick (by omega) (Pays.pure trivial (Nat.zero_le _)))
      fun _ => Pays.tick (by omega) (Pays.pure trivial (Nat.zero_le _))

/-- So is an acknowledged one. -/
theorem State.deleteIdW_cost (s : State lim) (id : UInt32) : (s.deleteIdW id).cost ≤ 2 * levels lim.nodes + 4 := by
  suffices Pays (s.deleteIdW id) (2 * levels lim.nodes + 4) (fun _ => True) (fun _ => 0) from this.1
  have := visits_le s.entries id ⟨"",0,0,none,false⟩ s.small
  unfold deleteIdW
  refine Pays.tick (by omega) ?_
  split
  · exact Pays.throw
  · exact Pays.ite (fun _ => Pays.tick (by omega) (Pays.pure trivial (Nat.zero_le _))) fun _ => Pays.throw

/-- A new table has only the display and the registry. -/
theorem State.started {e : Endian} {r : State lim} {b : ByteArray} (ok : start lim e = .ok (r,b)) {id : UInt32}
    {x : Entry} (there : r.lookup id = some x) : x.iface = "wl_display" ∨ x.iface = "wl_registry" := by
  simp only [start,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  cases ok
  simp only [lookup,singletons,Std.TreeMap.getElem?_insert] at there
  split at there
  · cases there; exact .inr rfl
  · split at there
    · cases there; exact .inl rfl
    · simp at there

/-- The table of objects, only to be read. -/
def State.table (s : State lim) : Std.TreeMap UInt32 Entry := s.entries

/-- No state has more objects than the limit. -/
theorem State.table_size (s : State lim) : s.table.size ≤ lim.nodes := s.small

end LeanGtk.Wayland.Registry
