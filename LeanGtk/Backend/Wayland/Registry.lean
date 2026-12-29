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

private def clients (entries : Std.TreeMap UInt32 Entry) : Nat :=
  entries.toList.countP fun p => decide (p.1.toNat < 0xff000000)

-- What every table within the limits satisfies. An ID below `next` is either in use or free, so the list of the
-- free ones cannot grow without a limit.
private structure Tidy (lim : Limits) (entries : Std.TreeMap UInt32 Entry) (free : List UInt32) (next : Nat)
    (offers : Std.TreeMap UInt32 Global) (names : Nat) : Prop where
  objects : entries.size ≤ lim.nodes
  ids : clients entries + free.length + 1 = next
  range : next ≤ lim.nodes + 1
  globals : offers.size ≤ lim.nodes
  text : names = (offers.toList.map (·.2.iface.utf8ByteSize)).sum
  budget : names ≤ lim.displayReply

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
  private tidy : Tidy lim entries free clientNext offers nameBytes

variable {lim : Limits} {iface : String}

/-- The implicit singleton. -/
def display : Handle "wl_display" := ⟨1,1⟩

/-- The registry requested by start. -/
def registry : Handle "wl_registry" := ⟨2,2⟩

section Tables
open Std

variable {β : Type}

private theorem pairs_nodup (t : TreeMap UInt32 β) : t.toList.Nodup :=
  (TreeMap.distinct_keys_toList (t := t)).imp fun h e => h (by rw [e]; exact ReflCmp.compare_self)

private theorem pairs_insert (t : TreeMap UInt32 β) (k : UInt32) (v : β) :
    (t.insert k v).toList.Perm ((k,v) :: t.toList.filter (fun p => p.1 != k)) := by
  refine (TreeMap.toList_insert_perm (t := t) (k := k) (v := v)).trans (.of_eq ?_)
  congr 1
  apply List.filter_congr
  intro p _
  by_cases h : k = p.1
  · simp [h]
  · simp [h,Ne.symm h]

private theorem pairs_erase (t : TreeMap UInt32 β) (k : UInt32) :
    (t.erase k).toList.Perm (t.toList.filter (fun p => p.1 != k)) := by
  rw [List.perm_ext_iff_of_nodup (pairs_nodup _) ((pairs_nodup _).filter _)]
  rintro ⟨a,b⟩
  simp only [List.mem_filter,TreeMap.mem_toList_iff_getElem?_eq_some,TreeMap.getElem?_erase,bne_iff_ne]
  by_cases h : k = a
  · simp [h]
  · simp [h,Std.LawfulEqCmp.compare_eq_iff_eq]
    exact fun _ e => h e.symm

private theorem pairs_split {t : TreeMap UInt32 β} {k : UInt32} {v : β} (h : t[k]? = some v) :
    t.toList.Perm ((k,v) :: t.toList.filter (fun p => p.1 != k)) := by
  rw [List.perm_ext_iff_of_nodup (pairs_nodup _) (List.nodup_cons.mpr ⟨by simp,(pairs_nodup _).filter _⟩)]
  rintro ⟨a,b⟩
  simp only [List.mem_filter,TreeMap.mem_toList_iff_getElem?_eq_some,bne_iff_ne,List.mem_cons,Prod.mk.injEq]
  by_cases e : a = k
  · subst e; simp [h,eq_comm]
  · simp [e]

private theorem pairs_fresh {t : TreeMap UInt32 β} {k : UInt32} (h : t[k]? = none) :
    t.toList.filter (fun p => p.1 != k) = t.toList := by
  apply List.filter_eq_self.mpr
  rintro ⟨a,b⟩ m
  rw [TreeMap.mem_toList_iff_getElem?_eq_some] at m
  simp only [bne_iff_ne]
  rintro rfl
  rw [h] at m; cases m

private theorem size_fresh (t : TreeMap UInt32 β) (k : UInt32) (v : β) : (t.insert k v).size ≤ t.size + 1 :=
  TreeMap.size_insert_le

end Tables

private def low (id : UInt32) : Nat := if id.toNat < 0xff000000 then 1 else 0

private theorem clients_add {t : Std.TreeMap UInt32 Entry} {k : UInt32} (v : Entry) (h : t[k]? = none) :
    clients (t.insert k v) = clients t + low k := by
  unfold clients low
  rw [(pairs_insert t k v).countP_eq,pairs_fresh h,List.countP_cons]
  simp

private theorem clients_take {t : Std.TreeMap UInt32 Entry} {k : UInt32} {v : Entry} (h : t[k]? = some v) :
    clients (t.erase k) + low k = clients t := by
  unfold clients low
  rw [(pairs_erase t k).countP_eq,(pairs_split h).countP_eq,List.countP_cons]
  simp

private theorem clients_same {t : Std.TreeMap UInt32 Entry} {k : UInt32} {v : Entry} (w : Entry)
    (h : t[k]? = some v) : clients (t.insert k w) = clients t := by
  unfold clients
  rw [(pairs_insert t k w).countP_eq,(pairs_split h).countP_eq,List.countP_cons,List.countP_cons]

private theorem clients_size (t : Std.TreeMap UInt32 Entry) : clients t ≤ t.size := by
  rw [← Std.TreeMap.length_toList]; exact List.countP_le_length

-- The number of occupied IDs stays the same.
private theorem size_same {t : Std.TreeMap UInt32 Entry} {k : UInt32} {v : Entry} (w : Entry)
    (h : t[k]? = some v) : (t.insert k w).size = t.size := by
  rw [← Std.TreeMap.length_toList,← Std.TreeMap.length_toList,(pairs_insert t k w).length_eq,
    (pairs_split h).length_eq]
  simp

private theorem Tidy.start (room : 2 ≤ lim.nodes) (a b : Entry) :
    Tidy lim (((∅ : Std.TreeMap UInt32 Entry).insert 1 a).insert 2 b) [] 3 ∅ 0 := by
  have one : clients ((∅ : Std.TreeMap UInt32 Entry).insert 1 a) = 1 := by
    rw [clients_add a (by simp)]; rfl
  have two : clients (((∅ : Std.TreeMap UInt32 Entry).insert 1 a).insert 2 b) = 2 := by
    rw [clients_add b (by simp),one]; rfl
  refine ⟨?_,by rw [two]; rfl,by omega,Nat.zero_le _,rfl,Nat.zero_le _⟩
  refine Nat.le_trans (size_fresh ..) (Nat.le_trans (Nat.succ_le_succ (size_fresh ..)) ?_)
  exact room

/-- The registry stays within the limits: its objects, with those that wait for `delete_id`, the free IDs, the
announced globals and their names. It is part of every registry, so it needs no assumption. -/
theorem State.bounded (s : State lim) :
    s.entries.size ≤ lim.nodes ∧ s.free.length ≤ lim.nodes ∧ s.offers.size ≤ lim.nodes ∧
      (s.offers.toList.map (·.2.iface.utf8ByteSize)).sum ≤ lim.displayReply :=
  ⟨s.tidy.objects,by have := s.tidy.ids; have := s.tidy.range; omega,s.tidy.globals,
    s.tidy.text ▸ s.tidy.budget⟩

/-- How many IDs are in use. Those that wait for `delete_id` count. -/
def State.objects (s : State lim) : Nat := s.entries.size

/-- How many IDs were given back and can be used again. -/
def State.spare (s : State lim) : Nat := s.free.length

/-- The globals that the compositor announced and did not withdraw. -/
def State.globals (s : State lim) : List Global := s.offers.toList.map (·.2)

/-- `globals` lists each offer once. -/
theorem State.count_globals (s : State lim) : s.offers.toList.length = s.offers.size := Std.TreeMap.length_toList

-- `check` with what it found.
private def within (lim : Limits) (kind : LimitKind) (n : Nat) : Result (PLift (n ≤ lim.get kind)) :=
  if h : n ≤ lim.get kind then .ok ⟨h⟩ else .error (.limitExceeded kind n (lim.get kind))

private theorem within_ok {lim : Limits} {kind : LimitKind} {n : Nat} (h : n ≤ lim.get kind) :
    within lim kind n = .ok ⟨h⟩ := dite_eq_left h

private theorem within_error {lim : Limits} {kind : LimitKind} {n : Nat} (h : ¬ n ≤ lim.get kind) :
    within lim kind n = .error (.limitExceeded kind n (lim.get kind)) := dite_eq_right h

/-- Reserve both singleton slots and send wl_display.get_registry. -/
def start (lim : Limits) (e : Endian) : Result (State lim × ByteArray) := do
  let room ← within lim .nodes 2
  let bytes ← Arguments.encode lim e ⟨1,1,[.newId]⟩ [.newId 2]
  let entries : Std.TreeMap UInt32 Entry := ∅
  let entries := entries.insert 1 {iface := "wl_display",version := 1,generation := 1}
  let entries := entries.insert 2 {iface := "wl_registry",version := 1,generation := 2}
  return ({endian := e,entries,tidy := .start room.down ..},bytes)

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

private theorem Tidy.allocate {s : State lim} {c : Nat × List UInt32 × Nat} (chosen : choose s = c) (x : Entry)
    (room : s.entries.size+1 ≤ lim.nodes) (small : ¬ (c.1 ≥ 0xff000000 || c.1.toUInt32.toNat < 3) = true)
    (fresh : ¬ (s.lookup c.1.toUInt32).isSome = true) :
    Tidy lim (s.entries.insert c.1.toUInt32 x) c.2.1 c.2.2 s.offers s.nameBytes := by
  have h := s.tidy
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,Nat.not_le] at small
  have same : c.1.toUInt32.toNat = c.1 := by
    rw [Nat.toUInt32,UInt32.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  have more := clients_add (t := s.entries) x (by simpa [State.lookup] using fresh)
  have one : low c.1.toUInt32 = 1 := by unfold low; rw [same,ite_eq_left small.1]
  rw [one] at more
  have ids := h.ids
  have range := h.range
  have most := clients_size s.entries
  refine ⟨Nat.le_trans (size_fresh ..) room,?_,?_,h.globals,h.text,h.budget⟩ <;> (try rw [more]) <;>
    (clear more same small fresh; unfold choose at chosen; split at chosen <;> subst chosen <;> rename_i free <;>
      simp only [free,List.length_cons,List.length_nil] at ids ⊢ <;> omega)

/-- Allocate one client object. The caller commits the resulting state
along with the corresponding constructor request. -/
def State.allocate (s : State lim) (name : String) (version : UInt32)
    (origin : Option Global := none) : Result (State lim × Handle name) := do
  checkInterface name
  if version == 0 then throw (bad "zero interface version")
  let room ← within lim .nodes (s.entries.size+1)
  let c := choose s
  let id := c.1.toUInt32
  if small : c.1 ≥ 0xff000000 || id.toNat < 3 then throw (bad "client ID range")
  else if taken : (s.lookup id).isSome then throw (bad "occupied client ID")
  else
    let x : Entry := ⟨name,version,s.generation,origin,false⟩
    return ({s with
      entries := s.entries.insert id x,free := c.2.1,clientNext := c.2.2,
      generation := s.generation+1,tidy := .allocate rfl x room.down small taken},⟨id,s.generation⟩)

/-- Allocation never issues a reserved, live or unacknowledged ID. -/
theorem State.allocated {s t : State lim} {h : Handle iface} {v : UInt32} {o : Option Global}
    (ok : s.allocate iface v o = .ok (t,h)) : Allocated s t h v := by
  simp only [allocate,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i bounds
  split at ok <;> try contradiction
  rename_i fresh
  cases ok
  simp only [Bool.or_eq_true,decide_eq_true_eq] at bounds
  have exactId : (choose s).1.toUInt32.toNat = (choose s).1 := by
    rw [Nat.toUInt32,UInt32.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  have nz : (choose s).1.toUInt32 ≠ 0 := by
    intro eq
    rw [eq] at bounds
    exact bounds (.inr (by decide))
  refine ⟨by dsimp only; omega,by dsimp only; omega,?_,?_,?_⟩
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

private theorem Tidy.server {s : State lim} {id : UInt32} {v : UInt32} (x : Entry)
    (room : s.entries.size+1 ≤ lim.nodes)
    (good : ¬ (id < 0xff000000 || id.toNat > s.serverNext || v == 0 || (s.lookup id).isSome) = true) :
    Tidy lim (s.entries.insert id x) s.free s.clientNext s.offers s.nameBytes := by
  have h := s.tidy
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at good
  have high : ¬ id.toNat < 0xff000000 := fun l => good.1.1.1 (UInt32.lt_iff_toNat_lt.mpr l)
  have more := clients_add (t := s.entries) x (by simpa [State.lookup] using good.2)
  have none_ : low id = 0 := by unfold low; rw [ite_eq_right high]
  rw [none_] at more
  exact ⟨Nat.le_trans (size_fresh ..) room,by rw [more]; exact h.ids,h.range,h.globals,h.text,h.budget⟩

/-- Server-created objects occupy the high ID range, also densely on first use. -/
def State.server (s : State lim) (id : UInt32) (name : String) (version : UInt32) :
    Result (State lim × Handle name) := do
  checkInterface name
  let room ← within lim .nodes (s.entries.size+1)
  if good : id < 0xff000000 || id.toNat > s.serverNext || version == 0 || (s.lookup id).isSome then
    throw (bad "invalid server ID or version")
  else
    let x : Entry := ⟨name,version,s.generation,none,false⟩
    return ({s with
      entries := s.entries.insert id x,serverNext := max s.serverNext (id.toNat+1),
      generation := s.generation+1,tidy := .server x room.down good},⟨id,s.generation⟩)

private theorem State.held {s : State lim} {h : Handle iface} {x : Entry} (found : s.resolve h = some x) :
    s.entries[h.id]? = some x := by
  exact (State.resolved found).1

private theorem Tidy.tombstone {s : State lim} {id : UInt32} {x : Entry} (y : Entry)
    (found : s.entries[id]? = some x) :
    Tidy lim (s.entries.insert id y) s.free s.clientNext s.offers s.nameBytes := by
  have h := s.tidy
  exact ⟨by rw [size_same y found]; exact h.objects,by rw [clients_same y found]; exact h.ids,h.range,h.globals,
    h.text,h.budget⟩

private theorem Tidy.leave {s : State lim} {id : UInt32} {x : Entry} (found : s.entries[id]? = some x)
    (high : ¬ id.toNat < 0xff000000) :
    Tidy lim (s.entries.erase id) s.free s.clientNext s.offers s.nameBytes := by
  have h := s.tidy
  have less := clients_take found
  have none_ : low id = 0 := by unfold low; rw [ite_eq_right high]
  rw [none_,Nat.add_zero] at less
  exact ⟨Nat.le_trans Std.TreeMap.size_erase_le h.objects,by rw [less]; exact h.ids,h.range,h.globals,h.text,
    h.budget⟩

private theorem Tidy.delete {s : State lim} {id : UInt32} {x : Entry} (found : s.lookup id = some x)
    (client : id.toNat < 0xff000000) :
    Tidy lim (s.entries.erase id) (id :: s.free) s.clientNext s.offers s.nameBytes := by
  have h := s.tidy
  have less := clients_take found
  have one : low id = 1 := by unfold low; rw [ite_eq_left client]
  have ids := h.ids
  exact ⟨Nat.le_trans Std.TreeMap.size_erase_le h.objects,by rw [List.length_cons]; omega,h.range,h.globals,
    h.text,h.budget⟩

/-- A client destructor reserves the slot until acknowledgement. A
server-allocated object needs no delete_id and leaves immediately. -/
def State.retire (s : State lim) (h : Handle iface) : Result (State lim) :=
  match found : s.resolve h with
  | none => .error (bad "stale object")
  | some x =>
    if h.id < 3 then .error (bad "cannot retire singleton")
    else if client : h.id.toNat < 0xff000000 then
      .ok {s with entries := s.entries.insert h.id {x with retired := true},tidy := .tombstone _ (s.held found)}
    else .ok {s with entries := s.entries.erase h.id,tidy := .leave (s.held found) client}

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
  match found : s.lookup id with
  | none => .error (bad "unknown delete_id")
  | some x =>
    if own : 3 ≤ id.toNat ∧ id.toNat < 0xff000000 ∧ x.retired = true then
      .ok {s with entries := s.entries.erase id,free := id :: s.free,tidy := .delete found own.2.1}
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

private theorem Tidy.announce {s : State lim} {name : UInt32} (g : Global) {b : Bool}
    (new : ¬ (b || (s.global? name).isSome) = true) (room : s.offers.size+1 ≤ lim.nodes)
    (budget : s.nameBytes + g.iface.utf8ByteSize ≤ lim.displayReply) :
    Tidy lim s.entries s.free s.clientNext (s.offers.insert name g) (s.nameBytes + g.iface.utf8ByteSize) := by
  have h := s.tidy
  have fresh : s.offers[name]? = none := by
    simp only [Bool.or_eq_true,not_or] at new
    simpa [State.global?] using new.2
  refine ⟨h.objects,h.ids,h.range,Nat.le_trans (size_fresh ..) room,?_,budget⟩
  rw [((pairs_insert s.offers name g).map _).sum_nat,pairs_fresh fresh,List.map_cons,List.sum_cons,← h.text]
  exact Nat.add_comm ..

private theorem Tidy.withdraw {s : State lim} {name : UInt32} {g : Global} (found : s.global? name = some g) :
    Tidy lim s.entries s.free s.clientNext (s.offers.erase name) (s.nameBytes - g.iface.utf8ByteSize) := by
  have h := s.tidy
  refine ⟨h.objects,h.ids,h.range,Nat.le_trans Std.TreeMap.size_erase_le h.globals,?_,
    Nat.le_trans (Nat.sub_le ..) h.budget⟩
  rw [((pairs_erase s.offers name).map _).sum_nat,h.text,((pairs_split found).map _).sum_nat,List.map_cons,
    List.sum_cons]
  exact Nat.add_sub_cancel_left ..

/-- Announcements have an aggregate text budget and a count cap. -/
def State.announce (s : State lim) (name : UInt32) (iface : String) (version : UInt32) :
    Result (State lim × Global) := do
  checkInterface iface
  if new : version == 0 || (s.global? name).isSome then throw (bad "invalid or duplicate global")
  else
    let room ← within lim .nodes (s.offers.size+1)
    let total := s.nameBytes + iface.utf8ByteSize
    let budget ← within lim .displayReply total
    let g := Global.mk name iface version s.generation
    return ({s with
      offers := s.offers.insert name g,nameBytes := total,generation := s.generation+1
      tidy := .announce g new room.down budget.down},g)

/-- Removing an offer never recycles IDs for existing bindings. -/
def State.withdraw (s : State lim) (name : UInt32) : Result (State lim × Global) := do
  match found : s.global? name with
  | none => throw (bad "unknown global_remove")
  | some g =>
    return ({s with
      offers := s.offers.erase name,nameBytes := s.nameBytes-g.iface.utf8ByteSize,tidy := .withdraw found},g)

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
    let c := choose s
    let id := c.1.toUInt32
    tick (sought s.entries id + 8)
    if small : c.1 ≥ 0xff000000 || id.toNat < 3 then throw (bad "client ID range")
    else if taken : (s.lookup id).isSome then throw (bad "occupied client ID")
    else
      let x : Entry := ⟨name,version,s.generation,origin,false⟩
      tick (placed s.entries id x)
      return ({s with
        entries := s.entries.insert id x,free := c.2.1,clientNext := c.2.2,
        generation := s.generation+1,tidy := .allocate rfl x room small taken},⟨id,s.generation⟩)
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
    if good : id < 0xff000000 || id.toNat > s.serverNext || version == 0 || (s.lookup id).isSome then
      throw (bad "invalid server ID or version")
    else
      let x : Entry := ⟨name,version,s.generation,none,false⟩
      tick (placed s.entries id x)
      return ({s with
        entries := s.entries.insert id x,serverNext := max s.serverNext (id.toNat+1),
        generation := s.generation+1,tidy := .server x room good},⟨id,s.generation⟩)
  else throw (.limitExceeded .nodes (s.entries.size+1) lim.nodes)

/-- `State.retire` with charges. -/
def State.retireW (s : State lim) (h : Handle iface) : Count (State lim) := do
  let _ ← s.resolveW h
  tick 2
  match found : s.resolve h with
  | none => throw (bad "stale object")
  | some x =>
    if h.id < 3 then throw (bad "cannot retire singleton")
    else if client : h.id.toNat < 0xff000000 then
      tick (placed s.entries h.id {x with retired := true})
      return {s with
        entries := s.entries.insert h.id {x with retired := true}
        tidy := .tombstone _ (s.held found)}
    else
      tick (erased s.entries h.id)
      return {s with entries := s.entries.erase h.id,tidy := .leave (s.held found) client}

/-- `State.deleteId` with charges. -/
def State.deleteIdW (s : State lim) (id : UInt32) : Count (State lim) := do
  tick (sought s.entries id + 4)
  match found : s.lookup id with
  | none => throw (bad "unknown delete_id")
  | some x =>
    if own : 3 ≤ id.toNat ∧ id.toNat < 0xff000000 ∧ x.retired = true then
      tick (erased s.entries id)
      return {s with
        entries := s.entries.erase id,free := id :: s.free
        tidy := .delete found own.2.1}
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
  dsimp only
  by_cases room : s.entries.size+1 ≤ lim.nodes
  · rw [dite_eq_left room,within_ok room]
    refine Count.twin_tick ?_
    split
    · rfl
    · split <;> rfl
  · rw [dite_eq_right room,within_error room]
    rfl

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
  by_cases room : s.entries.size+1 ≤ lim.nodes
  · rw [dite_eq_left room,within_ok room]
    show Count.result (dite _ _ _) = dite _ _ _
    split <;> rfl
  · rw [dite_eq_right room,within_error room]
    rfl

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
  have visits := (visits_le s.entries h.id ⟨"",0,0,none,false⟩ s.tidy.objects).1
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
  · have a := (visits_le s.entries (choose s).1.toUInt32 ⟨name,v,s.generation,origin,false⟩ s.tidy.objects).1
    have b := (visits_le s.entries (choose s).1.toUInt32 ⟨name,v,s.generation,origin,false⟩ s.tidy.objects).2.1
    refine Pays.tick (by omega) ?_
    split
    · exact Pays.throw
    · split
      · exact Pays.throw
      · exact Pays.tick (by omega) (Pays.pure trivial (Nat.zero_le _))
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
  have a := (visits_le s.entries id ⟨"",0,0,none,false⟩ s.tidy.objects).1
  have b := (visits_le s.entries id ⟨name,v,s.generation,none,false⟩ s.tidy.objects).2.1
  unfold serverW
  refine Pays.next (by omega) fun _ _ => Pays.tick (by omega) ?_
  split
  · split
    · exact Pays.throw
    · exact Pays.tick (by omega) (Pays.pure trivial (Nat.zero_le _))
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
    have := (visits_le s.entries h.id {x with retired := true} s.tidy.objects).2
    refine Pays.ite (fun _ => Pays.throw) fun _ => ?_
    split <;> exact Pays.tick (by omega) (Pays.pure trivial (Nat.zero_le _))

/-- So is an acknowledged one. -/
theorem State.deleteIdW_cost (s : State lim) (id : UInt32) : (s.deleteIdW id).cost ≤ 2 * levels lim.nodes + 4 := by
  suffices Pays (s.deleteIdW id) (2 * levels lim.nodes + 4) (fun _ => True) (fun _ => 0) from this.1
  have := visits_le s.entries id ⟨"",0,0,none,false⟩ s.tidy.objects
  unfold deleteIdW
  refine Pays.tick (by omega) ?_
  split
  · exact Pays.throw
  · split
    · exact Pays.tick (by omega) (Pays.pure trivial (Nat.zero_le _))
    · exact Pays.throw

/-- A new table has only the display and the registry. -/
theorem State.started {e : Endian} {r : State lim} {b : ByteArray} (ok : start lim e = .ok (r,b)) {id : UInt32}
    {x : Entry} (there : r.lookup id = some x) : x.iface = "wl_display" ∨ x.iface = "wl_registry" := by
  simp only [start,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  cases ok
  simp only [lookup,Std.TreeMap.getElem?_insert] at there
  split at there
  · cases there; exact .inr rfl
  · split at there
    · cases there; exact .inl rfl
    · simp at there

/-- The table of objects, only to be read. -/
def State.table (s : State lim) : Std.TreeMap UInt32 Entry := s.entries

/-- No state has more objects than the limit. -/
theorem State.table_size (s : State lim) : s.table.size ≤ lim.nodes := s.tidy.objects

end LeanGtk.Wayland.Registry
