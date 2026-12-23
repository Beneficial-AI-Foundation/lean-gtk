import LeanGtk.Backend.X11.Wire.Shm
import LeanGtk.Backend.X11.Present
import LeanGtk.Backend.X11.SelectionPeer

/-! # Shared-memory presentation pool (Plan.md §4.10 B-4, B-8, §4.3 R-10, §8.4 "present")

A few memory segments of one size, each free or busy. A busy segment belongs to the server
until the completion event of its own put arrives, so the client never changes bytes that
the server may still read. The pool is pure. The host keeps one mapping per slot, in slot
order, and for each upload

1. calls `Pool.plan`, and sends the ordinary PutImage chunks if the answer is none;
2. copies `Upload.bytes` to `Upload.offset` of segment number `Upload.slot`;
3. queues the encoded `Upload.request`;
4. calls `Pool.commit` with the serial that the request received.

If step 3 sends a synchronization request instead, the upload was not sent. Plan it again
later. The serials are the absolute ones of the sequence tracker.

A segment is usable only after the server has answered a request that follows its attach.
Any error for one of the pool's own requests ends the pool (`Pool.response` gives none), and
the host goes on with PutImage. That is also how a server on another machine or without
descriptor passing shows itself. Nothing here looks at the display name.
-/

namespace LeanGtk.X11.Shm
open Wire

/-- Where a segment is in its life. -/
inductive Phase where
  /-- The server does not know the segment. -/
  | fresh
  /-- Its attach request has this serial and no answer yet. -/
  | attaching (serial : Nat)
  /-- The client may write to it. -/
  | free
  /-- The server may read it, for the put with this serial. -/
  | busy (serial : Nat) (drawable : UInt32)
  deriving DecidableEq, Repr

/-- One segment by its protocol identifier. -/
structure Slot where
  segment : UInt32
  phase : Phase := .fresh
  deriving DecidableEq, Repr

/-- Most segments in one pool. Two allow drawing during a transfer, three absorb a late event. -/
def maxSegments : Nat := 3

/-- Segments of `bytes` bytes each. Together they hold at most the largest surface. -/
structure Pool (lim : Limits) where
  private mk ::
  ext : Extension
  bytes : Nat
  slots : List Slot
  count : slots.length ≤ maxSegments
  budget : slots.length * bytes ≤ 4 * lim.side * lim.side ∧ slots.length * bytes < 2147483648
  distinct : (slots.map Slot.segment).Nodup
  nonzero : ∀ s ∈ slots, s.segment ≠ 0

variable {lim : Limits}

/-- Plan a pool for a window of `w` by `h` pixels. The identifiers are new ones from the
connection's allocator. No segment is usable yet. -/
def Pool.create (lim : Limits) (ext : Extension) (w h : Nat) (segments : List UInt32) :
    Result (Pool lim) := do
  lim.check .side w
  lim.check .side h
  if !ext.valid || w == 0 || h == 0 || segments.isEmpty then
    throw (.invalidArgument "invalid MIT-SHM pool")
  let slots := segments.map fun s => Slot.mk s .fresh
  if ok : slots.length ≤ maxSegments ∧
      (slots.length * (4*w*h) ≤ 4 * lim.side * lim.side ∧ slots.length * (4*w*h) < 2147483648) ∧
      (slots.map Slot.segment).Nodup ∧ ∀ s ∈ slots, s.segment ≠ 0 then
    return ⟨ext,4*w*h,slots,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩
  else throw (.invalidArgument "MIT-SHM pool over budget")

/-- Change phases only. Identifiers, their order and the segment size never change. -/
def Pool.update (p : Pool lim) (f : Slot → Phase) : Pool lim :=
  ⟨p.ext,p.bytes,p.slots.map fun s => {s with phase := f s},by simpa using p.count,
    by simpa using p.budget,by
      have := p.distinct
      rw [List.map_map]
      exact this,by
      intro s hs
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
      exact p.nonzero x hx⟩

/-- Record the serial of a segment's attach request. -/
def Pool.attach (p : Pool lim) (segment : UInt32) (serial : Nat) : Pool lim :=
  p.update fun s => if s.segment = segment ∧ s.phase = .fresh then .attaching serial else s.phase

/-- True if one of the pool's outstanding requests has this serial. -/
def Slot.awaits (s : Slot) (serial : Nat) : Bool :=
  match s.phase with
  | .attaching n | .busy n _ => n == serial
  | _ => false

/-- Take note of a reply or error for the request `serial`. An answer proves that the server
has executed every earlier request without an error. None means that the server refused one
of ours: drop the pool and present with PutImage. -/
def Pool.response (p : Pool lim) (serial : Nat) (failed : Bool) : Option (Pool lim) :=
  if failed && p.slots.any (·.awaits serial) then none
  else some <| p.update fun s =>
    match s.phase with
    | .attaching n => if n ≤ serial then .free else s.phase
    | phase => phase

/-- One planned transfer. The host keeps its mappings in slot order. -/
structure Upload where
  slot : Nat
  bytes : ByteArray
  put : Put

/-- First byte to write in the segment. -/
def Upload.offset (u : Upload) : Nat := u.put.offset.toNat

/-- The request to send after the bytes are in the segment. -/
def Upload.request (u : Upload) : Operation := .putImage u.put

/-- The transfer is valid for PutImage, fits the segment and has wire coordinates. -/
def Fits (bytes : Nat) (t : Present.Target) (op : PresentOp) : Prop :=
  Present.Compatible t op ∧ op.bytes.size ≤ bytes ∧
  0 < op.rect.width.toNat ∧ op.rect.width.toNat < 65536 ∧
  0 < op.rect.height.toNat ∧ op.rect.height.toNat < 65536 ∧
  -32768 ≤ op.rect.x0 ∧ op.rect.x0 < 32768 ∧ -32768 ≤ op.rect.y0 ∧ op.rect.y0 < 32768

private instance (bytes : Nat) (t : Present.Target) (op : PresentOp) :
    Decidable (Fits bytes t op) := by
  unfold Fits Present.Compatible
  infer_instance

/-- The rows are packed from byte zero, so the segment's image is the rectangle itself. -/
def putOf (t : Present.Target) (op : PresentOp) (segment : UInt32) : Put where
  drawable := t.drawable
  gc := t.gc
  totalWidth := op.rect.width.toNat.toUInt16
  totalHeight := op.rect.height.toNat.toUInt16
  width := op.rect.width.toNat.toUInt16
  height := op.rect.height.toNat.toUInt16
  x := op.rect.x0.toInt16
  y := op.rect.y0.toInt16
  depth := t.depth
  segment := segment

/-- Choose a free segment for one native upload. None means that PutImage must carry it. -/
def Pool.plan (p : Pool lim) (t : Present.Target) (op : PresentOp) : Option Upload :=
  if Fits p.bytes t op then
    match p.slots.findIdx? (·.phase == .free) with
    | none => none
    | some i => match p.slots[i]? with
      | none => none
      | some s => some ⟨i,op.bytes,putOf t op s.segment⟩
  else none

/-- The put entered the output queue with this serial. The segment is now the server's. -/
def Pool.commit (p : Pool lim) (u : Upload) (serial : Nat) : Pool lim :=
  p.update fun s =>
    if s.segment = u.put.segment then .busy serial u.put.drawable else s.phase

/-- The slot that a completion with this serial releases: the same segment, busy with the
same request on the same drawable, from the offset that every plan uses. -/
def Slot.finishedBy (s : Slot) (c : Completion) (serial : Nat) : Bool :=
  s.segment == c.segment && s.phase == .busy serial c.drawable && c.offset == 0

/-- Take back a segment on its completion event. Every other event changes nothing. Pass
events before the sequence state moves past them, in stream order. -/
def Pool.observe (p : Pool lim) (seq : Sequence.State) (event : ServerEvent) : Pool lim :=
  match completion? p.ext event, Client.eventSerial seq event with
  | some c, some n => p.update fun s => if s.finishedBy c n then .free else s.phase
  | _, _ => p

/-- Requests that make the server forget the segments. It executes them in order, after any
put already queued, so they may follow at once. Then retire the identifiers and release the
mappings. After a refusal the connection's end does the same. -/
def Pool.detach (p : Pool lim) : List Operation :=
  (p.slots.filter (·.phase != .fresh)).map fun s => .detach s.segment

/-- Facts about a plan: the chosen slot is free and the request is the packed rectangle. -/
theorem Pool.plan_ok {p : Pool lim} {t : Present.Target} {op : PresentOp} {u : Upload}
    (h : p.plan t op = some u) :
    Fits p.bytes t op ∧ u.bytes = op.bytes ∧
    ∃ s, p.slots[u.slot]? = some s ∧ s.phase = .free ∧ u.put = putOf t op s.segment := by
  unfold plan at h
  split at h <;> try contradiction
  rename_i fits
  split at h <;> try contradiction
  rename_i i found
  split at h <;> try contradiction
  rename_i s slot
  cases h
  refine ⟨fits,rfl,s,slot,?_,rfl⟩
  obtain ⟨lt,free,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  rw [List.getElem?_eq_getElem lt,Option.some.injEq] at slot
  rw [← slot]
  simpa using free

/-- Two slots with one identifier are the same slot. -/
theorem Pool.unique (p : Pool lim) {a b : Slot} (ha : a ∈ p.slots) (hb : b ∈ p.slots)
    (h : a.segment = b.segment) : a = b := by
  have key (l : List Slot) (nd : (l.map Slot.segment).Nodup) (ha : a ∈ l) (hb : b ∈ l) :
      a = b := by
    induction l with
    | nil => simp at ha
    | cons x l ih =>
      rw [List.map_cons,List.nodup_cons] at nd
      rcases List.mem_cons.mp ha with rfl | ia <;> rcases List.mem_cons.mp hb with rfl | ib
      · rfl
      · exact absurd (List.mem_map.mpr ⟨b,ib,h.symm⟩) nd.1
      · exact absurd (List.mem_map.mpr ⟨a,ia,h⟩) nd.1
      · exact ih nd.2 ia ib
  exact key _ p.distinct ha hb

/-- A new pool has the requested size, and nothing in it can be written or sent. -/
theorem Pool.create_ok {ext : Extension} {w h : Nat} {segments : List UInt32}
    {p : Pool lim} (ok : Pool.create lim ext w h segments = .ok p) :
    p.ext = ext ∧ ext.valid ∧ p.bytes = 4*w*h ∧ p.slots.map Slot.segment = segments ∧
    ∀ s ∈ p.slots, s.phase = .fresh := by
  simp only [create,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i bad
  split at ok <;> try contradiction
  cases ok
  simp only [Bool.or_eq_true,not_or] at bad
  refine ⟨rfl,by simpa using bad.1.1.1,rfl,by simp [Function.comp_def],?_⟩
  intro s hs
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
  rfl

end LeanGtk.X11.Shm
