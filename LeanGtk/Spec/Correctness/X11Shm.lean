import LeanGtk.Backend.X11.Shm

/-! # Shared-memory presentation contracts (Plan.md §4.10 B-1, B-2, B-8, §4.3 R-10)

The statements about memory concern the bytes handed to the C shim. That the shim copies
exactly these bytes, and that the server reads the memory it was given, is tested by
`scripts/test-shm.sh`, not proved.
-/

namespace LeanGtk.Spec
open X11 X11.Wire X11.Shm

/-- What the server shows: byte `k` of the pixel at a position of a drawable. -/
abbrev X11Screen := UInt32 → Int → Int → Fin 4 → UInt8

/-- Replace a rectangle of one drawable. The source is read by column, row and byte. -/
def x11Blit (d : UInt32) (x y : Int) (w h : Nat) (src : Nat → Nat → Fin 4 → UInt8)
    (screen : X11Screen) : X11Screen := fun d' px py k =>
  if d' = d ∧ x ≤ px ∧ px < x + w ∧ y ≤ py ∧ py < y + h then
    src (px - x).toNat (py - y).toNat k
  else screen d' px py k

/-- Model of the server executing the bytes of one PutImage packet. -/
def x11PutImage (lim : Limits) (caps : Request.Caps) (screen : X11Screen) (b : ByteArray) :
    X11Screen :=
  match GraphicsRequest.decode lim caps b with
  | .ok (.putImage _ d _ w h x y _ _ pixels) =>
    x11Blit d x.toInt y.toInt w.toNat h.toNat
      (fun i j k => Buf.rd pixels (4 * (j * w.toNat + i) + k)) screen
  | _ => screen

/-- Model of the server executing the bytes of one ShmPutImage packet, reading `memory`. -/
def x11ShmPutImage (lim : Limits) (caps : Request.Caps) (ext : Extension)
    (memory : UInt32 → ByteArray) (screen : X11Screen) (b : ByteArray) : X11Screen :=
  match Operation.decode lim caps ext b with
  | .ok (.putImage p) =>
    x11Blit p.drawable p.x.toInt p.y.toInt p.width.toNat p.height.toNat
      (fun i j k => Buf.rd (memory p.segment)
        (p.offset.toNat + 4 * ((p.srcY.toNat + j) * p.totalWidth.toNat + (p.srcX.toNat + i)) + k))
      screen
  | _ => screen

/-- The upload's bytes are in the segment at the upload's offset. This is what the copy
establishes, and it holds until the server has finished if nobody writes in between. -/
def X11ShmHolds (memory : ByteArray) (u : Upload) : Prop :=
  ∀ i, i < u.bytes.size → Buf.rd memory (u.offset + i) = Buf.rd u.bytes i

/-- The event is a real completion of exactly this put, given as segment and serial. -/
def X11ShmDone (ext : Extension) (seq : Sequence.State) (event : ServerEvent)
    (put : UInt32 × Nat) : Prop :=
  Client.eventSerial seq event = some put.2 ∧
    ∃ c, completion? ext event = some c ∧ c.segment = put.1

/-- Every history of a pool, with the puts that the server may still be reading. Events are
arbitrary: they may be forged, repeated, late or for something else. A put leaves the list
only when its own completion arrives. -/
inductive X11ShmRun (lim : Limits) : Pool lim → List (UInt32 × Nat) → Prop
  | create {ext : Extension} {w h : Nat} {segments : List UInt32} {p : Pool lim}
      (ok : Pool.create lim ext w h segments = .ok p) : X11ShmRun lim p []
  | attach {p : Pool lim} {reading : List (UInt32 × Nat)} (run : X11ShmRun lim p reading)
      (segment : UInt32) (serial : Nat) : X11ShmRun lim (p.attach segment serial) reading
  | response {p q : Pool lim} {reading : List (UInt32 × Nat)} (run : X11ShmRun lim p reading)
      (serial : Nat) (failed : Bool) (ok : p.response serial failed = some q) :
      X11ShmRun lim q reading
  | put {p : Pool lim} {reading : List (UInt32 × Nat)} (run : X11ShmRun lim p reading)
      {t : Present.Target} {op : PresentOp} {u : Upload} (serial : Nat)
      (ok : p.plan t op = some u) :
      X11ShmRun lim (p.commit u serial) ((u.put.segment,serial) :: reading)
  | event {p : Pool lim} {reading rest : List (UInt32 × Nat)} (run : X11ShmRun lim p reading)
      (seq : Sequence.State) (event : ServerEvent)
      (still : ∀ r ∈ rest, r ∈ reading ∧ ¬ X11ShmDone p.ext seq event r) :
      X11ShmRun lim (p.observe seq event) rest

/-- PRIMARY SPEC
B-8. A segment offered for writing is never one that the server may still be reading,
whatever events arrive. So the client never changes bytes under a transfer. -/
def x11_shm_idle : Prop :=
  ∀ (lim : Limits) (p : Pool lim) (reading : List (UInt32 × Nat)), X11ShmRun lim p reading →
    ∀ (t : Present.Target) (op : PresentOp) (u : Upload), p.plan t op = some u →
      ∀ r ∈ reading, r.1 ≠ u.put.segment

/-- PRIMARY SPEC
B-8 with R-10. If the segment holds the bytes handed to the copy, the server's picture after
one ShmPutImage equals its picture after all the PutImage packets for the same upload, for
every earlier picture. Both sides are read back from the packets' own bytes. -/
def x11_shm_pixels : Prop :=
  ∀ (lim : Limits) (p : Pool lim) (t : Present.Target) (op : PresentOp) (u : Upload)
    (packet : ByteArray) (cs : Array Present.Chunk) (memory : UInt32 → ByteArray)
    (screen : X11Screen),
    p.plan t op = some u → u.request.encode lim t.caps p.ext = .ok packet →
    Present.encode lim t op = .ok cs → X11ShmHolds (memory u.put.segment) u →
    x11ShmPutImage lim t.caps p.ext memory screen packet =
      cs.foldl (fun screen c => x11PutImage lim t.caps screen c.packet) screen

/-- PRIMARY SPEC
B-8. The bytes written for an upload and the bytes that its request names lie inside the
segment. For the damage of a frame the destination lies inside the window's surface. -/
def x11_shm_bounds : Prop :=
  ∀ (lim : Limits) (p : Pool lim) (t : Present.Target) (op : PresentOp) (u : Upload),
    p.plan t op = some u →
    u.request.valid ∧ u.offset + u.bytes.size ≤ p.bytes ∧
    u.offset + 4 * u.put.totalWidth.toNat * u.put.totalHeight.toNat ≤ p.bytes ∧
    (∀ (s : Surface) (d : Damage), op ∈ Presentation.upload t.format s d →
      0 ≤ u.put.x.toInt ∧ u.put.x.toInt + u.put.width.toNat ≤ s.w ∧
      0 ≤ u.put.y.toInt ∧ u.put.y.toInt + u.put.height.toNat ≤ s.h)

/-- PRIMARY SPEC
B-6, B-8. An event changes at most one kind of slot: one that is busy with the same segment,
drawable and request serial as a real completion event, which becomes free. All other slots,
and the whole pool for any synthetic event, stay as they were. -/
def x11_shm_completion : Prop :=
  ∀ (lim : Limits) (p : Pool lim) (seq : Sequence.State) (event : ServerEvent),
    (event.sent → p.observe seq event = p) ∧
    ∀ (i : Nat) (s : Slot), p.slots[i]? = some s →
      (p.observe seq event).slots[i]? = some s ∨
      ((p.observe seq event).slots[i]? = some ⟨s.segment,.free⟩ ∧
        ∃ c n, completion? p.ext event = some c ∧ Client.eventSerial seq event = some n ∧
          c.segment = s.segment ∧ s.phase = .busy n c.drawable)

/-- PRIMARY SPEC
B-1. A pool has at most three segments. Together they are no larger than one surface of the
largest permitted side, and stay below 2³¹ bytes. No two slots share an identifier. -/
def x11_shm_budget : Prop :=
  ∀ (lim : Limits) (p : Pool lim),
    p.slots.length ≤ maxSegments ∧ p.slots.length * p.bytes ≤ 4 * lim.side * lim.side ∧
    p.slots.length * p.bytes < 2^31 ∧ (p.slots.map Slot.segment).Nodup

/-- PRIMARY SPEC
B-2. Every encoded MIT-SHM request has the negotiated major opcode, its minor opcode, an
exact length, and is recovered from its bytes by the model of the server's decoder. -/
def x11_shm_requests : Prop :=
  ∀ (lim : Limits) (caps : Request.Caps) (e : Extension) (op : Operation) (b : ByteArray),
    op.encode lim caps e = .ok b →
    b[0]? = some e.opcode ∧ b[1]? = some op.minor ∧ b.size ≤ lim.displayReply ∧
    (op.fields e.opcode).WireLaw lim caps b ∧ Operation.decode lim caps e b = .ok op

/-- PRIMARY SPEC
B-1, B-6. Reading a version reply consumes exactly one 32-byte packet, and the version and
completion decoders recover every value from the layout that the server writes. -/
def x11_shm_replies : Prop :=
  (∀ (lim : Limits) (n : UInt16) (r s : Bytes.Reader) (v : Version),
    readVersion lim n r = .ok (v,s) → r.Step 32 s ∧ s.remaining < r.remaining) ∧
  (∀ v : Version, ∃ s, replyBody v.sharedPixmaps (.ofBytes v.body.bytes) = .ok (v,s) ∧
    s.remaining = 0) ∧
  (∀ (e : Extension) (c : Completion) (detail : UInt8) (n : Option UInt16), e.valid →
    completion? e ⟨e.firstEvent,false,n,.unknown detail (c.body e)⟩ = some c)

/-- SECONDARY SPEC
B-8. A segment is offered only after the server answered a request at or after its attach:
a slot becomes free only from an attach that is no later than the answered serial, and an
error for one of the pool's own outstanding requests ends the pool. -/
def x11_shm_attached : Prop :=
  ∀ (lim : Limits) (p : Pool lim) (serial : Nat) (failed : Bool),
    ((failed ∧ ∃ s ∈ p.slots, s.awaits serial) → p.response serial failed = none) ∧
    ∀ q, p.response serial failed = some q → ∀ (i : Nat) (s : Slot), p.slots[i]? = some s →
      q.slots[i]? = some s ∨
      (q.slots[i]? = some ⟨s.segment,.free⟩ ∧ ∃ n, n ≤ serial ∧ s.phase = .attaching n)

end LeanGtk.Spec
