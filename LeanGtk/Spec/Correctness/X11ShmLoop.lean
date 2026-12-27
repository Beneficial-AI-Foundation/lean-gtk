import LeanGtk.Backend.X11.Windows
import LeanGtk.Spec.Correctness.X11Shm

/-! # Shared-memory presentation in the X11 loop (Plan.md §4.10 B-3, B-8, §4.3 R-10)

The loop holds one `Shm.Share` per window. Its constructor is private, so the functions in
`X11ShareRun` are the only ways to change one. As in `Spec.X11Shm`, the statements concern the
bytes handed to the host. The copy itself, and that the host makes it before it answers, are
tested by `scripts/test-shm.sh` and `Tests/X11/ShmLoop.lean`, not proved.
-/

namespace LeanGtk.Spec
open X11 X11.Wire X11.Shm

/-- Every history of one window's shared memory, in any order of calls and with arbitrary
events, with the puts to its present segments that the server has not completed. Segments that
were given up leave the list: the host closes them and no later copy can name them. -/
inductive X11ShareRun (lim : Limits) : Share lim → List (UInt32 × Nat) → Prop
  | empty : X11ShareRun lim .empty []
  | frame {s : Share lim} {reading : List (UInt32 × Nat)} (run : X11ShareRun lim s reading)
      (w h : Nat) : X11ShareRun lim (s.frame w h).1
        (if (s.frame w h).1.pool.isSome then reading else [])
  | attach {s : Share lim} {reading : List (UInt32 × Nat)} (run : X11ShareRun lim s reading)
      {p : Pool lim} (handles : List Ids.Handle) (fresh : X11ShmRun lim p []) :
      X11ShareRun lim (s.attach p handles) reading
  | plan {s t : Share lim} {reading : List (UInt32 × Nat)} (run : X11ShareRun lim s reading)
      {target : Present.Target} {ops : List PresentOp} {us : List Upload}
      (ok : s.plan target ops = some (t,us)) : X11ShareRun lim t reading
  | put {s t : Share lim} {reading : List (UInt32 × Nat)} (run : X11ShareRun lim s reading)
      {put : Put} {serial : Nat} (ok : s.put put serial = .ok t) :
      X11ShareRun lim t ((put.segment,serial) :: reading)
  | refuse {s : Share lim} {reading : List (UInt32 × Nat)} (run : X11ShareRun lim s reading) :
      X11ShareRun lim s.refuse reading
  | abandon {s : Share lim} {reading : List (UInt32 × Nat)} (run : X11ShareRun lim s reading) :
      X11ShareRun lim s.abandon reading
  | response {s : Share lim} {reading : List (UInt32 × Nat)} (run : X11ShareRun lim s reading)
      (serial : Nat) (failed : Bool) : X11ShareRun lim (s.response serial failed) reading
  | event {s : Share lim} {reading rest : List (UInt32 × Nat)} (run : X11ShareRun lim s reading)
      (seq : Sequence.State) (event : ServerEvent)
      (still : ∀ r ∈ rest, r ∈ reading ∧
        ∀ p, s.pool = some p → ¬ X11ShmDone p.ext seq event r) :
      X11ShareRun lim (s.observe seq event) rest

/-- PRIMARY SPEC
B-8. From the moment the loop plans a frame until its last put is sent, no segment that the
frame writes is named by a put that the server has not completed, whatever events and answers
arrive in between. The uploads of one frame use different segments, and every plan is made of
exactly the uploads that are then pending. -/
def x11_shm_loop_idle : Prop :=
  ∀ (lim : Limits) (s : Share lim) (reading : List (UInt32 × Nat)), X11ShareRun lim s reading →
    (∀ u ∈ s.pending, ∀ r ∈ reading, r.1 ≠ u.fill.segment) ∧
    (s.pending.map fun u => u.fill.segment).Nodup ∧
    ∀ (t : Share lim) (target : Present.Target) (ops : List PresentOp) (us : List Upload),
      s.plan target ops = some (t,us) → t.pending = us ∧ s.pending = []

/-- Model of the server executing PutImage requests that the client encodes in order. -/
def x11Reference (lim : Limits) (caps : Request.Caps) (requests : List GraphicsRequest)
    (screen : X11Screen) : X11Screen :=
  requests.foldl (fun screen r => match r.encode lim caps with
    | .ok b => x11PutImage lim caps screen b
    | .error _ => screen) screen

/-- PRIMARY SPEC
B-8 with R-10. For a frame that the loop sends through segments: if each segment holds the
bytes handed to the copy, the server's picture after the ShmPutImage packets equals its picture
after the PutImage requests that the loop would have sent, for every earlier picture. -/
def x11_shm_loop_pixels : Prop :=
  ∀ (lim : Limits) (s t : Share lim) (p : Pool lim) (target : Present.Target)
    (ops : Array PresentOp) (us : List Upload) (packets : List ByteArray) (pending : Nat)
    (requests : List GraphicsRequest) (memory : UInt32 → ByteArray) (screen : X11Screen),
    s.pool = some p → s.plan target ops.toList = some (t,us) →
    us.mapM (fun u => u.request.encode lim target.caps p.ext) = .ok packets →
    Session.frameRequests lim target pending ops = .ok requests →
    (∀ u ∈ us, X11ShmHolds (memory u.put.segment) u) →
    packets.foldl (x11ShmPutImage lim target.caps p.ext memory) screen =
      x11Reference lim target.caps requests screen

/-- PRIMARY SPEC
B-8. Without the host's grant, without the extension, or after a refusal, a frame is submitted
exactly as the reference path does, and no segment is requested. -/
def x11_shm_loop_reference : Prop :=
  ∀ (lim : Limits) (s : MultiSession.State lim) (o : WindowRoster.Owner) (ops : Array PresentOp),
    (s.sharing = false ∨ s.client.shm.extension? = none) →
      s.prepare o ops = (s.present o ops).map (·,none) ∧ s.attachable? = none

/-- PRIMARY SPEC
B-8. A frame that the session hands out for copying was planned as a whole by that window's
own share, for its own drawable and graphics context, and contains the submitted operations. -/
def x11_shm_loop_frame : Prop :=
  ∀ (lim : Limits) (s t : MultiSession.State lim) (o : WindowRoster.Owner)
    (ops : Array PresentOp) (f : Shm.Frame WindowRoster.Owner), s.prepare o ops = .ok (t,some f) →
    f.owner = o ∧ f.ops = ops ∧
    ∃ (slot : MultiSession.Slot) (share next : Share lim),
      s.lookup o = some slot ∧ t.shares.lookup o = some next ∧
      share.plan (.ofChoice s.client.choice s.client.caps slot.window.id slot.gc.id) ops.toList =
        some (next,f.uploads)

/-- PRIMARY SPEC
B-3. The receiver of the loop differs from the ordinary one only after an error whose request
had the major opcode of the negotiated MIT-SHM extension. Every other error, and every loss of
a resource, still closes the connection here. `x11_peer_error_only` has the one further exception,
which the loop adds around this receiver. -/
def x11_shm_loop_errors : Prop :=
  ∀ (lim : Limits) (s t : Client.State lim) (r next : Bytes.Reader) (msg : Client.Message),
    s.receiveShared r = .ok (.ready t msg next) →
    ∃ u, s.receiveSettings r = .ok (.ready u msg next) ∧ t = {u with closed := t.closed} ∧
      (t.closed = u.closed ∨ (u.closed = true ∧ ∃ d err ext, msg = .response d ∧
        d.response = .error err ∧ s.shm.extension? = some ext ∧ d.entry.opcode = ext.opcode))

/-- PRIMARY SPEC
B-3, B-8. After any server error the connection is closed, or shared memory is over and the
next frame uses PutImage. -/
def x11_shm_loop_refused : Prop :=
  ∀ (lim : Limits) (s t : MultiSession.State lim) (r next : Bytes.Reader)
    (d : Sequence.Delivery) (batches : List MultiSession.Batch) (err : ServerError),
    d.response = .error err → s.receiveBatches r = .ok (.ready t (.response d) batches next) →
    t.client.closed = true ∨ t.sharing = false

end LeanGtk.Spec
