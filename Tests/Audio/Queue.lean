import LeanGtk.Audio.Queue
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Sound queue suite (task 20.7; Plan.md §4.15 M-5, §5.10)

Random histories of the bounded frame queue against a model written here on plain lists of
frame numbers, for each overflow policy, layout and format; fixed examples for every policy,
for padding and for the counters; and a full-size queue filled and emptied one frame at a
time, which would take minutes if a write or a take copied the queue. The properties are
proved in `LeanGtk/Proofs/Stability/AudioQueue.lean`; these tests run the compiled code.
-/

namespace Tests.Audio.Queue

open LeanGtk LeanGtk.Audio Tests.Kit

/-- A spec from a layout and a format. -/
def mkSpec (stereo s16 : Bool) : Audio.Spec :=
  { rate := 48000, channels := if stereo then .stereo else .mono
    format := if s16 then .s16le else .u8 }

/-- The bytes of frame number `i`: distinct for neighbouring numbers and never silence. -/
def frameBytesOf (s : Audio.Spec) (i : Nat) : List UInt8 :=
  (List.range s.frameBytes).map fun k => UInt8.ofNat (1 + (i * 5 + k) % 127)

/-- `n` frames of silence, byte by byte, written out independently of the library. -/
def silentBytes (s : Audio.Spec) (n : Nat) : List UInt8 :=
  List.replicate (n * s.frameBytes) (if s.format == .u8 then 128 else 0)

/-- The buffer of the frames numbered `start … start + n - 1`, with its format. -/
def numbered (s : Audio.Spec) (start n : Nat) : { p : Pcm // p.spec = s } :=
  let b := ((List.range n).flatMap fun i => frameBytesOf s (start + i)).toByteArray
  if h : s.WholeFrames b.size then ⟨⟨s, b, h⟩, rfl⟩ else ⟨Pcm.empty s, rfl⟩

/-- The model: numbers of the queued frames and the counters. -/
structure Model where
  /-- The numbers of the queued frames, oldest first. -/
  queued : List Nat := []
  /-- Frames written. -/
  accepted : Nat := 0
  /-- Frames delivered. -/
  delivered : Nat := 0
  /-- Frames dropped. -/
  dropped : Nat := 0
  /-- Short demands. -/
  underruns : Nat := 0

/-- Drop from the front, one at a time, until at most `cap` are left. -/
def trimFront (cap : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if xs.length + 1 ≤ cap then x :: xs else trimFront cap xs

/-- The model of a write of `n` frames. -/
def Model.write (m : Model) (policy : Overflow) (cap n : Nat) : Model :=
  let new := (List.range n).map (m.accepted + ·)
  let kept :=
    if m.queued.length + n ≤ cap then m.queued ++ new
    else match policy with
      | .dropNewest => m.queued ++ new.take (cap - m.queued.length)
      | .dropOldest => trimFront cap (m.queued ++ new)
      | .flush => trimFront cap new
  { m with
    queued := kept, accepted := m.accepted + n
    dropped := m.dropped + (m.queued.length + n - kept.length) }

/-- The model of giving out up to `n` frames. -/
def Model.deliver (m : Model) (n : Nat) : Model :=
  { m with queued := m.queued.drop n, delivered := m.delivered + min n m.queued.length }

/-- The bytes of numbered frames. -/
def bytesOfNumbers (s : Audio.Spec) (xs : List Nat) : List UInt8 := xs.flatMap (frameBytesOf s)

/-- Does the queue agree with the model, within its bounds? -/
def agrees {lim : Limits} {s : Audio.Spec} (q : Audio.Queue lim s) (m : Model) : Bool :=
  q.contents == m.queued.map (frameBytesOf s) && q.queued == m.queued.length &&
    q.free == q.cap - m.queued.length &&
    q.accepted == m.accepted && q.delivered == m.delivered && q.dropped == m.dropped &&
    q.underruns == m.underruns &&
    q.accepted == q.delivered + q.queued + q.dropped && q.queued ≤ q.cap &&
    q.chunkCount ≤ q.queued && q.heldBytes ≤ (q.queued + q.cap) * s.frameBytes

/-- Run raw operations (kind, amount) on the queue and the model; `false` at the first
disagreement in the output or the state. -/
def runBoth {lim : Limits} {s : Audio.Spec} :
    Audio.Queue lim s → Model → List (Nat × Nat) → Bool
  | q, m, [] => agrees q m
  | q, m, (kind, n) :: ops =>
    agrees q m &&
      match kind with
      | 0 | 1 | 2 | 3 =>
        let p := numbered s m.accepted n
        runBoth (q.write p.1 p.2) (m.write q.policy q.cap n) ops
      | 4 | 5 =>
        let (p, q') := q.take n
        p.spec == s && p.bytes.toList == bytesOfNumbers s (m.queued.take n) &&
          runBoth q' (m.deliver n) ops
      | 6 | 7 =>
        let (p, q') := q.demand n
        let missing := n - m.queued.length
        let m' := m.deliver n
        p.spec == s && p.frames == n &&
          p.bytes.toList == bytesOfNumbers s (m.queued.take n) ++ silentBytes s missing &&
          runBoth q' { m' with underruns := m'.underruns + if missing == 0 then 0 else 1 } ops
      | _ =>
        runBoth q.flush { m with queued := [], dropped := m.dropped + m.queued.length } ops

/-- A policy from a number. -/
def policyOf : Nat → Overflow
  | 0 => .dropNewest
  | 1 => .dropOldest
  | _ => .flush

/-- One random history: policy, layout and format, cap, operations. -/
def runCase (policy : Nat) (st s16 : Bool) (cap : Nat) (ops : List (Nat × Nat)) : Bool :=
  match Audio.Queue.create Limits.default (mkSpec st s16) (cap + 1) (policyOf policy) with
  | .ok q => runBoth q {} ops
  | .error _ => false

/-- Property checks, `trials` trials each. -/
def props (trials : Nat := 150) : IO Nat := do
  let mut fails := 0
  for policy in [0, 1, 2] do
    fails := fails + (← check s!"{repr (policyOf policy)}: every history agrees with the model"
      (Gen.pair (Gen.pair (Gen.pair Gen.bool Gen.bool) (Gen.nat 11))
        (Gen.listOf 40 (Gen.pair (Gen.nat 8) (Gen.nat 7))))
      (fun (((st, s16), cap), ops) => runCase policy st s16 cap ops)
      (trials := trials))
    -- Writes far above the cap, and small ones between them.
    fails := fails + (← check s!"{repr (policyOf policy)}: large writes agree with the model"
      (Gen.pair (Gen.nat 5) (Gen.listOf 16 (Gen.pair (Gen.nat 8) (Gen.nat 30))))
      (fun (cap, ops) => runCase policy false true cap ops)
      (trials := trials))
  return fails

/-- A mono unsigned 8-bit buffer of the given bytes. -/
def u8 (xs : List Nat) : { p : Pcm // p.spec = mkSpec false false } :=
  let b := (xs.map UInt8.ofNat).toByteArray
  if h : (mkSpec false false).WholeFrames b.size then ⟨⟨_, b, h⟩, rfl⟩ else ⟨Pcm.empty _, rfl⟩

/-- The bytes of a buffer as numbers. -/
def nats (p : Pcm) : List Nat := p.bytes.toList.map UInt8.toNat

/-- Queued bytes and the counters accepted, delivered, dropped, underruns. -/
def view {lim : Limits} {s : Audio.Spec} (q : Audio.Queue lim s) : List Nat × List Nat :=
  (q.contents.flatten.map UInt8.toNat, [q.accepted, q.delivered, q.dropped, q.underruns])

/-- The state after writing the given buffers to a new mono unsigned 8-bit queue. -/
def afterWrites (policy : Overflow) (cap : Nat) (ws : List (List Nat)) :
    Option (List Nat × List Nat) :=
  (Audio.Queue.create Limits.default (mkSpec false false) cap policy).toOption.map fun q =>
    view (ws.foldl (fun q w => q.write (u8 w).1 (u8 w).2) q)

/-- Is the result exactly this limit error? -/
def refused {lim : Limits} {s : Audio.Spec} (r : Result (Audio.Queue lim s)) (e : Error) :
    Bool :=
  match r with
  | .error e' => e' == e
  | .ok _ => false

/-- Fixed examples. -/
def examples : IO Nat := do
  let mut fails := 0
  let s := mkSpec false false
  let lim := Limits.default
  -- The checked constructor.
  fails := fails + (← expect "a cap of 0 is refused, 1 and the limit are accepted"
    (!(Audio.Queue.create lim s 0 .flush).isOk && (Audio.Queue.create lim s 1 .flush).isOk &&
      (Audio.Queue.create lim s lim.audioQueue .flush).isOk))
  fails := fails + (← expect "a cap above the limit is a limit error"
    (refused (Audio.Queue.create lim s (lim.audioQueue + 1) .flush)
      (.limitExceeded .audioQueue (lim.audioQueue + 1) lim.audioQueue)))
  -- Exactly full is not an overflow.
  for p in [Overflow.dropNewest, .dropOldest, .flush] do
    fails := fails + (← expect s!"{repr p}: a write that just fits is kept whole"
      (afterWrites p 5 [[1, 2], [3, 4, 5]] == some ([1, 2, 3, 4, 5], [5, 0, 0, 0])))
  -- Three queued, three written, room for five.
  fails := fails + (← expect "dropNewest keeps the queue and fills the free space"
    (afterWrites .dropNewest 5 [[1, 2, 3], [4, 5, 6]] == some ([1, 2, 3, 4, 5], [6, 0, 1, 0])))
  fails := fails + (← expect "dropOldest loses the oldest frame"
    (afterWrites .dropOldest 5 [[1, 2, 3], [4, 5, 6]] == some ([2, 3, 4, 5, 6], [6, 0, 1, 0])))
  fails := fails + (← expect "flush loses the queue and takes the write"
    (afterWrites .flush 5 [[1, 2, 3], [4, 5, 6]] == some ([4, 5, 6], [6, 0, 3, 0])))
  -- One write larger than the cap.
  fails := fails + (← expect "dropNewest: a write above the cap keeps its first frames"
    (afterWrites .dropNewest 3 [[9], [1, 2, 3, 4, 5]] == some ([9, 1, 2], [6, 0, 3, 0])))
  fails := fails + (← expect "dropOldest: a write above the cap keeps its newest frames"
    (afterWrites .dropOldest 3 [[9], [1, 2, 3, 4, 5]] == some ([3, 4, 5], [6, 0, 3, 0])))
  fails := fails + (← expect "flush: a write above the cap keeps its newest frames"
    (afterWrites .flush 3 [[9], [1, 2, 3, 4, 5]] == some ([3, 4, 5], [6, 0, 3, 0])))
  -- Reading.
  match Audio.Queue.create lim s 8 .flush with
  | .error _ => fails := fails + (← expect "a queue of 8 frames can be created" false)
  | .ok q0 =>
    let (p, q) := q0.demand 0
    fails := fails + (← expect "a demand for 0 frames is no underrun"
      (nats p == [] && view q == ([], [0, 0, 0, 0])))
    let (p, q) := q0.demand 3
    fails := fails + (← expect "a demand on a queue never written is silence and one underrun"
      (nats p == [128, 128, 128] && view q == ([], [0, 0, 0, 1])))
    let (p, q) := q0.take 3
    fails := fails + (← expect "a take from an empty queue is empty and no underrun"
      (nats p == [] && view q == ([], [0, 0, 0, 0])))
    let q1 := (q0.write (u8 [1, 2, 3]).1 (u8 [1, 2, 3]).2).write (u8 [4, 5]).1 (u8 [4, 5]).2
    let (p, q) := q1.take 4
    fails := fails + (← expect "a take crosses buffers and leaves the rest"
      (nats p == [1, 2, 3, 4] && view q == ([5], [5, 4, 0, 0]) && q.free == 7))
    let (p, q) := q1.demand 5
    fails := fails + (← expect "a demand for exactly what is queued is no underrun"
      (nats p == [1, 2, 3, 4, 5] && view q == ([], [5, 5, 0, 0]) && q.chunkCount == 0 &&
        q.heldBytes == 0))
    let (p, q) := q1.demand 7
    fails := fails + (← expect "a demand for more is padded and counted once"
      (nats p == [1, 2, 3, 4, 5, 128, 128] && view q == ([], [5, 5, 0, 1])))
    fails := fails + (← expect "a flush counts the queued frames as dropped"
      (view (q1.take 1).2.flush == ([], [5, 1, 4, 0])))
    let q := (List.range 1000).foldl (fun q _ => q.write (u8 []).1 (u8 []).2) q1
    fails := fails + (← expect "empty writes store nothing"
      (q.chunkCount == 2 && view q == view q1))
  -- Signed 16-bit silence is zero bytes, two samples to a stereo frame.
  let st := mkSpec true true
  fails := fails + (← expect "stereo s16le: silence is four zero bytes a frame"
    ((Audio.Queue.create lim st 8 .flush).toOption.map (fun q => nats (q.demand 2).1) ==
      some [0, 0, 0, 0, 0, 0, 0, 0]))
  return fails

/-- Write `n` single frames. -/
def fillOnes {lim : Limits} {s : Audio.Spec} (p : Pcm) (h : p.spec = s) (n : Nat)
    (q : Audio.Queue lim s) : Audio.Queue lim s :=
  n.fold (fun _ _ q => q.write p h) q

/-- Demand `n` single frames; count the ones that are the byte `b`. -/
def drainOnes {lim : Limits} {s : Audio.Spec} (b : UInt8) (n : Nat) (q : Audio.Queue lim s) :
    Nat × Audio.Queue lim s :=
  n.fold (fun _ _ (k, q) =>
    let (p, q) := q.demand 1
    (if p.bytes.toList == [b] then k + 1 else k, q)) (0, q)

/-- A queue at the default limit, one frame at a time: cost per operation, stack depth. -/
def fullSize (cap : Nat := Limits.default.audioQueue) : IO Nat := do
  let mut fails := 0
  let one := u8 [7]
  match Audio.Queue.create Limits.default (mkSpec false false) cap .dropOldest with
  | .error _ => fails := fails + (← expect "the full-size queue can be created" false)
  | .ok q =>
    let q := fillOnes one.1 one.2 (cap + 1000) q
    fails := fails + (← expect "full size: one buffer a frame, the oldest dropped"
      (q.queued == cap && q.chunkCount == cap && q.dropped == 1000 && q.heldBytes == cap))
    let (p, rest) := q.take cap
    fails := fails + (← expect "full size: one take of everything"
      (p.frames == cap && rest.queued == 0 && p.bytes.foldl (fun n b => n + b.toNat) 0 == 7 * cap))
    let (k, q) := drainOnes 7 (cap + 1) q
    fails := fails + (← expect "full size: emptied one frame at a time, then one underrun"
      (k == cap && q.queued == 0 && q.delivered == cap && q.underruns == 1))
    -- One large buffer read in small pieces is not copied again for each piece.
    let q := q.write (Pcm.silence _ cap) rfl
    let (k, q) := drainOnes 128 cap q
    fails := fails + (← expect "full size: one large buffer read a frame at a time"
      (k == cap && q.queued == 0 && q.underruns == 1))
  return fails

/-- The sound queue suite. -/
def suite : Suite where
  name := "audio.queue"
  run := do
    return (← props) + (← examples) + (← fullSize)

end Tests.Audio.Queue
