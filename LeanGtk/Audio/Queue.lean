import LeanGtk.Audio.Pcm

/-!
# The bounded frame queue of a stream (Plan.md §4.15 M-5, §5.10)

An app writes PCM buffers whenever it likes; a sound device takes frames at its own pace.
`Queue lim s` sits between them: whole frames of the format `s`, at most `Queue.cap` of them,
where the cap is positive and at most `lim.audioQueue`. It counts every frame, and its bounds
and its accounting are fields of the structure, so they hold of every value of the type.

**Counters.** `accepted`, `delivered`, `queued` and `dropped` count frames and always satisfy
`accepted = delivered + queued + dropped`. *Accepted* counts every frame handed to `write`,
including frames the overflow policy then drops. *Delivered* counts real frames given to the
device, never padding. `underruns` counts events, not frames.

**Overflow.** A write that fits is appended whole. One that would exceed the cap follows the
queue's `Overflow` policy (`Queue.keep` is the specification on lists):

* `dropNewest`: what is queued stays, the write fills the free space, its rest is dropped.
* `dropOldest`: the write is appended and the oldest frames are dropped until the cap holds.
* `flush`: every queued frame is dropped and the write is taken.

A single write larger than the cap keeps its first free-space frames under `dropNewest` and
its *newest* `cap` frames under the other two: they exist to bound latency, and the
newest frames are the ones the next write continues.

**Output.** `take` serves a device that grants credit: at most `n` frames, never padded, never
an underrun. `demand` serves a device that must be fed: exactly `n` frames, the missing ones
exact silence, and one underrun for each demand that asks for more than is queued. This is
literal: a demand on a queue that was never written is an underrun, and a demand for 0
frames never is. A stream that is not playing yet, or is paused, must not call `demand`.
`demand` allocates `n` frames, so its caller bounds `n`.

**Cost.** The frames are kept in the buffers they were written in, in two lists (oldest
first, newest first) with an offset into the oldest buffer. A write that fits copies
nothing; an overflowing one copies at most `cap` frames. A take copies the frames it returns
and visits the buffers it empties. Each buffer moves between the lists at most once, so many
small writes do not make the queue quadratic. No empty buffer is stored: there are never more
buffers than queued frames (`Queue.chunkCount_le`), and the bytes held are at most those of
`queued + cap` frames (`Queue.heldBytes_le`), the excess being the used part of the oldest
buffer. The costs in time are by construction and not proved.

**Proofs.** `Queue.contents` is the reference model, the plain list of queued frames, each as
its bytes (`framesOf`); every operation is proved against it. `Queue.History` runs a list of
operations and records all frames written and all real frames delivered;
`Queue.History.accounted` is M-5 over every such run.
-/

namespace LeanGtk.Audio

/-! ## Frames as lists of bytes -/

/-- Cut a list into pieces of `k` elements; a shorter tail is left out. A specification:
compiled code never runs it on a payload. -/
def cutEvery (k : Nat) (l : List UInt8) : List (List UInt8) :=
  (List.range (l.length / k)).map fun i => (l.drop (i * k)).take k

/-- The frames of a buffer in order, each as its bytes: the reference view of the queue. -/
def framesOf (p : Pcm) : List (List UInt8) := cutEvery p.spec.frameBytes p.bytes.data.toList

/-- One frame of silence as bytes: 128 throughout for `u8`, zeros for `s16le`. -/
def silentFrame (s : Spec) : List UInt8 := List.replicate s.frameBytes s.format.silenceByte

/-- Pieces of equal length: the first `n · k` elements are the first `n` pieces. -/
theorem take_flatten_uniform {k : Nat} (fs : List (List UInt8)) (h : ∀ f ∈ fs, f.length = k)
    (n : Nat) : fs.flatten.take (n * k) = (fs.take n).flatten := by
  induction fs generalizing n with
  | nil => simp
  | cons f fs ih =>
    have hf := h f (by simp)
    cases n with
    | zero => simp
    | succ n =>
      have e : (n + 1) * k = f.length + n * k := by rw [Nat.succ_mul, hf]; omega
      rw [List.flatten_cons, e, List.take_length_add_append,
        ih (fun g hg => h g (by simp [hg])), List.take_succ_cons, List.flatten_cons]

/-- Pieces of equal length: without the first `n · k` elements the pieces after the first `n`
remain. -/
theorem drop_flatten_uniform {k : Nat} (fs : List (List UInt8)) (h : ∀ f ∈ fs, f.length = k)
    (n : Nat) : fs.flatten.drop (n * k) = (fs.drop n).flatten := by
  induction fs generalizing n with
  | nil => simp
  | cons f fs ih =>
    have hf := h f (by simp)
    cases n with
    | zero => simp
    | succ n =>
      have e : (n + 1) * k = f.length + n * k := by rw [Nat.succ_mul, hf]; omega
      rw [List.flatten_cons, e, List.drop_length_add_append,
        ih (fun g hg => h g (by simp [hg])), List.drop_succ_cons]

/-- Pieces of equal length have that length times their number of elements. -/
theorem length_flatten_uniform {k : Nat} (fs : List (List UInt8))
    (h : ∀ f ∈ fs, f.length = k) : fs.flatten.length = fs.length * k := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    rw [List.flatten_cons, List.length_append, ih (fun g hg => h g (by simp [hg])),
      h f (by simp), List.length_cons, Nat.succ_mul]
    omega

/-- Cutting undoes joining. -/
theorem cutEvery_flatten {k : Nat} (hk : 0 < k) (fs : List (List UInt8))
    (h : ∀ f ∈ fs, f.length = k) : cutEvery k fs.flatten = fs := by
  unfold cutEvery
  rw [length_flatten_uniform fs h, Nat.mul_div_cancel _ hk]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range, drop_flatten_uniform fs h,
      List.drop_eq_getElem_cons h2, List.flatten_cons,
      ← h fs[i] (List.getElem_mem h2), List.take_left]

/-- Joining undoes cutting, when no tail was left out. -/
theorem flatten_cutEvery {k : Nat} (hk : 0 < k) (m : Nat) (l : List UInt8)
    (h : l.length = m * k) : (cutEvery k l).flatten = l := by
  unfold cutEvery
  rw [h, Nat.mul_div_cancel _ hk]
  clear hk
  induction m generalizing l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by simpa using h)
    simp [this]
  | succ m ih =>
    have h' : (l.drop k).length = m * k := by
      rw [List.length_drop, h, Nat.succ_mul]; omega
    have := ih (l.drop k) h'
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
    have e : ((fun i => (l.drop (i * k)).take k) ∘ Nat.succ) =
        fun i => ((l.drop k).drop (i * k)).take k := by
      funext i
      show (l.drop ((i + 1) * k)).take k = _
      rw [List.drop_drop, Nat.succ_mul, Nat.add_comm]
    rw [e, this]
    simp

/-- The frames of a buffer, joined, are its bytes. -/
theorem flatten_framesOf (p : Pcm) : (framesOf p).flatten = p.bytes.data.toList :=
  flatten_cutEvery p.spec.frameBytes_pos p.frames _ (by
    rw [length_data_toList, p.size_eq]; rfl)

/-- There are as many as `Pcm.frames` says. -/
@[simp] theorem length_framesOf (p : Pcm) : (framesOf p).length = p.frames := by
  unfold framesOf cutEvery
  rw [List.length_map, List.length_range, length_data_toList]
  rfl

/-- Every frame has `frameBytes` bytes. -/
theorem length_of_mem_framesOf {p : Pcm} {f : List UInt8} (h : f ∈ framesOf p) :
    f.length = p.spec.frameBytes := by
  unfold framesOf cutEvery at h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  rw [List.mem_range] at hi
  rw [List.length_take, List.length_drop]
  have h1 : (i + 1) * p.spec.frameBytes ≤ p.bytes.data.toList.length :=
    Nat.le_trans (Nat.mul_le_mul_right _ hi) (Nat.div_mul_le_self _ _)
  rw [Nat.succ_mul] at h1
  omega

/-- `framesOf` is the only way to cut the bytes into frames. -/
theorem framesOf_eq {p : Pcm} {fs : List (List UInt8)}
    (h : ∀ f ∈ fs, f.length = p.spec.frameBytes) (hb : p.bytes.data.toList = fs.flatten) :
    framesOf p = fs := by
  unfold framesOf
  rw [hb, cutEvery_flatten p.spec.frameBytes_pos fs h]

/-- The frames of a buffer after another are the frames of both. -/
theorem framesOf_append (p q : Pcm) (h : q.spec = p.spec) :
    framesOf (p.append q h) = framesOf p ++ framesOf q := by
  apply framesOf_eq
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact length_of_mem_framesOf (p := p) hf
    · rw [length_of_mem_framesOf hf, h]; rfl
  · show (p.bytes ++ q.bytes).data.toList = _
    rw [ByteArray.data_append, Array.toList_append, List.flatten_append, flatten_framesOf,
      flatten_framesOf]

/-- The frames of a slice are that slice of the frames. -/
theorem framesOf_extract (p : Pcm) (a b : Nat) :
    framesOf (p.extract a b) = ((framesOf p).drop a).take (b - a) := by
  apply framesOf_eq
  · intro f hf
    exact length_of_mem_framesOf (p := p) (List.mem_of_mem_drop (List.mem_of_mem_take hf))
  · show (p.bytes.extract (a * p.spec.frameBytes) (b * p.spec.frameBytes)).data.toList = _
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, ← Nat.sub_mul,
      ← flatten_framesOf, drop_flatten_uniform _ fun f hf => length_of_mem_framesOf hf,
      take_flatten_uniform _ fun f hf => length_of_mem_framesOf (List.mem_of_mem_drop hf)]

/-- The frames of the first `n` frames. -/
theorem framesOf_take (p : Pcm) (n : Nat) : framesOf (p.take n) = (framesOf p).take n := by
  unfold Pcm.take; rw [framesOf_extract]; simp

/-- The frames after the first `n`. -/
theorem framesOf_drop (p : Pcm) (n : Nat) : framesOf (p.drop n) = (framesOf p).drop n := by
  unfold Pcm.drop
  rw [framesOf_extract]
  apply List.take_of_length_le
  simp

/-- An empty buffer has no frames. -/
@[simp] theorem framesOf_empty (s : Spec) : framesOf (Pcm.empty s) = [] :=
  List.length_eq_zero_iff.mp (by simp)

/-- Silence is silent frames. -/
theorem framesOf_silence (s : Spec) (n : Nat) :
    framesOf (Pcm.silence s n) = List.replicate n (silentFrame s) := by
  apply framesOf_eq
  · intro f hf
    rw [(List.mem_replicate.mp hf).2, silentFrame, List.length_replicate]; rfl
  · show (fillBytes _ _).data.toList = _
    rw [toList_fillBytes, silentFrame, List.flatten_replicate_replicate]
    rfl

/-! ## The chunk store -/

/-- What to do with a write that would exceed the queue's cap (Plan.md §5.10). Every frame
lost is counted as dropped. -/
inductive Overflow where
  /-- Keep what is queued; the write fills the free space and its rest is dropped. -/
  | dropNewest
  /-- Append the write and drop the oldest frames until the cap holds. -/
  | dropOldest
  /-- Drop everything queued and take the write (its newest `cap` frames if it is larger). -/
  | flush
  deriving DecidableEq, Repr

/-- The default of `StreamConfig` (Plan.md §5.10). -/
instance : Inhabited Overflow := ⟨.flush⟩

/-- The frames of a list of buffers in order. -/
def chunkFrames (ps : List Pcm) : List (List UInt8) := ps.flatMap framesOf

/-- The frames of buffers after others. -/
theorem chunkFrames_append (ps qs : List Pcm) :
    chunkFrames (ps ++ qs) = chunkFrames ps ++ chunkFrames qs := List.flatMap_append

/-- The frames of a first buffer and the others. -/
theorem chunkFrames_cons (p : Pcm) (ps : List Pcm) :
    chunkFrames (p :: ps) = framesOf p ++ chunkFrames ps := List.flatMap_cons

/-- Buffers with at least one frame each are no more than their frames. -/
theorem length_le_chunkFrames (ps : List Pcm) (h : ∀ p ∈ ps, 0 < p.frames) :
    ps.length ≤ (chunkFrames ps).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have h1 := h p (by simp)
    have h2 := ih fun q hq => h q (by simp [hq])
    rw [chunkFrames_cons, List.length_append, length_framesOf, List.length_cons]
    omega

/-- Remove whole buffers from the front while `m` frames cover them: the remaining buffers
and the frames still to skip in the first of them. A tail call. -/
def skipChunks : List Pcm → Nat → List Pcm × Nat
  | [], m => ([], m)
  | p :: ps, m => if m < p.frames then (p :: ps, m) else skipChunks ps (m - p.frames)

/-- Append to `acc` the bytes of up to `n` frames that follow the first `skip` frames of the
buffers, and return them with the number of frames still missing. A tail call. -/
def gather : List Pcm → (skip n : Nat) → ByteArray → ByteArray × Nat
  | [], _, n, acc => (acc, n)
  | p :: ps, skip, n, acc =>
    if n = 0 then (acc, 0)
    else
      gather ps (skip - p.frames) (n - (p.frames - skip))
        (acc ++ (p.extract skip (skip + n)).bytes)

/-- `skipChunks` drops exactly `m` frames, whatever buffers `r` follow. -/
theorem skipChunks_frames (ps : List Pcm) (m : Nat) (r : List Pcm) :
    (chunkFrames ((skipChunks ps m).1 ++ r)).drop (skipChunks ps m).2 =
      (chunkFrames (ps ++ r)).drop m := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih =>
    unfold skipChunks
    split
    · rfl
    · rename_i h
      have e : (framesOf p).drop m = [] :=
        List.drop_of_length_le (by rw [length_framesOf]; omega)
      rw [ih, List.cons_append, chunkFrames_cons, List.drop_append, e, length_framesOf,
        List.nil_append]

/-- `skipChunks` keeps some of the buffers and adds none. -/
theorem mem_of_mem_skipChunks {ps : List Pcm} {m : Nat} {p : Pcm}
    (h : p ∈ (skipChunks ps m).1) : p ∈ ps := by
  induction ps generalizing m with
  | nil => exact h
  | cons q ps ih =>
    unfold skipChunks at h
    split at h
    · exact h
    · exact List.mem_cons_of_mem _ (ih h)

/-- The frames still to skip lie inside the first remaining buffer. -/
theorem skipChunks_head {ps : List Pcm} {m : Nat} {p : Pcm} {qs : List Pcm}
    (h : (skipChunks ps m).1 = p :: qs) : (skipChunks ps m).2 < p.frames := by
  induction ps generalizing m with
  | nil => simp [skipChunks] at h
  | cons q ps ih =>
    unfold skipChunks at h ⊢
    split
    · rename_i hm
      simp only [hm, ↓reduceIte] at h
      cases h
      exact hm
    · rename_i hm
      simp only [hm, ↓reduceIte] at h
      exact ih h

/-- `gather` appends the bytes of exactly the frames asked for that exist, and reports how
many are missing. -/
theorem gather_eq (ps : List Pcm) (skip n : Nat) (acc : ByteArray) :
    (gather ps skip n acc).1.data.toList =
        acc.data.toList ++ (((chunkFrames ps).drop skip).take n).flatten ∧
      (gather ps skip n acc).2 = n - ((chunkFrames ps).length - skip) := by
  induction ps generalizing skip n acc with
  | nil => simp [gather, chunkFrames]
  | cons p ps ih =>
    unfold gather
    split
    · rename_i h; subst h; simp
    · obtain ⟨h1, h2⟩ := ih (skip - p.frames) (n - (p.frames - skip))
        (acc ++ (p.extract skip (skip + n)).bytes)
      constructor
      · rw [h1, ByteArray.data_append, Array.toList_append, ← flatten_framesOf,
          framesOf_extract, chunkFrames_cons, List.drop_append, List.take_append,
          List.flatten_append, List.append_assoc, List.length_drop, length_framesOf,
          Nat.add_sub_cancel_left]
      · rw [h2, chunkFrames_cons, List.length_append, length_framesOf]
        omega

/-- The queued frames, in the buffers they were written in. `front` holds the oldest buffers,
oldest first; `back` the newer ones, newest first; the first `skip` frames of the first buffer
are already used. -/
structure Store (s : Spec) where
  /-- The oldest buffers, oldest first. -/
  front : List Pcm
  /-- The newer buffers, newest first. -/
  back : List Pcm
  /-- The frames of the first buffer that are already used. -/
  skip : Nat
  /-- The frames stored, not counting the used ones. -/
  size : Nat
  /-- Every buffer has the store's format. -/
  spec_eq : ∀ p ∈ front ++ back.reverse, p.spec = s
  /-- No stored buffer is empty. -/
  pos : ∀ p ∈ front ++ back.reverse, 0 < p.frames
  /-- When `front` is empty, everything is. -/
  empty_front : front = [] → back = [] ∧ skip = 0
  /-- The first buffer is not used up. -/
  skip_lt : ∀ p ps, front = p :: ps → skip < p.frames
  /-- `size` counts the frames. -/
  size_eq : size = ((chunkFrames (front ++ back.reverse)).drop skip).length

namespace Store

variable {s : Spec}

/-- The stored buffers, oldest first. -/
def chunks (st : Store s) : List Pcm := st.front ++ st.back.reverse

/-- The stored frames, oldest first: the reference view. -/
def contents (st : Store s) : List (List UInt8) := (chunkFrames st.chunks).drop st.skip

/-- `size` is the number of stored frames. -/
theorem length_contents (st : Store s) : st.contents.length = st.size := st.size_eq.symm

/-- Every stored frame has the bytes of one frame of the format. -/
theorem length_of_mem_contents {st : Store s} {f : List UInt8} (h : f ∈ st.contents) :
    f.length = s.frameBytes := by
  obtain ⟨p, hp, hf⟩ := List.mem_flatMap.mp (List.mem_of_mem_drop h)
  rw [length_of_mem_framesOf hf, st.spec_eq p hp]

/-- The store with no frames. -/
def empty (s : Spec) : Store s where
  front := []
  back := []
  skip := 0
  size := 0
  spec_eq := by simp
  pos := by simp
  empty_front := fun _ => ⟨rfl, rfl⟩
  skip_lt := by simp
  size_eq := rfl

/-- The empty store has no frames. -/
@[simp] theorem contents_empty (s : Spec) : (empty s).contents = [] := rfl

/-- The used frames lie inside the oldest part. -/
theorem skip_le_front (st : Store s) : st.skip ≤ (chunkFrames st.front).length := by
  cases h : st.front with
  | nil => rw [(st.empty_front h).2]; exact Nat.zero_le _
  | cons p ps =>
    have := st.skip_lt p ps h
    rw [chunkFrames_cons, List.length_append, length_framesOf]
    omega

/-- Store a buffer after the others, without copying it. A buffer with no frames is not
stored. -/
def push (st : Store s) (p : Pcm) (h : p.spec = s) : Store s :=
  if h0 : p.frames = 0 then st
  else
    match hf : st.front with
    | [] =>
      { front := [p], back := [], skip := 0, size := p.frames
        spec_eq := by simpa using h
        pos := by simpa using Nat.pos_of_ne_zero h0
        empty_front := by simp
        skip_lt := by
          intro q qs hq
          cases hq
          exact Nat.pos_of_ne_zero h0
        size_eq := by simp [chunkFrames] }
    | q :: qs =>
      { front := q :: qs, back := p :: st.back, skip := st.skip, size := st.size + p.frames
        spec_eq := by
          intro r hr
          rw [List.reverse_cons, ← List.append_assoc, ← hf] at hr
          rcases List.mem_append.mp hr with hr | hr
          · exact st.spec_eq r hr
          · rw [List.mem_singleton.mp hr]; exact h
        pos := by
          intro r hr
          rw [List.reverse_cons, ← List.append_assoc, ← hf] at hr
          rcases List.mem_append.mp hr with hr | hr
          · exact st.pos r hr
          · rw [List.mem_singleton.mp hr]; exact Nat.pos_of_ne_zero h0
        empty_front := by simp
        skip_lt := by
          intro r rs hr
          exact st.skip_lt r rs (hf.trans hr)
        size_eq := by
          have h1 := st.size_eq
          have h2 := st.skip_le_front
          rw [List.reverse_cons, ← List.append_assoc, ← hf, chunkFrames_append,
            List.length_drop, List.length_append]
          rw [List.length_drop, chunkFrames_append, List.length_append] at h1
          rw [chunkFrames_append, List.length_append]
          simp only [chunkFrames, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            length_framesOf] at *
          omega }

/-- What `push` stores: the same buffers, and the new one if it has frames. -/
theorem chunks_push (st : Store s) (p : Pcm) (h : p.spec = s) :
    (st.push p h).chunks = if p.frames = 0 then st.chunks else st.chunks ++ [p] := by
  unfold push
  split
  · rfl
  · split
    · rename_i hf
      simp [chunks, hf, (st.empty_front hf).1]
    · rename_i q qs hf
      simp [chunks, hf]

/-- `push` appends the frames of the buffer. -/
theorem contents_push (st : Store s) (p : Pcm) (h : p.spec = s) :
    (st.push p h).contents = st.contents ++ framesOf p := by
  have hs : (st.push p h).skip = st.skip := by
    unfold push
    split
    · rfl
    · split
      · rename_i hf; exact (st.empty_front hf).2.symm
      · rfl
  unfold contents
  rw [chunks_push, hs]
  split
  · rename_i h0
    have : framesOf p = [] := List.length_eq_zero_iff.mp (by rw [length_framesOf, h0])
    rw [this, List.append_nil]
  · have h2 := st.skip_le_front
    rw [chunkFrames_append, List.drop_append_of_le_length]
    · simp [chunkFrames]
    · rw [chunks, chunkFrames_append, List.length_append]; omega

/-- Forget the first `n` frames, or all of them when there are fewer. It copies no frame. -/
def advance (st : Store s) (n : Nat) : Store s :=
  if hn : st.size ≤ n then empty s
  else
    let r := skipChunks st.front (st.skip + n)
    match hr : r.1 with
    | p :: ps =>
      { front := p :: ps, back := st.back, skip := r.2, size := st.size - n
        spec_eq := by
          intro q hq
          apply st.spec_eq q
          rcases List.mem_append.mp hq with hq | hq
          · exact List.mem_append_left _ (mem_of_mem_skipChunks (hr ▸ hq))
          · exact List.mem_append_right _ hq
        pos := by
          intro q hq
          apply st.pos q
          rcases List.mem_append.mp hq with hq | hq
          · exact List.mem_append_left _ (mem_of_mem_skipChunks (hr ▸ hq))
          · exact List.mem_append_right _ hq
        empty_front := by simp
        skip_lt := by
          intro q qs hq
          exact skipChunks_head (hr.trans hq)
        size_eq := by
          rw [← hr, skipChunks_frames, ← List.drop_drop, List.length_drop, ← st.size_eq] }
    | [] =>
      let t := skipChunks st.back.reverse r.2
      have ht : (chunkFrames (t.1 ++ [])).drop t.2 =
          (chunkFrames (st.front ++ st.back.reverse)).drop (st.skip + n) := by
        have h1 := skipChunks_frames st.front (st.skip + n) st.back.reverse
        have h2 := skipChunks_frames st.back.reverse r.2 []
        rw [h2, ← h1, List.append_nil]
        show _ = (chunkFrames (r.1 ++ _)).drop r.2
        rw [hr, List.nil_append]
      have hl : ((chunkFrames (t.1 ++ [])).drop t.2).length = st.size - n := by
        rw [ht, ← List.drop_drop, List.length_drop, ← st.size_eq]
      { front := t.1, back := [], skip := t.2, size := st.size - n
        spec_eq := by
          intro q hq
          rw [List.reverse_nil, List.append_nil] at hq
          exact st.spec_eq q (List.mem_append_right _ (mem_of_mem_skipChunks hq))
        pos := by
          intro q hq
          rw [List.reverse_nil, List.append_nil] at hq
          exact st.pos q (List.mem_append_right _ (mem_of_mem_skipChunks hq))
        empty_front := by
          intro he
          rw [he] at hl
          simp [chunkFrames] at hl
          omega
        skip_lt := by
          intro q qs hq
          exact skipChunks_head hq
        size_eq := hl.symm }

/-- `advance` drops the first `n` frames. -/
theorem contents_advance (st : Store s) (n : Nat) :
    (st.advance n).contents = st.contents.drop n := by
  unfold advance
  split
  · rename_i hn
    rw [List.drop_of_length_le (by rw [length_contents]; exact hn)]
    rfl
  · dsimp only
    split
    · rename_i p ps hr
      have h1 := skipChunks_frames st.front (st.skip + n) st.back.reverse
      rw [hr] at h1
      exact h1.trans (List.drop_drop ..).symm
    · rename_i hr
      show (chunkFrames (_ ++ [])).drop _ = _
      have h1 := skipChunks_frames st.front (st.skip + n) st.back.reverse
      rw [skipChunks_frames, List.append_nil]
      rw [hr, List.nil_append] at h1
      rw [h1, ← List.drop_drop]
      rfl

/-- `advance` keeps some of the buffers and adds none. -/
theorem mem_of_mem_advance {st : Store s} {n : Nat} {p : Pcm}
    (h : p ∈ (st.advance n).chunks) : p ∈ st.chunks := by
  unfold advance at h
  split at h
  · simp [chunks, empty] at h
  · dsimp only at h
    split at h
    · rename_i q qs hr
      rcases List.mem_append.mp h with h | h
      · refine List.mem_append_left _ (mem_of_mem_skipChunks (m := st.skip + n) ?_)
        rw [hr]; exact h
      · exact List.mem_append_right _ h
    · simp only [chunks, List.reverse_nil, List.append_nil] at h
      exact List.mem_append_right _ (mem_of_mem_skipChunks h)

/-- The bytes of the first `n` frames, or of all of them when there are fewer. The newer
buffers are visited only when the oldest part does not suffice. -/
def bytesOfFirst (st : Store s) (n : Nat) : ByteArray :=
  let r := gather st.front st.skip n
    (ByteArray.emptyWithCapacity (s.bytesOfFrames (min n st.size)))
  if r.2 = 0 then r.1 else (gather st.back.reverse 0 r.2 r.1).1

/-- `bytesOfFirst` is the bytes of the first `n` stored frames. -/
theorem toList_bytesOfFirst (st : Store s) (n : Nat) :
    (st.bytesOfFirst n).data.toList = (st.contents.take n).flatten := by
  have hskip := st.skip_le_front
  have hc : st.contents.take n = ((chunkFrames st.front).drop st.skip).take n ++
      (chunkFrames st.back.reverse).take (n - ((chunkFrames st.front).length - st.skip)) := by
    unfold contents chunks
    rw [chunkFrames_append, List.drop_append_of_le_length hskip, List.take_append,
      List.length_drop]
  obtain ⟨h1, h2⟩ := gather_eq st.front st.skip n
    (ByteArray.emptyWithCapacity (s.bytesOfFrames (min n st.size)))
  have he : (ByteArray.emptyWithCapacity
    (s.bytesOfFrames (min n st.size))).data.toList = [] := rfl
  rw [he, List.nil_append] at h1
  unfold bytesOfFirst
  dsimp only
  rw [hc, List.flatten_append, ← h2]
  split
  · rename_i h0; rw [h0, h1]; simp
  · rw [(gather_eq _ _ _ _).1, h1, List.drop_zero]

/-- The first `n` frames as one buffer, or all of them when there are fewer. -/
def first (st : Store s) (n : Nat) : Pcm :=
  ⟨s, st.bytesOfFirst n, by
    rw [← length_data_toList, toList_bytesOfFirst, length_flatten_uniform _
      fun f hf => length_of_mem_contents (List.mem_of_mem_take hf)]
    exact s.wholeFrames_bytesOfFrames _⟩

/-- `first` has the format of the store. -/
@[simp] theorem spec_first (st : Store s) (n : Nat) : (st.first n).spec = s := rfl

/-- The frames of `first n` are the first `n` stored frames. -/
theorem framesOf_first (st : Store s) (n : Nat) :
    framesOf (st.first n) = st.contents.take n :=
  framesOf_eq (fun _ hf => length_of_mem_contents (List.mem_of_mem_take hf))
    (st.toList_bytesOfFirst n)

/-- The bytes held by the stored buffers, the used part of the oldest one included. -/
def heldBytes (st : Store s) : Nat := (st.chunks.map fun p => p.bytes.size).sum

/-- The bytes held are those of the stored frames and the used ones. -/
theorem heldBytes_eq (st : Store s) : st.heldBytes = s.bytesOfFrames (st.size + st.skip) := by
  have key : ∀ ps : List Pcm, (∀ p ∈ ps, p.spec = s) →
      (ps.map fun p => p.bytes.size).sum = s.bytesOfFrames (chunkFrames ps).length := by
    intro ps
    induction ps with
    | nil => intro _; simp [chunkFrames]
    | cons p ps ih =>
      intro h
      rw [List.map_cons, List.sum_cons, ih fun q hq => h q (by simp [hq]), p.size_eq,
        h p (by simp), chunkFrames_cons, List.length_append, length_framesOf,
        Spec.bytesOfFrames_add]
  have h1 := st.size_eq
  have h2 := st.skip_le_front
  unfold heldBytes
  rw [key st.chunks st.spec_eq]
  congr 1
  rw [List.length_drop, chunkFrames_append, List.length_append] at h1
  rw [chunks, chunkFrames_append, List.length_append]
  omega

/-- There are no more buffers than stored frames. -/
theorem length_chunks_le (st : Store s) : st.chunks.length ≤ st.size := by
  have h1 := st.size_eq
  unfold chunks
  have hp := st.pos
  cases hf : st.front with
  | nil => simp [(st.empty_front hf).1]
  | cons p ps =>
    rw [hf] at h1 hp
    have h2 := st.skip_lt p ps hf
    have h3 := length_le_chunkFrames (ps ++ st.back.reverse) fun q hq => hp q (by simp [hq])
    rw [List.cons_append, chunkFrames_cons, List.length_drop, List.length_append,
      length_framesOf] at h1
    rw [List.cons_append, List.length_cons]
    omega

end Store

/-! ## The queue -/

/-- A bounded queue of frames of the format `s` with its counters (M-5). The bounds and the
accounting are part of the type. -/
structure Queue (lim : Limits) (s : Spec) where
  /-- The queued frames. -/
  store : Store s
  /-- The most frames that may be queued. -/
  cap : Nat
  /-- What happens to a write that would exceed the cap. -/
  policy : Overflow
  /-- Frames handed to `write` so far, including those dropped. -/
  accepted : Nat
  /-- Real frames given to the device so far; padding is not counted. -/
  delivered : Nat
  /-- Frames lost so far, by overflow or by `flush`. -/
  dropped : Nat
  /-- Demands so far that asked for more frames than were queued. -/
  underruns : Nat
  /-- The cap is positive. -/
  cap_pos : 0 < cap
  /-- The cap is within the limit. -/
  cap_le : cap ≤ lim.audioQueue
  /-- The queue is within the cap. -/
  size_le : store.size ≤ cap
  /-- No stored buffer is larger than the cap. -/
  chunk_le : ∀ p ∈ store.chunks, p.frames ≤ cap
  /-- Every frame is accounted for. -/
  account : accepted = delivered + store.size + dropped

namespace Queue

variable {lim : Limits} {s : Spec}

/-- The frames queued now. -/
def queued (q : Queue lim s) : Nat := q.store.size

/-- The frames that can be written now without loss. -/
def free (q : Queue lim s) : Nat := q.cap - q.queued

/-- The queued frames, oldest first, each as its bytes: the reference model. -/
def contents (q : Queue lim s) : List (List UInt8) := q.store.contents

/-- The buffers stored now. -/
def chunkCount (q : Queue lim s) : Nat := q.store.front.length + q.store.back.length

/-- The bytes of the buffers stored now, the used part of the oldest one included. -/
def heldBytes (q : Queue lim s) : Nat := q.store.heldBytes

/-- `queued` is the length of the model. -/
@[simp] theorem length_contents (q : Queue lim s) : q.contents.length = q.queued :=
  q.store.length_contents

/-- Every queued frame has the bytes of one frame. -/
theorem length_of_mem_contents {q : Queue lim s} {f : List UInt8} (h : f ∈ q.contents) :
    f.length = s.frameBytes := Store.length_of_mem_contents h

/-- M-5: every frame is delivered, queued or dropped. -/
theorem accepted_eq (q : Queue lim s) : q.accepted = q.delivered + q.queued + q.dropped :=
  q.account

/-- M-5: the queue is within its cap. -/
theorem queued_le_cap (q : Queue lim s) : q.queued ≤ q.cap := q.size_le

/-- There are never more stored buffers than queued frames. -/
theorem chunkCount_le (q : Queue lim s) : q.chunkCount ≤ q.queued := by
  have := q.store.length_chunks_le
  rw [Store.chunks, List.length_append, List.length_reverse] at this
  exact this

/-- The bytes held are at most those of the queued frames and one cap more. -/
theorem heldBytes_le (q : Queue lim s) : q.heldBytes ≤ s.bytesOfFrames (q.queued + q.cap) := by
  unfold heldBytes
  rw [Store.heldBytes_eq, Spec.bytesOfFrames_le_iff]
  apply Nat.add_le_add_left
  cases hf : q.store.front with
  | nil => rw [(q.store.empty_front hf).2]; exact Nat.zero_le _
  | cons p ps =>
    have h1 := q.store.skip_lt p ps hf
    have h2 := q.chunk_le p (by simp [Store.chunks, hf])
    omega

/-! ### Construction -/

/-- The checked constructor: an empty queue with the given cap and policy and all counters 0.
A cap of 0 is `Error.invalidArgument`; a cap above `lim.audioQueue` is
`Error.limitExceeded .audioQueue`. The format is not checked here (`Spec.check` does that). -/
def create (lim : Limits) (s : Spec) (cap : Nat) (policy : Overflow) : Result (Queue lim s) :=
  if h0 : cap = 0 then .error (.invalidArgument "sound queue cap is 0 frames")
  else if h1 : cap ≤ lim.audioQueue then
    .ok { store := Store.empty s, cap, policy, accepted := 0, delivered := 0, dropped := 0
          underruns := 0, cap_pos := Nat.pos_of_ne_zero h0, cap_le := h1
          size_le := Nat.zero_le _, chunk_le := by simp [Store.chunks, Store.empty]
          account := rfl }
  else .error (.limitExceeded .audioQueue cap lim.audioQueue)

/-- `create` succeeds exactly for a positive cap within the limit. -/
theorem create_isOk_iff (lim : Limits) (s : Spec) (cap : Nat) (policy : Overflow) :
    (∃ q, create lim s cap policy = .ok q) ↔ 0 < cap ∧ cap ≤ lim.audioQueue := by
  unfold create
  split
  · simp; omega
  · split
    · simp; omega
    · simp; omega

/-- A new queue is empty, with the given cap and policy and all counters 0. -/
theorem create_eq_ok {lim : Limits} {s : Spec} {cap : Nat} {policy : Overflow}
    {q : Queue lim s} (h : create lim s cap policy = .ok q) :
    q.cap = cap ∧ q.policy = policy ∧ q.contents = [] ∧ q.accepted = 0 ∧ q.delivered = 0 ∧
      q.dropped = 0 ∧ q.underruns = 0 := by
  unfold create at h
  split at h
  · cases h
  · split at h
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases h

/-! ### Writing -/

/-- The specification of a write on lists: what is queued after `new` is written to a queue
that holds `old`, for each policy. Whatever is not kept is dropped. -/
def keep {α : Type} (policy : Overflow) (cap : Nat) (old new : List α) : List α :=
  if old.length + new.length ≤ cap then old ++ new
  else
    match policy with
    | .dropNewest => (old ++ new).take cap
    | .dropOldest => (old ++ new).drop (old.length + new.length - cap)
    | .flush => new.drop (new.length - cap)

/-- The newest `cap` frames of a buffer; the buffer itself, not a copy, when it has no
more. -/
def newest (cap : Nat) (p : Pcm) : Pcm :=
  if p.frames ≤ cap then p else p.drop (p.frames - cap)

/-- `newest` keeps the format. -/
theorem spec_newest (cap : Nat) (p : Pcm) : (newest cap p).spec = p.spec := by
  unfold newest; split <;> rfl

/-- `newest` drops the frames above the cap from the front. -/
theorem framesOf_newest (cap : Nat) (p : Pcm) :
    framesOf (newest cap p) = (framesOf p).drop (p.frames - cap) := by
  unfold newest
  split
  · rename_i h; rw [Nat.sub_eq_zero_of_le h, List.drop_zero]
  · exact framesOf_drop p _

/-- `newest cap` has at most `cap` frames. -/
theorem frames_newest_le (cap : Nat) (p : Pcm) : (newest cap p).frames ≤ cap := by
  rw [← length_framesOf, framesOf_newest, List.length_drop, length_framesOf]; omega

/-- The store after a write (`contents_place`). -/
def place (policy : Overflow) (cap : Nat) (st : Store s) (p : Pcm) (h : p.spec = s) : Store s :=
  if st.size + p.frames ≤ cap then st.push p h
  else
    match policy with
    | .dropNewest => st.push (p.take (cap - st.size)) h
    | .dropOldest =>
      (st.advance (st.size + p.frames - cap)).push (newest cap p) ((spec_newest cap p).trans h)
    | .flush => (Store.empty s).push (newest cap p) ((spec_newest cap p).trans h)

/-- `place` does what `keep` says. -/
theorem contents_place (policy : Overflow) (cap : Nat) (st : Store s) (p : Pcm)
    (h : p.spec = s) (hc : st.size ≤ cap) :
    (place policy cap st p h).contents = keep policy cap st.contents (framesOf p) := by
  unfold place keep
  rw [st.length_contents, length_framesOf]
  split
  · exact st.contents_push p h
  · cases policy with
    | dropNewest =>
      dsimp only
      refine (Store.contents_push st (p.take (cap - st.size)) h).trans ?_
      have e : st.contents.take cap = st.contents :=
        List.take_of_length_le (by rw [st.length_contents]; exact hc)
      rw [framesOf_take, List.take_append, st.length_contents, e]
    | dropOldest =>
      dsimp only
      rw [Store.contents_push, Store.contents_advance, framesOf_newest, List.drop_append,
        st.length_contents]
      congr 2
      omega
    | flush =>
      dsimp only
      rw [Store.contents_push, framesOf_newest]
      rfl

/-- `keep` never exceeds the cap. -/
theorem length_keep_le {α : Type} (policy : Overflow) (cap : Nat) (old new : List α) :
    (keep policy cap old new).length ≤ cap := by
  unfold keep
  split
  · rw [List.length_append]; assumption
  · cases policy <;> simp only [List.length_take, List.length_drop, List.length_append] <;> omega

/-- `keep` keeps no more than there is. -/
theorem length_keep_le_add {α : Type} (policy : Overflow) (cap : Nat) (old new : List α) :
    (keep policy cap old new).length ≤ old.length + new.length := by
  unfold keep
  split
  · rw [List.length_append]; exact Nat.le_refl _
  · cases policy <;> simp only [List.length_take, List.length_drop, List.length_append] <;> omega

/-- `keep` keeps one end of the queue followed by the write. -/
theorem keep_eq_take_or_drop {α : Type} (policy : Overflow) (cap : Nat) (old new : List α) :
    ∃ m, keep policy cap old new = (old ++ new).take m ∨
      keep policy cap old new = (old ++ new).drop m := by
  unfold keep
  split
  · exact ⟨0, .inr rfl⟩
  · cases policy with
    | dropNewest => exact ⟨_, .inl rfl⟩
    | dropOldest => exact ⟨_, .inr rfl⟩
    | flush =>
      refine ⟨old.length + (new.length - cap), .inr ?_⟩
      rw [List.drop_length_add_append]

/-- `keep` looks only at the lengths, so it commutes with any function on the elements. -/
theorem map_keep {α β : Type} (f : α → β) (policy : Overflow) (cap : Nat) (old new : List α) :
    (keep policy cap old new).map f = keep policy cap (old.map f) (new.map f) := by
  unfold keep
  rw [List.length_map, List.length_map]
  split
  · exact List.map_append
  · cases policy <;> simp [List.map_take, List.map_drop]

/-- Every buffer stored by a write has at most `cap` frames. -/
theorem chunk_le_place {policy : Overflow} {cap : Nat} {st : Store s} {p : Pcm}
    {h : p.spec = s} (hc : ∀ r ∈ st.chunks, r.frames ≤ cap) :
    ∀ r ∈ (place policy cap st p h).chunks, r.frames ≤ cap := by
  have key : ∀ (t : Store s) (r : Pcm) (hr : r.spec = s), (∀ x ∈ t.chunks, x.frames ≤ cap) →
      r.frames ≤ cap → ∀ x ∈ (t.push r hr).chunks, x.frames ≤ cap := by
    intro t r hr ht hle x hx
    rw [Store.chunks_push] at hx
    split at hx
    · exact ht x hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact ht x hx
      · rw [List.mem_singleton.mp hx]; exact hle
  unfold place
  split
  · exact key st p h hc (by omega)
  · cases policy with
    | dropNewest => exact key _ _ _ hc (by rw [Pcm.frames_take]; omega)
    | dropOldest =>
      exact key _ _ _ (fun x hx => hc x (Store.mem_of_mem_advance hx)) (frames_newest_le cap p)
    | flush =>
      exact key _ _ _ (by simp [Store.chunks, Store.empty]) (frames_newest_le cap p)

/-- Write a buffer of the queue's format. All its frames count as accepted; those the policy
does not keep, and those it removes from the queue, count as dropped (`contents_write`). -/
def write (q : Queue lim s) (p : Pcm) (h : p.spec = s) : Queue lim s :=
  let st := place q.policy q.cap q.store p h
  have hk : st.size = (keep q.policy q.cap q.store.contents (framesOf p)).length := by
    rw [← Store.length_contents, contents_place _ _ _ _ _ q.size_le]
  { q with
    store := st
    accepted := q.accepted + p.frames
    dropped := q.dropped + (q.store.size + p.frames - st.size)
    size_le := by rw [hk]; exact length_keep_le _ _ _ _
    chunk_le := chunk_le_place q.chunk_le
    account := by
      have h1 := length_keep_le_add q.policy q.cap q.store.contents (framesOf p)
      rw [← hk, Store.length_contents, length_framesOf] at h1
      have h2 := q.account
      show q.accepted + p.frames =
        q.delivered + st.size + (q.dropped + (q.store.size + p.frames - st.size))
      omega }

/-- The queue after a write is what the policy keeps. -/
theorem contents_write (q : Queue lim s) (p : Pcm) (h : p.spec = s) :
    (q.write p h).contents = keep q.policy q.cap q.contents (framesOf p) :=
  contents_place _ _ _ _ _ q.size_le

/-- A write that fits is appended whole and nothing is dropped. -/
theorem write_of_fits (q : Queue lim s) (p : Pcm) (h : p.spec = s) (hf : p.frames ≤ q.free) :
    (q.write p h).contents = q.contents ++ framesOf p ∧ (q.write p h).dropped = q.dropped := by
  have hc := q.queued_le_cap
  have h1 : (q.write p h).contents = q.contents ++ framesOf p := by
    have hle : q.queued + p.frames ≤ q.cap := by unfold free at hf; omega
    simp only [contents_write, keep, length_contents, length_framesOf, hle, ↓reduceIte]
  refine ⟨h1, ?_⟩
  have h2 := congrArg List.length h1
  rw [List.length_append, length_contents, length_contents, length_framesOf] at h2
  show q.dropped + (q.queued + p.frames - (q.write p h).queued) = _
  omega

/-- A write drops exactly the frames that are neither kept nor were already gone. -/
theorem dropped_write (q : Queue lim s) (p : Pcm) (h : p.spec = s) :
    (q.write p h).dropped + (q.write p h).queued = q.dropped + q.queued + p.frames := by
  have h1 := (q.write p h).accepted_eq
  have h2 := q.accepted_eq
  have h3 : (q.write p h).accepted = q.accepted + p.frames := rfl
  have h4 : (q.write p h).delivered = q.delivered := rfl
  omega

/-! ### Reading -/

/-- Forget the first `n` frames and count them as delivered. -/
def deliver (q : Queue lim s) (n : Nat) : Queue lim s :=
  have hk : (q.store.advance n).size = q.store.size - n := by
    rw [← Store.length_contents, Store.contents_advance, List.length_drop,
      Store.length_contents]
  { q with
    store := q.store.advance n
    delivered := q.delivered + min n q.store.size
    size_le := by have := q.size_le; omega
    chunk_le := fun p hp => q.chunk_le p (Store.mem_of_mem_advance hp)
    account := by
      have := q.account
      show q.accepted = q.delivered + min n q.store.size + (q.store.advance n).size + q.dropped
      omega }

/-- For a device that grants credit: the first `n` queued frames as one buffer, or all of them
when there are fewer. Never padded, never an underrun. -/
def take (q : Queue lim s) (n : Nat) : Pcm × Queue lim s := (q.store.first n, q.deliver n)

/-- For a device that must be fed: exactly `n` frames. When fewer are queued, the rest is
silence and one underrun is counted. -/
def demand (q : Queue lim s) (n : Nat) : Pcm × Queue lim s :=
  if q.queued < n then
    ((q.store.first n).append (Pcm.silence s (n - q.queued)) rfl,
      { q.deliver n with underruns := q.underruns + 1 })
  else q.take n

/-- Drop every queued frame at the app's request, and count them as dropped. -/
def flush (q : Queue lim s) : Queue lim s :=
  { q with
    store := Store.empty s
    dropped := q.dropped + q.store.size
    size_le := Nat.zero_le _
    chunk_le := by simp [Store.chunks, Store.empty]
    account := by
      have := q.account
      show q.accepted = q.delivered + 0 + (q.dropped + q.store.size)
      omega }

/-- `take` gives a buffer of the queue's format. -/
@[simp] theorem spec_take (q : Queue lim s) (n : Nat) : (q.take n).1.spec = s := rfl

/-- `take` gives the first `n` queued frames. -/
theorem framesOf_take (q : Queue lim s) (n : Nat) :
    framesOf (q.take n).1 = q.contents.take n := q.store.framesOf_first n

/-- `take` leaves the frames after the first `n`. -/
theorem contents_take (q : Queue lim s) (n : Nat) :
    (q.take n).2.contents = q.contents.drop n := q.store.contents_advance n

/-- The bytes `take` gives are the bytes of the first `n` queued frames. -/
theorem toList_bytes_take (q : Queue lim s) (n : Nat) :
    (q.take n).1.bytes.data.toList = (q.contents.take n).flatten :=
  q.store.toList_bytesOfFirst n

/-- `take` gives as many frames as asked for, or all there are. -/
theorem frames_take (q : Queue lim s) (n : Nat) : (q.take n).1.frames = min n q.queued := by
  rw [← length_framesOf, framesOf_take, List.length_take, length_contents]

/-- What `take` gives, followed by what it leaves, is what was queued. -/
theorem take_append_rest (q : Queue lim s) (n : Nat) :
    framesOf (q.take n).1 ++ (q.take n).2.contents = q.contents := by
  rw [framesOf_take, contents_take, List.take_append_drop]

/-- `demand` gives a buffer of the queue's format. -/
@[simp] theorem spec_demand (q : Queue lim s) (n : Nat) : (q.demand n).1.spec = s := by
  unfold demand; split <;> rfl

/-- `demand` gives the first `n` queued frames, then silence for the missing ones. -/
theorem framesOf_demand (q : Queue lim s) (n : Nat) :
    framesOf (q.demand n).1 =
      q.contents.take n ++ List.replicate (n - q.queued) (silentFrame s) := by
  unfold demand
  split
  · refine (framesOf_append (q.store.first n) (Pcm.silence s (n - q.queued)) rfl).trans ?_
    rw [framesOf_silence, Store.framesOf_first]; rfl
  · rename_i h
    rw [framesOf_take, Nat.sub_eq_zero_of_le (by omega)]; simp

/-- `demand` leaves the frames after the first `n`. -/
theorem contents_demand (q : Queue lim s) (n : Nat) :
    (q.demand n).2.contents = q.contents.drop n := by
  unfold demand
  split
  · exact q.store.contents_advance n
  · exact q.contents_take n

/-- `demand` gives exactly `n` frames. -/
theorem frames_demand (q : Queue lim s) (n : Nat) : (q.demand n).1.frames = n := by
  rw [← length_framesOf, framesOf_demand, List.length_append, List.length_take,
    length_contents, List.length_replicate]
  omega

/-- The bytes `demand` gives: those of the first `n` queued frames, then the silence byte. -/
theorem toList_bytes_demand (q : Queue lim s) (n : Nat) :
    (q.demand n).1.bytes.data.toList = (q.contents.take n).flatten ++
      List.replicate (s.bytesOfFrames (n - q.queued)) s.format.silenceByte := by
  rw [← flatten_framesOf, framesOf_demand, List.flatten_append, silentFrame,
    List.flatten_replicate_replicate]
  rfl

/-- `demand` changes the counters as `take` does, except that a demand for more than is queued
counts one underrun. -/
theorem counters_demand (q : Queue lim s) (n : Nat) :
    (q.demand n).2.accepted = q.accepted ∧
      (q.demand n).2.delivered = q.delivered + min n q.queued ∧
      (q.demand n).2.dropped = q.dropped ∧
      (q.demand n).2.underruns = q.underruns + if q.queued < n then 1 else 0 := by
  unfold demand
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- No operation changes the cap or the policy. -/
theorem config_unchanged (q : Queue lim s) (n : Nat) (p : Pcm) (h : p.spec = s) :
    ((q.write p h).cap = q.cap ∧ (q.take n).2.cap = q.cap ∧ (q.demand n).2.cap = q.cap ∧
        q.flush.cap = q.cap) ∧
      (q.write p h).policy = q.policy ∧ (q.take n).2.policy = q.policy ∧
        (q.demand n).2.policy = q.policy ∧ q.flush.policy = q.policy := by
  have h1 : (q.demand n).2.cap = q.cap := by unfold demand; split <;> rfl
  have h2 : (q.demand n).2.policy = q.policy := by unfold demand; split <;> rfl
  exact ⟨⟨rfl, rfl, h1, rfl⟩, rfl, rfl, h2, rfl⟩

/-! ## Histories -/

/-- One operation on a queue of the format `s`. -/
inductive Op (s : Spec) where
  /-- The app writes a buffer. -/
  | write (p : Pcm) (h : p.spec = s)
  /-- A device with credit takes at most `n` frames. -/
  | take (n : Nat)
  /-- A device that must be fed asks for exactly `n` frames. -/
  | demand (n : Nat)
  /-- The app drops what is queued. -/
  | flush

/-- A queue with the record of its past, for the statement of M-5. The records are made from
what goes in and what comes out of the operations, not from the queue's own counters. Nothing
that runs keeps one. -/
structure History (lim : Limits) (s : Spec) where
  /-- The queue now. -/
  queue : Queue lim s
  /-- Every frame handed to `write`, in order. -/
  written : List (List UInt8) := []
  /-- Every real frame handed to the device, in order. -/
  played : List (List UInt8) := []
  /-- How many demands asked for more than was queued. -/
  short : Nat := 0

namespace History

/-- One operation: run it on the queue and record what went in and came out. Of the answer to
a demand, the frames after the first `queued` are padding and are not recorded. -/
def step (h : History lim s) : Op s → History lim s
  | .write p hp => { h with queue := h.queue.write p hp, written := h.written ++ framesOf p }
  | .take n => { h with
      queue := (h.queue.take n).2, played := h.played ++ framesOf (h.queue.take n).1 }
  | .demand n => { h with
      queue := (h.queue.demand n).2
      played := h.played ++ (framesOf (h.queue.demand n).1).take h.queue.queued
      short := h.short + if h.queue.queued < n then 1 else 0 }
  | .flush => { h with queue := h.queue.flush }

/-- Run operations in order. -/
def run (h : History lim s) (ops : List (Op s)) : History lim s := ops.foldl step h

/-- What M-5 says of a history. Name each written frame by its position. The positions split
into those delivered, those queued and those dropped, each position in exactly one part; the
delivered ones followed by the queued ones are strictly increasing; and the frames delivered
and queued are the written frames at those positions. -/
structure Accounted (h : History lim s) : Prop where
  /-- The counters are the lengths of the records. -/
  accepted : h.queue.accepted = h.written.length
  /-- The delivered counter is the number of real frames that came out. -/
  delivered : h.queue.delivered = h.played.length
  /-- The underrun counter is the number of short demands. -/
  underruns : h.queue.underruns = h.short
  /-- With no drop nothing is missing. -/
  lossless : h.queue.dropped = 0 → h.played ++ h.queue.contents = h.written
  /-- The positions of the delivered, queued and dropped frames. -/
  positions : ∃ out inn lost : List Nat,
    (out ++ inn).Pairwise (· < ·) ∧
    (out ++ inn ++ lost).Perm (List.range h.written.length) ∧
    h.played.map some = out.map (h.written[·]?) ∧
    h.queue.contents.map some = inn.map (h.written[·]?)

/-- Delivering the first `n` frames keeps the account. -/
theorem Accounted.deliver {h h' : History lim s} (a : Accounted h) (n : Nat)
    (hw : h'.written = h.written) (hp : h'.played = h.played ++ h.queue.contents.take n)
    (hc : h'.queue.contents = h.queue.contents.drop n)
    (ha : h'.queue.accepted = h.queue.accepted)
    (hd : h'.queue.delivered = h.queue.delivered + min n h.queue.queued)
    (hx : h'.queue.dropped = h.queue.dropped)
    (hu : h'.queue.underruns = h'.short) : Accounted h' := by
  obtain ⟨out, inn, lost, h1, h2, h3, h4⟩ := a.positions
  refine ⟨by rw [ha, hw, a.accepted], ?_, hu, ?_, out ++ inn.take n, inn.drop n, lost, ?_, ?_,
    ?_, ?_⟩
  · rw [hd, hp, List.length_append, List.length_take, length_contents, a.delivered]
  · intro h0
    rw [hp, hc, hw, List.append_assoc, List.take_append_drop]
    exact a.lossless (hx ▸ h0)
  · rw [List.append_assoc, List.take_append_drop]; exact h1
  · rw [List.append_assoc out, List.take_append_drop, hw]; exact h2
  · rw [hp, hw, List.map_append, List.map_append, h3, List.map_take, h4, List.map_take]
  · rw [hc, hw, List.map_drop, h4, List.map_drop]

/-- Every operation keeps the account. -/
theorem Accounted.step {h : History lim s} (a : Accounted h) (op : Op s) :
    Accounted (h.step op) := by
  cases op with
  | take n =>
    exact a.deliver n rfl (by rw [← framesOf_take]; rfl) (h.queue.contents_take n) rfl rfl rfl
      a.underruns
  | demand n =>
    obtain ⟨c1, c2, c3, c4⟩ := h.queue.counters_demand n
    refine a.deliver n rfl ?_ (h.queue.contents_demand n) c1 c2 c3 ?_
    · show h.played ++ (framesOf (h.queue.demand n).1).take h.queue.queued = _
      congr 1
      rw [framesOf_demand]
      by_cases hn : h.queue.queued ≤ n
      · have e : h.queue.contents.take n = h.queue.contents :=
          List.take_of_length_le (by rw [length_contents]; exact hn)
        rw [e, List.take_append_of_le_length (by rw [length_contents]; exact Nat.le_refl _),
          List.take_of_length_le (by rw [length_contents]; exact Nat.le_refl _)]
      · rw [Nat.sub_eq_zero_of_le (by omega), List.replicate_zero, List.append_nil,
          List.take_take, Nat.min_eq_right (by omega)]
    · show (h.queue.demand n).2.underruns = _
      rw [c4, a.underruns]; rfl
  | flush =>
    obtain ⟨out, inn, lost, h1, h2, h3, h4⟩ := a.positions
    refine ⟨a.accepted, a.delivered, a.underruns, ?_, out, [], inn ++ lost, ?_, ?_, h3, rfl⟩
    · intro h0
      have h0' : h.queue.dropped + h.queue.queued = 0 := h0
      have e : h.queue.contents = [] :=
        List.length_eq_zero_iff.mp (by rw [length_contents]; omega)
      have := a.lossless (by omega)
      rw [e] at this
      exact this
    · rw [List.append_nil]; exact (List.pairwise_append.mp h1).1
    · rw [List.append_nil, ← List.append_assoc]; exact h2
  | write p hp =>
    obtain ⟨out, inn, lost, h1, h2, h3, h4⟩ := a.positions
    let L := h.written.length
    let new := List.range' L p.frames
    have hlt : ∀ i ∈ out ++ inn, i < L := fun i hi =>
      List.mem_range.mp (h2.subset (List.mem_append_left _ hi))
    have hold : ∀ l : List Nat, (∀ i ∈ l, i < L) →
        l.map ((h.written ++ framesOf p)[·]?) = l.map (h.written[·]?) := by
      intro l hl
      apply List.map_congr_left
      intro i hi
      exact List.getElem?_append_left (hl i hi)
    have hnew : (framesOf p).map some = new.map ((h.written ++ framesOf p)[·]?) := by
      apply List.ext_getElem
      · simp [new]
      · intro i i1 i2
        simp only [List.length_map, length_framesOf] at i1
        simp [new, L, i1]
    have hall : (out ++ (inn ++ new)).Pairwise (· < ·) := by
      rw [← List.append_assoc, List.pairwise_append]
      refine ⟨h1, List.pairwise_lt_range', ?_⟩
      intro i hi j hj
      have := hlt i hi
      have := (List.mem_range'_1.mp hj).1
      omega
    have hperm : (out ++ (inn ++ new) ++ lost).Perm (List.range (L + p.frames)) := by
      have e : List.range (L + p.frames) = List.range L ++ new := by
        simp only [new, List.range_eq_range']
        rw [← List.range'_append_1]
        simp
      rw [e]
      refine List.Perm.trans ?_ (h2.append_right new)
      rw [← List.append_assoc out, List.append_assoc _ new, List.append_assoc _ lost]
      exact List.perm_append_comm.append_left _
    obtain ⟨m, hm⟩ := keep_eq_take_or_drop h.queue.policy h.queue.cap inn new
    -- What is not kept, and that it completes what is kept.
    have hrest : ∃ rest, (keep h.queue.policy h.queue.cap inn new ++ rest).Perm (inn ++ new) := by
      rcases hm with hm | hm
      · exact ⟨(inn ++ new).drop m, by rw [hm, List.take_append_drop]⟩
      · refine ⟨(inn ++ new).take m, ?_⟩
        rw [hm]
        exact List.perm_append_comm.trans (by rw [List.take_append_drop])
    have hsub : (keep h.queue.policy h.queue.cap inn new).Sublist (inn ++ new) := by
      rcases hm with hm | hm
      · rw [hm]; exact List.take_sublist _ _
      · rw [hm]; exact List.drop_sublist _ _
    obtain ⟨rest, hrest⟩ := hrest
    refine ⟨?_, a.delivered, a.underruns, ?_, out,
      keep h.queue.policy h.queue.cap inn new, rest ++ lost, ?_, ?_, ?_, ?_⟩
    · show h.queue.accepted + p.frames = (h.written ++ framesOf p).length
      rw [a.accepted, List.length_append, length_framesOf]
    · intro h0
      have h0' : (h.queue.write p hp).dropped = 0 := h0
      have hd := h.queue.dropped_write p hp
      have hle := (h.queue.write p hp).queued_le_cap
      have hcap : (h.queue.write p hp).cap = h.queue.cap := rfl
      have hge : h.queue.dropped ≤ (h.queue.write p hp).dropped := Nat.le_add_right _ _
      have hf := (h.queue.write_of_fits p hp (by unfold free; omega)).1
      show h.played ++ (h.queue.write p hp).contents = h.written ++ framesOf p
      rw [hf, ← List.append_assoc, a.lossless (by omega)]
    · exact hall.sublist (hsub.append_left out)
    · show (out ++ _ ++ (rest ++ lost)).Perm (List.range (h.written ++ framesOf p).length)
      rw [List.length_append, length_framesOf]
      refine List.Perm.trans ?_ hperm
      rw [← List.append_assoc, List.append_assoc out]
      exact (hrest.append_left out).append_right lost
    · show h.played.map some = out.map ((h.written ++ framesOf p)[·]?)
      rw [hold out fun i hi => hlt i (List.mem_append_left _ hi)]; exact h3
    · show (h.queue.write p hp).contents.map some = _
      rw [contents_write, map_keep, map_keep, hnew, h4]
      show _ = keep _ _ (inn.map ((h.written ++ framesOf p)[·]?)) _
      rw [hold inn fun i hi => hlt i (List.mem_append_right _ hi)]
      rfl

/-- M-5 over histories: whatever operations follow the creation of a queue, every frame is
accounted for. -/
theorem accounted {cap : Nat} {policy : Overflow} {q : Queue lim s}
    (hq : create lim s cap policy = .ok q) (ops : List (Op s)) :
    Accounted (run { queue := q } ops) := by
  have h0 : Accounted ({ queue := q } : History lim s) := by
    obtain ⟨_, _, h3, h4, h5, _, h7⟩ := create_eq_ok hq
    refine ⟨h4, h5, h7, fun _ => h3, [], [], [], List.Pairwise.nil, List.Perm.refl _, rfl, ?_⟩
    rw [show ({ queue := q } : History lim s).queue.contents = [] from h3]; rfl
  unfold run
  generalize ({ queue := q } : History lim s) = h at h0
  induction ops generalizing h with
  | nil => exact h0
  | cons op ops ih => exact ih _ (h0.step op)

/-- No operation changes the cap or the policy, over any run. -/
theorem run_config (h : History lim s) (ops : List (Op s)) :
    (h.run ops).queue.cap = h.queue.cap ∧ (h.run ops).queue.policy = h.queue.policy := by
  unfold run
  induction ops generalizing h with
  | nil => exact ⟨rfl, rfl⟩
  | cons op ops ih =>
    have h1 : (h.step op).queue.cap = h.queue.cap ∧
        (h.step op).queue.policy = h.queue.policy := by
      cases op with
      | write p hp => exact ⟨rfl, rfl⟩
      | take n => exact ⟨rfl, rfl⟩
      | flush => exact ⟨rfl, rfl⟩
      | demand n =>
        show (h.queue.demand n).2.cap = _ ∧ (h.queue.demand n).2.policy = _
        unfold demand; split <;> exact ⟨rfl, rfl⟩
    rw [List.foldl_cons]
    exact ⟨(ih _).1.trans h1.1, (ih _).2.trans h1.2⟩

/-- The delivered frames are a sublist of the written ones: in order, none added. -/
theorem Accounted.played_sublist {h : History lim s} (a : Accounted h) :
    (h.played ++ h.queue.contents).Sublist h.written := by
  obtain ⟨out, inn, lost, h1, _, h3, h4⟩ := a.positions
  have h5 : (h.played ++ h.queue.contents).map some = (out ++ inn).map (h.written[·]?) := by
    rw [List.map_append, List.map_append, h3, h4]
  generalize h.played ++ h.queue.contents = l at h5
  generalize out ++ inn = is at h1 h5
  generalize h.written = w at h5
  clear h3 h4 a
  -- Walk along `w`; positions shift by one at each step.
  induction w generalizing l is with
  | nil =>
    cases l with
    | nil => exact List.Sublist.slnil
    | cons x l =>
      cases is with
      | nil => simp at h5
      | cons i is => simp at h5
  | cons y w ih =>
    have shift : ∀ (js : List Nat) (l : List (List UInt8)), js.Pairwise (· < ·) →
        (∀ j ∈ js, 0 < j) → l.map some = js.map ((y :: w)[·]?) → l.Sublist w := by
      intro js l hp hj hm
      refine ih l (js.map (· - 1)) ?_ ?_
      · rw [List.pairwise_map]
        refine hp.imp_of_mem ?_
        intro i j hi hj' hij
        have := hj i hi
        omega
      · rw [hm, List.map_map]
        apply List.map_congr_left
        intro j hj'
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (hj j hj'))
        simp
    cases is with
    | nil =>
      have : l = [] := by simpa using h5
      rw [this]; exact List.nil_sublist _
    | cons i is =>
      have hi := List.pairwise_cons.mp h1
      cases i with
      | zero =>
        cases l with
        | nil => simp at h5
        | cons x l =>
          simp only [List.map_cons, List.getElem?_cons_zero, List.cons.injEq,
            Option.some.injEq] at h5
          rw [h5.1]
          exact (shift is l hi.2 hi.1 h5.2).cons_cons y
      | succ i =>
        refine (shift ((i + 1) :: is) l h1 ?_ h5).cons y
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · omega
        · have := hi.1 j hj; omega

end History

end Queue

end LeanGtk.Audio
