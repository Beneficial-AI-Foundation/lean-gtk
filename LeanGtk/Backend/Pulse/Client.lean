import LeanGtk.Backend.Pulse.Wire.Message
import LeanGtk.Backend.Pulse.Wire.Request

/-!
# The sound-server client: handshake, tags, replies (Plan.md §4.15 M-7 (a), (d); §3.4, §3.7)

A pure machine between the socket and the playback streams, written from
`docs/sound-protocol.md` (sections 4.7, 6.2 to 6.5, 7 and 8). Bytes received go in
(`State.receive`); typed events and bytes to send come out. The driver moves the bytes and
decides nothing.

**Phases** (`Phase`).

* `authenticating`: `start` has given the authentication request (version 13 and the cookie)
  with tag 1; nothing else is sent until it is answered.
* `naming`: authenticated; the client name has been sent with tag 2.
* `ready`: requests and audio may be sent. The phase holds the next tag to try and the
  outstanding requests, so there are none in any other phase.
* `failed`: final. Nothing is sent and nothing received is looked at.

**Tags.** Each outstanding request is an `Entry`: its tag, its command and the caller's own key
(any type `κ`; for the streams, a stream id and a purpose). `State.request` picks a tag that no
outstanding request has, never `0xFFFFFFFF`, also after the numbers have wrapped around. At
most `maxOutstanding lim` requests are outstanding: eight for each stream the limits allow. One
more is refused before anything is encoded.

**Answers.** A reply or an error is matched by its tag. The body of a reply is decoded with the
shape of its own request (`shapeOf`), and the caller gets the entry with the answer. An answer
whose tag is not outstanding, because it never was or because it has been answered, ends the
session with a protocol error. (Section 7 of the protocol document says that such an answer is
dropped; this client is stricter.) Every other message is passed on as a `notice`, in order, and
changes nothing here; credit and stream state belong to the playback streams (task 20.13).
Audio packets from the server are for nobody and are dropped.

**Failure.** `Failure` says why. An authentication refused with "access denied" although only the
zero cookie could be sent may be a race inside the server (section 9): `Failure.reconnect` is then
true, and the session loop may connect once more after a short wait. The client keeps no
memory of earlier connections.

**Receiving** scans the bytes left over from before followed by the new ones. What is kept is
one incomplete frame, fewer than `Limits.audioReply` + 20 bytes. How the stream is cut into
reads does not matter (`State.receive_append`). An offset inside an error counts from the start
of its frame (descriptor errors) or of its payload, so it does not depend on the cuts either.
`frames` is the reference scanner and `scanFrom` the one that runs (`scanFrom_eq`).

**For the playback streams (20.13).** Credit and lifetime (M-7 (b), (c)) are not checked here:
`State.audio` sends any audio the frame encoder accepts, and `State.request` any valid request.
-/

namespace LeanGtk.Pulse.Client
open Wire
open Wire.Request (Cookie Command)

/-! ## Scanning a stream that arrives in pieces -/

section Scanning
open Bytes

private def word (b : ByteArray) (p : Nat) : Result UInt32 :=
  (Reader.u32be (.ofBytesAt b p Frame.source)).map Prod.fst

private theorem word_congr {b t : ByteArray} {p q : Nat} (hb : p + 4 ≤ b.size)
    (ht : q + 4 ≤ t.size) (h : ∀ i, i < 4 → b[p + i]? = t[q + i]?) : word b p = word t q := by
  have hp : min p b.size = p := by omega
  have hq : min q t.size = q := by omega
  unfold word Reader.u32be
  rw [Reader.take_pos _ _ _ (by show min p b.size + 4 ≤ b.size; omega),
    Reader.take_pos _ _ _ (by show min q t.size + 4 ≤ t.size; omega)]
  have e : ∀ i (h4 : i < 4), b[p + i]'(by omega) = t[q + i]'(by omega) := by
    intro i h4
    have := h i h4
    rw [getElem?_pos b (p + i) (by omega), getElem?_pos t (q + i) (by omega)] at this
    exact Option.some.inj this
  simp only [Except.map, Reader.be32, Reader.byte, Reader.ofBytesAt, hp, hq]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]

private theorem readDescriptor_eq (b : ByteArray) (s : Nat) : Frame.readDescriptor b s = (do
    let length ← word b s
    let channel ← word b (s + 4)
    let offsetHi ← word b (s + 8)
    let offsetLo ← word b (s + 12)
    let flags ← word b (s + 16)
    return ⟨length, channel, offsetHi, offsetLo, flags⟩) := rfl

private theorem readDescriptor_congr {b t : ByteArray} {p q : Nat} (hb : p + 20 ≤ b.size)
    (ht : q + 20 ≤ t.size) (h : ∀ i, i < 20 → b[p + i]? = t[q + i]?) :
    Frame.readDescriptor b p = Frame.readDescriptor t q := by
  have w : ∀ k, k ≤ 16 → word b (p + k) = word t (q + k) := fun k hk =>
    word_congr (by omega) (by omega) fun i hi => by
      have := h (k + i) (by omega)
      rwa [← Nat.add_assoc, ← Nat.add_assoc] at this
  rw [readDescriptor_eq, readDescriptor_eq, w 4 (by omega), w 8 (by omega), w 12 (by omega),
    w 16 (by omega), show word b p = word t q from w 0 (by omega)]

private theorem bytesN_eq {b : ByteArray} {p n : Nat} (h : p + n ≤ b.size) :
    (Reader.bytesN (.ofBytesAt b p Frame.source) n).map Prod.fst = .ok (b.extract p (p + n)) := by
  have hp : min p b.size = p := by omega
  unfold Reader.bytesN
  rw [Reader.take_pos _ _ _ (by show min p b.size + n ≤ b.size; omega)]
  simp only [Except.map, Reader.ofBytesAt, hp]

private theorem scan_unfold (lim : Limits) (b : ByteArray) (s : Nat) : Frame.scan lim b s =
    if s > b.size then .error (.malformed Frame.source s "past end")
    else if b.size < s + 20 then .ok (.need (s + 20))
    else match Frame.readDescriptor b s with
      | .error e => .error e
      | .ok d => match d.head lim s with
        | .error e => .error e
        | .ok h =>
          if b.size < s + 20 + d.length.toNat then .ok (.need (s + 20 + d.length.toNat))
          else match (Reader.bytesN (.ofBytesAt b (s + 20) Frame.source) d.length.toNat).map
              Prod.fst with
            | .error e => .error e
            | .ok p => .ok (.done (h.frame p) (s + 20 + d.length.toNat)) := rfl

/-- What a scanning step does once a whole descriptor is there. -/
private theorem scan_whole {lim : Limits} {b : ByteArray} {s : Nat} {d : Descriptor}
    (hs : s + 20 ≤ b.size) (rd : Frame.readDescriptor b s = .ok d) : Frame.scan lim b s =
    match d.head lim s with
    | .error e => .error e
    | .ok h =>
      if b.size < s + 20 + d.length.toNat then .ok (.need (s + 20 + d.length.toNat))
      else .ok (.done (h.frame (b.extract (s + 20) (s + 20 + d.length.toNat)))
        (s + 20 + d.length.toNat)) := by
  have h1 : ¬ s > b.size := by omega
  have h2 : ¬ b.size < s + 20 := by omega
  rw [scan_unfold]
  simp only [h1, h2, ↓reduceIte, rd]
  cases d.head lim s with
  | error e => rfl
  | ok h =>
    dsimp only
    split
    · rfl
    · rw [bytesN_eq (by omega)]

/-- An error of the frame at offset `start`, with its offset counted from the frame. -/
def fromFrame (start : Nat) : Error → Error
  | .malformed source offset message => .malformed source (offset - start) message
  | e => e

private def relative (s : Nat) : Result Frame.Scan → Result Frame.Scan
  | .error e => .error (fromFrame s e)
  | .ok (.need n) => .ok (.need (n - s))
  | .ok (.done f n) => .ok (.done f (n - s))

private theorem head_shift (d : Descriptor) (lim : Limits) (s : Nat) :
    (match d.head lim s with | .error e => .error (fromFrame s e) | .ok h => .ok h) =
      d.head lim 0 := by
  unfold Descriptor.head
  cases hc : lim.check .audioReply d.length.toNat with
  | error e =>
    obtain ⟨rfl, -⟩ := Limits.check_eq_error hc
    rfl
  | ok u =>
    dsimp only
    repeat' split
    all_goals first | (simp_all; done) | (simp_all; subst_vars; simp [fromFrame])

private theorem getElem?_extract (b : ByteArray) (s i : Nat) :
    (b.extract s b.size)[i]? = b[s + i]? := by
  by_cases h : s + i < b.size
  · rw [getElem?_pos b _ h, getElem?_pos _ i (by rw [ByteArray.size_extract]; omega),
      ByteArray.getElem_extract]
  · rw [getElem?_neg b _ h, getElem?_neg _ i (by rw [ByteArray.size_extract]; omega)]

/-- A scanning step depends only on the bytes from its start on. -/
private theorem scan_relative {lim : Limits} {b : ByteArray} {s : Nat} (hs : s ≤ b.size) :
    relative s (Frame.scan lim b s) = Frame.scan lim (b.extract s b.size) 0 := by
  have sz : (b.extract s b.size).size = b.size - s := by rw [ByteArray.size_extract]; omega
  by_cases h : s + 20 ≤ b.size
  · obtain ⟨d, rd⟩ := Frame.readDescriptor_ok h
    have rd' : Frame.readDescriptor (b.extract s b.size) 0 = .ok d := by
      rw [← rd]
      exact readDescriptor_congr (by omega) h fun i _ => by rw [getElem?_extract, Nat.zero_add]
    rw [scan_whole h rd, scan_whole (by omega) rd', ← head_shift d lim s]
    cases d.head lim s with
    | error e => rfl
    | ok h =>
      dsimp only
      by_cases big : b.size < s + 20 + d.length.toNat
      · have big' : (b.extract s b.size).size < 0 + 20 + d.length.toNat := by omega
        simp only [big, big', ↓reduceIte, relative]
        congr 2; omega
      · have big' : ¬ (b.extract s b.size).size < 0 + 20 + d.length.toNat := by omega
        simp only [big, big', ↓reduceIte, relative]
        rw [ByteArray.extract_extract]
        congr 3 <;> first | omega | (congr 1 <;> omega) | skip
  · rw [scan_unfold, scan_unfold]
    have h1 : ¬ s > b.size := by omega
    have h2 : b.size < s + 20 := by omega
    have h3 : ¬ 0 > (b.extract s b.size).size := by omega
    have h4 : (b.extract s b.size).size < 0 + 20 := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte, relative]
    congr 2; omega

private theorem getElem?_left (t u : ByteArray) {i : Nat} (h : i < t.size) :
    (t ++ u)[i]? = t[i]? := by
  rw [getElem?_pos t i h, getElem?_pos _ i (by rw [ByteArray.size_append]; omega),
    ByteArray.getElem_append_left h]

/-- A frame that is there, and an error, do not depend on what follows. -/
private theorem scan_suffix {lim : Limits} {t : ByteArray} (u : ByteArray) :
    (∀ e, Frame.scan lim t 0 = .error e → Frame.scan lim (t ++ u) 0 = .error e) ∧
    (∀ f n, Frame.scan lim t 0 = .ok (.done f n) →
      Frame.scan lim (t ++ u) 0 = .ok (.done f n)) := by
  by_cases h : 0 + 20 ≤ t.size
  · have h' : 0 + 20 ≤ (t ++ u).size := by rw [ByteArray.size_append]; omega
    obtain ⟨d, rd⟩ := Frame.readDescriptor_ok h
    have rd' : Frame.readDescriptor (t ++ u) 0 = .ok d := by
      rw [← rd]
      exact readDescriptor_congr h' h fun i _ => getElem?_left _ _ (by omega)
    rw [scan_whole h rd, scan_whole h' rd']
    cases d.head lim 0 with
    | error e => exact ⟨fun _ h => h, fun _ _ h => (by cases h)⟩
    | ok hd =>
      dsimp only
      refine ⟨fun e h => by (split at h <;> cases h), fun f n h => ?_⟩
      split at h
      · cases h
      · rename_i big
        have big' : ¬ (t ++ u).size < 0 + 20 + d.length.toNat := by
          rw [ByteArray.size_append]; omega
        simp only [big', ↓reduceIte]
        rw [← h]
        have : (t ++ u).extract (0 + 20) (0 + 20 + d.length.toNat) =
            t.extract (0 + 20) (0 + 20 + d.length.toNat) := by
          have none : u.extract (0 + 20 - t.size) 0 = .empty :=
            ByteArray.extract_eq_empty_iff.mpr (by omega)
          rw [ByteArray.extract_append, show 0 + 20 + d.length.toNat - t.size = 0 by omega,
            none, ByteArray.append_empty]
        rw [this]
  · rw [scan_unfold]
    have h1 : ¬ 0 > t.size := by omega
    have h2 : t.size < 0 + 20 := by omega
    simp only [h1, h2, ↓reduceIte]
    exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩

/-- Every error of the scanner names the sound server or the limit on a frame. -/
private theorem scan_error {lim : Limits} {b : ByteArray} {e : Error}
    (h : Frame.scan lim b 0 = .error e) : (∃ o m, e = .malformed Frame.source o m) ∨
      ∃ n, e = .limitExceeded .audioReply n lim.audioReply := by
  by_cases hs : 0 + 20 ≤ b.size
  · obtain ⟨d, rd⟩ := Frame.readDescriptor_ok hs
    rw [scan_whole hs rd] at h
    split at h
    · rename_i e' he
      cases h
      unfold Descriptor.head at he
      split at he
      · rename_i hc
        cases he
        exact .inr ⟨_, (Limits.check_eq_error hc).1⟩
      · repeat' split at he
        all_goals first | (cases he; exact .inl ⟨_, _, rfl⟩) | cases he
    · split at h <;> cases h
  · rw [scan_unfold] at h
    have h1 : ¬ 0 > b.size := by omega
    have h2 : b.size < 0 + 20 := by omega
    simp only [h1, h2, ↓reduceIte] at h
    cases h

private theorem done_bounds {lim : Limits} {b : ByteArray} {s n : Nat} {f : Frame}
    (h : Frame.scan lim b s = .ok (.done f n)) : s + 20 < n ∧ n ≤ b.size := by
  obtain ⟨d, -, -, -, -, -, h1, h2, -⟩ := Frame.scan_progress h
  exact ⟨h1, h2⟩

/-- The whole frames at the start of a buffer, and what comes after them: an incomplete
frame, or the reason why no frame can start there. A specification; `scanFrom` runs. -/
def frames (lim : Limits) (b : ByteArray) : List Frame × Result ByteArray :=
  match _h : Frame.scan lim b 0 with
  | .error e => ([], .error e)
  | .ok (.need _) => ([], .ok b)
  | .ok (.done f n) =>
    let more := frames lim (b.extract n b.size)
    (f :: more.1, more.2)
termination_by b.size
decreasing_by
  have := done_bounds _h
  rw [ByteArray.size_extract]
  omega

/-- The scanner that runs: one pass over the buffer from offset `start`, copying only
payloads and the incomplete frame at the end. `found` has the frames so far, newest first. -/
def scanFrom (lim : Limits) (b : ByteArray) (start : Nat) (found : List Frame) :
    List Frame × Result ByteArray :=
  match _h : Frame.scan lim b start with
  | .error e => (found.reverse, .error (fromFrame start e))
  | .ok (.need _) => (found.reverse, .ok (if start = 0 then b else b.extract start b.size))
  | .ok (.done f n) => scanFrom lim b n (f :: found)
termination_by b.size - start
decreasing_by
  have := done_bounds _h
  omega

private theorem frames_error {lim : Limits} {b : ByteArray} {e : Error}
    (h : Frame.scan lim b 0 = .error e) : frames lim b = ([], .error e) := by
  rw [frames]; split <;> simp_all

private theorem frames_need {lim : Limits} {b : ByteArray} {n : Nat}
    (h : Frame.scan lim b 0 = .ok (.need n)) : frames lim b = ([], .ok b) := by
  rw [frames]; split <;> simp_all

private theorem frames_done {lim : Limits} {b : ByteArray} {f : Frame} {n : Nat}
    (h : Frame.scan lim b 0 = .ok (.done f n)) : frames lim b =
      (f :: (frames lim (b.extract n b.size)).1, (frames lim (b.extract n b.size)).2) := by
  rw [frames]; split <;> simp_all

/-- The one-pass scanner gives the frames of the reference. -/
theorem scanFrom_eq (lim : Limits) (b : ByteArray) (start : Nat) (found : List Frame)
    (hs : start ≤ b.size) : scanFrom lim b start found =
      (found.reverse ++ (frames lim (b.extract start b.size)).1,
        (frames lim (b.extract start b.size)).2) := by
  fun_induction scanFrom lim b start found with
  | case1 start found e h =>
    have r := scan_relative (lim := lim) hs
    rw [h] at r
    rw [frames_error r.symm, List.append_nil]
  | case2 start found n h =>
    have r := scan_relative (lim := lim) hs
    rw [h] at r
    rw [frames_need r.symm, List.append_nil]
    split
    · rename_i h0
      rw [h0, ByteArray.extract_zero_size]
    · rfl
  | case3 start found f n h ih =>
    have r := scan_relative (lim := lim) hs
    have bd := done_bounds h
    rw [h] at r
    rw [ih bd.2, frames_done r.symm, ByteArray.extract_extract]
    have e1 : start + (n - start) = n := by omega
    have e2 : min (start + (b.extract start b.size).size) b.size = b.size := by
      rw [ByteArray.size_extract]; omega
    rw [e1, e2]
    simp

/-- **Cutting the stream.** Scanning a buffer and more bytes after it is scanning the buffer,
then what was left of it followed by those bytes. An error ends the stream. -/
theorem frames_append (lim : Limits) (t u : ByteArray) : frames lim (t ++ u) =
    match (frames lim t).2 with
    | .error e => ((frames lim t).1, .error e)
    | .ok rest => ((frames lim t).1 ++ (frames lim (rest ++ u)).1, (frames lim (rest ++ u)).2) := by
  fun_induction frames lim t with
  | case1 t e h => rw [frames_error ((scan_suffix u).1 _ h)]
  | case2 t n h => rfl
  | case3 t f n h more ih =>
    have bd := done_bounds h
    rw [frames_done ((scan_suffix u).2 _ _ h)]
    have e : (t ++ u).extract n (t ++ u).size = t.extract n t.size ++ u := by
      rw [ByteArray.extract_append, ByteArray.size_append,
        show n - t.size = 0 by omega, show t.size + u.size - t.size = u.size by omega,
        ByteArray.extract_zero_size]
      congr 1
      ext1
      simp only [ByteArray.data_extract]
      refine Array.extract_eq_extract_right.mpr ?_
      have : t.data.size = t.size := rfl
      omega
    rw [e, ih]
    show _ = match more.2 with
      | Except.error e => (f :: more.1, Except.error e)
      | Except.ok rest => (f :: more.1 ++ (frames lim (rest ++ u)).1, (frames lim (rest ++ u)).2)
    cases more.2 <;> rfl

/-- What is left over is less than one descriptor and one largest payload. -/
theorem frames_rest {lim : Limits} {b rest : ByteArray} (h : (frames lim b).2 = .ok rest) :
    rest.size < lim.audioReply + 20 := by
  fun_induction frames lim b with
  | case1 b e hs => cases h
  | case2 b n hs =>
    cases h
    obtain ⟨-, h1, -, h2⟩ := Frame.scan_progress hs
    omega
  | case3 b f n hs more ih => exact ih h

/-- Every error that ends the stream names the sound server or the limit on a frame. -/
theorem frames_error_of {lim : Limits} {b : ByteArray} {e : Error}
    (h : (frames lim b).2 = .error e) : (∃ o m, e = .malformed Frame.source o m) ∨
      ∃ n, e = .limitExceeded .audioReply n lim.audioReply := by
  fun_induction frames lim b with
  | case1 b e' hs => cases h; exact scan_error hs
  | case2 b n hs => cases h
  | case3 b f n hs more ih => exact ih h

/-- One encoded frame is found whole, with nothing left over. -/
theorem frames_encode {lim : Limits} {f : Frame} {b : ByteArray}
    (ok : Frame.encode lim f = .ok b) : frames lim b = ([f], .ok .empty) := by
  have h := Frame.scan_encode ok .empty
  rw [ByteArray.append_empty] at h
  have h0 : Frame.scan lim .empty 0 = .ok (.need 20) := rfl
  have e : b.extract b.size b.size = .empty := ByteArray.extract_eq_empty_iff.mpr (by omega)
  rw [frames_done h, e, frames_need h0]

end Scanning

/-! ## Phases -/

/-- The tag of the authentication request. -/
def authTag : UInt32 := 1

/-- The tag of the request that names the client. -/
def nameTag : UInt32 := 2

/-- The most requests that may be outstanding: eight for each stream the limits allow, at
least 1 and at most 65535. -/
def maxOutstanding (lim : Limits) : Nat := max 1 (min (8 * lim.audioStreams) 65535)

/-- What the reply to a command holds. -/
def shapeOf : Command → ReplyShape
  | .auth => .auth
  | .setClientName => .clientName
  | .create => .created
  | .latency => .latency
  | .delete | .cork | .flush | .drain => .ack

/-- An outstanding request. -/
structure Entry (κ : Type) where
  /-- The tag it was sent with. -/
  tag : UInt32
  /-- Its command, which decides how its reply is read (`shapeOf`). -/
  command : Command
  /-- What the caller wants to be told with the answer. -/
  key : κ
  deriving DecidableEq, Repr

/-- Why a connection is over. -/
inductive Failure where
  /-- The server refused the authentication with this error code. `zeroCookie`: only the
  cookie of 256 zeros had been sent. -/
  | denied (code : UInt32) (zeroCookie : Bool)
  /-- The server refused the client's name with this error code. -/
  | unnamed (code : UInt32)
  /-- The server broke the protocol or exceeded a limit. -/
  | peer (error : Error)
  /-- The connection was closed or lost (`State.disconnect`). -/
  | closed
  deriving DecidableEq, Repr

/-- Whether the session loop should connect once more after a short wait: access was denied
and the client had no real cookie. The loop counts the attempts. -/
def Failure.reconnect : Failure → Bool
  | .denied code zeroCookie => zeroCookie && code == ServerError.accessDenied
  | _ => false

/-- How far the connection has come. -/
inductive Phase (κ : Type) where
  /-- The authentication request is sent. `hello` is the packet that names the client, to be
  sent once it is answered. -/
  | authenticating (zeroCookie : Bool) (hello : ByteArray)
  /-- The client's name is sent. -/
  | naming
  /-- Requests may be sent. `next` is the first tag to try; `pending` are the outstanding
  requests, newest first. -/
  | ready (next : UInt32) (pending : List (Entry κ))
  /-- The connection is over. -/
  | failed (reason : Failure)
  deriving DecidableEq

variable {κ : Type}

namespace Phase

/-- The caller's outstanding requests. -/
def pending : Phase κ → List (Entry κ)
  | .ready _ pending => pending
  | _ => []

/-- The tags of all outstanding requests, those of the handshake included. -/
def tags : Phase κ → List UInt32
  | .authenticating _ _ => [authTag]
  | .naming => [nameTag]
  | .ready _ pending => pending.map (·.tag)
  | .failed _ => []

/-- Whether the authentication has not been answered. -/
def isAuthenticating : Phase κ → Bool
  | .authenticating _ _ => true
  | _ => false

/-- Whether requests may be sent. -/
def isReady : Phase κ → Bool
  | .ready _ _ => true
  | _ => false

/-- Whether the connection is over. -/
def isFailed : Phase κ → Bool
  | .failed _ => true
  | _ => false

/-- Distinct tags, none of them reserved, and not too many. -/
def WellFormed (lim : Limits) (p : Phase κ) : Prop :=
  p.tags.Nodup ∧ Request.reservedTag ∉ p.tags ∧ p.tags.length ≤ maxOutstanding lim

end Phase

/-! ## Events -/

/-- What the client tells its caller, in the order of the server's messages. -/
inductive Event (κ : Type) where
  /-- The server accepted the authentication; its protocol version. -/
  | authenticated (version : Nat)
  /-- The client is named and may send requests; the server's index of it. -/
  | ready (index : UInt32)
  /-- The server carried out this request. -/
  | reply (request : Entry κ) (body : Reply)
  /-- The server refused this request with an error code. -/
  | error (request : Entry κ) (code : UInt32)
  /-- A message that answers nothing: never a `reply` or an `error`. -/
  | notice (message : ServerMessage)
  /-- The connection is over. Always the last event. -/
  | failed (reason : Failure)
  deriving DecidableEq

/-- The request an event answers. -/
def Event.answers : Event κ → Option (Entry κ)
  | .reply e _ | .error e _ => some e
  | _ => none

/-- The requests answered by some events, in order. -/
def answered (events : Array (Event κ)) : List (Entry κ) := events.toList.filterMap Event.answers

/-- Whether an event ends the connection. -/
def Event.isFailed : Event κ → Bool
  | .failed _ => true
  | _ => false

/-! ## One frame -/

/-- The outcome of some input: the phase after it, the events, and bytes to send. -/
structure Out (κ : Type) where
  /-- The phase afterwards. -/
  phase : Phase κ
  /-- What the caller is told. -/
  events : Array (Event κ) := #[]
  /-- What is sent to the server. -/
  send : ByteArray := .empty

/-- One outcome, then another that started from its phase. -/
def Out.append (a b : Out κ) : Out κ := ⟨b.phase, a.events ++ b.events, a.send ++ b.send⟩

/-- The connection ends here. -/
def Out.fail (reason : Failure) : Out κ := { phase := .failed reason, events := #[.failed reason] }

/-- An answer whose tag is not outstanding. -/
def strayAnswer : Failure :=
  .peer (.protocol Frame.source "an answer to a request that is not outstanding")

/-- Whether an entry has this tag. -/
def Entry.has (tag : UInt32) (e : Entry κ) : Bool := e.tag == tag

/-- A reply with this tag and payload. -/
def onReply (lim : Limits) (p : Phase κ) (tag : UInt32) (payload : ByteArray) : Out κ :=
  match p with
  | .authenticating _ hello =>
    if tag = authTag then
      match decodeReply lim .auth payload with
      | .ok (.auth version) =>
        { phase := .naming, events := #[.authenticated version], send := hello }
      | .ok _ => .fail strayAnswer
      | .error e => .fail (.peer e)
    else .fail strayAnswer
  | .naming =>
    if tag = nameTag then
      match decodeReply lim .clientName payload with
      | .ok (.clientName index) => { phase := .ready 3 [], events := #[.ready index] }
      | .ok _ => .fail strayAnswer
      | .error e => .fail (.peer e)
    else .fail strayAnswer
  | .ready next pending =>
    match pending.find? (Entry.has tag) with
    | none => .fail strayAnswer
    | some e =>
      match decodeReply lim (shapeOf e.command) payload with
      | .ok body =>
        { phase := .ready next (pending.eraseP (Entry.has tag)), events := #[.reply e body] }
      | .error e => .fail (.peer e)
  | .failed reason => { phase := .failed reason }

/-- An error with this tag and code. -/
def onError (p : Phase κ) (tag code : UInt32) : Out κ :=
  match p with
  | .authenticating zeroCookie _ =>
    if tag = authTag then .fail (.denied code zeroCookie) else .fail strayAnswer
  | .naming => if tag = nameTag then .fail (.unnamed code) else .fail strayAnswer
  | .ready next pending =>
    match pending.find? (Entry.has tag) with
    | none => .fail strayAnswer
    | some e =>
      { phase := .ready next (pending.eraseP (Entry.has tag)), events := #[.error e code] }
  | .failed reason => { phase := .failed reason }

/-- One frame from the server. After a failure nothing is looked at. -/
def handle (lim : Limits) (p : Phase κ) (f : Frame) : Out κ :=
  if p.isFailed then { phase := p }
  else match ServerMessage.ofFrame lim f with
    | .error e => .fail (.peer e)
    | .ok none => { phase := p }
    | .ok (some (.reply tag)) => onReply lim p tag f.payload
    | .ok (some (.error tag code)) => onError p tag code
    | .ok (some message) => { phase := p, events := #[.notice message] }

/-- Several frames, in order. -/
def run (lim : Limits) (p : Phase κ) (fs : List Frame) : Out κ :=
  fs.foldl (fun o f => o.append (handle lim o.phase f)) { phase := p }

/-- The end of a scan: the bytes left over are kept, a scanning error ends the connection, and
a connection that is over keeps nothing. -/
def finish (o : Out κ) (tail : Result ByteArray) : Out κ × ByteArray :=
  if o.phase.isFailed then (o, .empty)
  else match tail with
    | .ok rest => (o, rest)
    | .error e => (o.append (.fail (.peer e)), .empty)

/-! ### Facts about one frame -/

/-- Outcomes in a row need no brackets. -/
theorem Out.append_assoc (a b c : Out κ) : (a.append b).append c = a.append (b.append c) := by
  simp [Out.append, Array.append_assoc, ByteArray.append_assoc]

/-- Doing nothing afterwards changes nothing. -/
theorem Out.append_start (o : Out κ) : o.append { phase := o.phase } = o := by
  simp [Out.append]

/-- Doing nothing first changes nothing. -/
theorem Out.start_append (p : Phase κ) (o : Out κ) : Out.append { phase := p } o = o := by
  simp [Out.append]

private theorem run_from (lim : Limits) (o : Out κ) (fs : List Frame) :
    fs.foldl (fun o f => o.append (handle lim o.phase f)) o = o.append (run lim o.phase fs) := by
  induction fs generalizing o with
  | nil => exact o.append_start.symm
  | cons f fs ih =>
    unfold run
    rw [List.foldl_cons, List.foldl_cons, ih, ih, Out.append_assoc, Out.start_append]
    rfl

/-- No frame, no effect. -/
theorem run_nil (lim : Limits) (p : Phase κ) : run lim p [] = { phase := p } := rfl

/-- The first frame, then the rest from the phase it leads to. -/
theorem run_cons (lim : Limits) (p : Phase κ) (f : Frame) (fs : List Frame) :
    run lim p (f :: fs) = (handle lim p f).append (run lim (handle lim p f).phase fs) := by
  rw [← run_from]
  unfold run
  rw [List.foldl_cons, Out.start_append]

/-- Some frames, then the others from the phase they lead to. -/
theorem run_append (lim : Limits) (p : Phase κ) (fs gs : List Frame) :
    run lim p (fs ++ gs) = (run lim p fs).append (run lim (run lim p fs).phase gs) := by
  rw [← run_from]
  exact List.foldl_append

/-- A run of one frame handles that frame. -/
theorem run_one (lim : Limits) (p : Phase κ) (f : Frame) : run lim p [f] = handle lim p f := by
  rw [run_cons]
  exact Out.append_start _

/-- After a failure no frame has an effect. -/
theorem run_failed (lim : Limits) (reason : Failure) (fs : List Frame) :
    run lim (.failed reason : Phase κ) fs = { phase := .failed reason } := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have e : handle lim (.failed reason : Phase κ) f = { phase := .failed reason } := rfl
    rw [run_cons, e, ih]
    exact Out.start_append _ _

/-- `isFailed` recognises the failed phase. -/
theorem Phase.isFailed_iff {p : Phase κ} : p.isFailed = true ↔ ∃ reason, p = .failed reason := by
  cases p <;> simp [isFailed]

/-- An induction over the frames: what holds of an outcome that did nothing, of every handled
frame and of two outcomes in a row holds of a run. -/
private theorem run_induction {lim : Limits} (P : Phase κ → Out κ → Prop)
    (idle : ∀ p, P p { phase := p }) (one : ∀ p f, P p (handle lim p f))
    (seq : ∀ p a b, P p a → P a.phase b → P p (a.append b)) (p : Phase κ) (fs : List Frame) :
    P p (run lim p fs) := by
  induction fs generalizing p with
  | nil => exact idle p
  | cons f fs ih => rw [run_cons]; exact seq _ _ _ (one p f) (ih _)

/-- The same for a whole input. -/
private theorem finish_induction {lim : Limits} (P : Phase κ → Out κ → Prop)
    (idle : ∀ p, P p { phase := p }) (one : ∀ p f, P p (handle lim p f))
    (seq : ∀ p a b, P p a → P a.phase b → P p (a.append b))
    (stop : ∀ (p : Phase κ) e, p.isFailed = false → ((∃ o m, e = .malformed Frame.source o m) ∨
      ∃ n, e = .limitExceeded .audioReply n lim.audioReply) → P p (.fail (.peer e)))
    (p : Phase κ) (b : ByteArray) :
    P p (finish (run lim p (frames lim b).1) (frames lim b).2).1 := by
  have h := run_induction P idle one seq p (frames lim b).1
  unfold finish
  split
  · exact h
  · rename_i hf
    split
    · exact h
    · rename_i e he
      exact seq _ _ _ h (stop _ _ (by simpa using hf) (frames_error_of he))

/-! ### The outstanding requests -/

private theorem find_split {l : List (Entry κ)} {tag : UInt32} {e : Entry κ}
    (h : l.find? (Entry.has tag) = some e) : e.tag = tag ∧ e ∈ l ∧
      l.Perm (e :: l.eraseP (Entry.has tag)) := by
  obtain ⟨he, as, bs, rfl, ha⟩ := List.find?_eq_some_iff_append.mp h
  refine ⟨eq_of_beq he, by simp, ?_⟩
  rw [List.eraseP_append_right _ (fun a h => by simpa using ha a h), List.eraseP_cons_of_pos he]
  exact List.perm_middle

private theorem erase_wf {lim : Limits} {next : UInt32} {l : List (Entry κ)} {tag : UInt32}
    (h : (Phase.ready next l).WellFormed lim) :
    (Phase.ready next (l.eraseP (Entry.has tag))).WellFormed lim := by
  have sub : ((l.eraseP (Entry.has tag)).map (·.tag)).Sublist (l.map (·.tag)) :=
    List.eraseP_sublist.map _
  exact ⟨h.1.sublist sub, fun m => h.2.1 (sub.subset m), Nat.le_trans sub.length_le h.2.2⟩

private theorem one_le (lim : Limits) : 1 ≤ maxOutstanding lim := Nat.le_max_left ..

/-- A failed connection has no outstanding request. -/
theorem Phase.wf_failed (lim : Limits) (reason : Failure) :
    (Phase.failed reason : Phase κ).WellFormed lim :=
  ⟨List.nodup_nil, by simp [tags], Nat.zero_le _⟩

/-- The first phase has one outstanding request, the authentication. -/
theorem Phase.wf_authenticating (lim : Limits) (z : Bool) (hello : ByteArray) :
    (Phase.authenticating z hello : Phase κ).WellFormed lim :=
  ⟨by simp [tags], by simp [tags, authTag, Request.reservedTag], one_le lim⟩

private theorem wf_naming (lim : Limits) : (Phase.naming : Phase κ).WellFormed lim :=
  ⟨by simp [Phase.tags], by simp [Phase.tags, nameTag, Request.reservedTag], one_le lim⟩

private theorem wf_start (lim : Limits) : (Phase.ready 3 [] : Phase κ).WellFormed lim :=
  ⟨List.nodup_nil, by simp [Phase.tags], Nat.zero_le _⟩

/-- What is true of the outcome of one frame, by cases. -/
private theorem handle_cases {lim : Limits} (P : Phase κ → Out κ → Prop)
    (idle : ∀ p, P p { phase := p })
    (fail : ∀ (p : Phase κ) r, p.isFailed = false → ((∃ c z, r = .denied c z) ∨
      (∃ c, r = .unnamed c) ∨ (∃ o m, r = .peer (.malformed Frame.source o m)) ∨
      (∃ m, r = .peer (.protocol Frame.source m)) ∨
      ∃ n, r = .peer (.limitExceeded .audioReply n lim.audioReply)) → P p (.fail r))
    (named : ∀ z hello v, P (.authenticating z hello)
      { phase := .naming, events := #[.authenticated v], send := hello })
    (ready : ∀ i, P .naming { phase := .ready 3 [], events := #[.ready i] })
    (reply : ∀ n l tag e body, l.find? (Entry.has tag) = some e → body.shape = shapeOf e.command →
      P (.ready n l) { phase := .ready n (l.eraseP (Entry.has tag)), events := #[.reply e body] })
    (error : ∀ n l tag e code, l.find? (Entry.has tag) = some e →
      P (.ready n l) { phase := .ready n (l.eraseP (Entry.has tag)), events := #[.error e code] })
    (notice : ∀ (p : Phase κ) m, p.isFailed = false → (∀ t, m ≠ .reply t) →
      (∀ t c, m ≠ .error t c) → P p { phase := p, events := #[.notice m] })
    (p : Phase κ) (f : Frame) : P p (handle lim p f) := by
  have bad : ∀ (p : Phase κ) b e, p.isFailed = false → Message.ErrorOf lim b e →
      P p (.fail (.peer e)) := by
    intro p b e hp h
    refine fail p _ hp ?_
    rcases h with ⟨-, rfl⟩ | ⟨-, ⟨o, m, rfl⟩ | ⟨m, rfl⟩⟩
    · exact .inr (.inr (.inr (.inr ⟨_, rfl⟩)))
    · exact .inr (.inr (.inl ⟨_, _, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))
  have stray : ∀ p : Phase κ, p.isFailed = false → P p (.fail strayAnswer) :=
    fun p hp => fail p _ hp (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))
  unfold handle
  split
  · exact idle p
  · rename_i hp
    have hp : p.isFailed = false := by simpa using hp
    split
    · rename_i e he
      cases f with
      | audio => cases he
      | control b =>
        unfold ServerMessage.ofFrame at he
        dsimp only at he
        cases hd : ServerMessage.decode lim b with
        | ok m => rw [hd] at he; cases he
        | error e' =>
          rw [hd] at he
          cases he
          exact bad _ _ _ hp (ServerMessage.decode_error hd)
    · exact idle p
    · rename_i tag _
      unfold onReply
      split
      · split
        · split
          · exact named _ _ _
          · exact stray _ hp
          · rename_i h; exact bad _ _ _ hp (decodeReply_error h)
        · exact stray _ hp
      · split
        · split
          · exact ready _
          · exact stray _ hp
          · rename_i h; exact bad _ _ _ hp (decodeReply_error h)
        · exact stray _ hp
      · split
        · exact stray _ hp
        · rename_i e he
          split
          · rename_i h; exact reply _ _ _ _ _ he (decodeReply_iff.mp h).1
          · rename_i h; exact bad _ _ _ hp (decodeReply_error h)
      · exact idle _
    · rename_i tag code _
      unfold onError
      split
      · split
        · exact fail _ _ hp (.inl ⟨_, _, rfl⟩)
        · exact stray _ hp
      · split
        · exact fail _ _ hp (.inr (.inl ⟨_, rfl⟩))
        · exact stray _ hp
      · split
        · exact stray _ hp
        · rename_i e he; exact error _ _ _ _ _ he
      · exact idle _
    · rename_i m h1 h2 _
      exact notice p m hp (fun t h => h1 t (by rw [h])) (fun t c h => h2 t c (by rw [h]))

/-- One frame keeps the outstanding requests well formed. -/
theorem handle_wf {lim : Limits} {p : Phase κ} (f : Frame) (h : p.WellFormed lim) :
    (handle lim p f).phase.WellFormed lim := by
  revert h
  refine handle_cases (lim := lim) (fun p o => p.WellFormed lim → o.phase.WellFormed lim)
    (fun _ h => h) (fun _ r _ _ _ => Phase.wf_failed lim r) (fun _ _ _ _ => wf_naming lim)
    (fun _ _ => wf_start lim) (fun _ _ _ _ _ _ _ h => erase_wf h) (fun _ _ _ _ _ _ h => erase_wf h)
    (fun _ _ _ _ _ h => h) p f

private theorem finish_wf {lim : Limits} {p : Phase κ} (b : ByteArray) (h : p.WellFormed lim) :
    (finish (run lim p (frames lim b).1) (frames lim b).2).1.phase.WellFormed lim :=
  finish_induction (fun p o => p.WellFormed lim → o.phase.WellFormed lim) (fun _ h => h)
    (fun _ f h => handle_wf f h) (fun _ _ _ ha hb h => hb (ha h))
    (fun _ _ _ _ _ => Phase.wf_failed lim _) p b h

private theorem finish_rest {lim : Limits} (o : Out κ) (b : ByteArray) :
    (finish o (frames lim b).2).2.size < lim.audioReply + 20 := by
  unfold finish
  split
  · show 0 < _; omega
  · split
    · rename_i h; exact frames_rest h
    · show 0 < _; omega

private theorem finish_idle (o : Out κ) (tail : Result ByteArray) :
    (finish o tail).1.phase.isFailed = true → (finish o tail).2 = .empty := by
  unfold finish
  split
  · exact fun _ => rfl
  · rename_i h
    split
    · exact fun h' => absurd h' h
    · exact fun _ => rfl

/-! ## The client -/

/-- The client of one connection. Its bounds are fields, so they hold of every value. -/
structure State (lim : Limits) (κ : Type) where
  /-- How far the connection has come, with the outstanding requests. -/
  phase : Phase κ
  /-- The bytes of an incomplete frame. -/
  buffer : ByteArray
  /-- Tags are distinct and not reserved, and not too many requests are outstanding. -/
  wf : phase.WellFormed lim
  /-- Less is kept than one descriptor and one largest payload. -/
  small : buffer.size < lim.audioReply + 20
  /-- Nothing is kept once the connection is over. -/
  idle : phase.isFailed = true → buffer = .empty

/-- States are equal when their phases and buffers are. -/
theorem State.ext {lim : Limits} {s t : State lim κ} (h1 : s.phase = t.phase)
    (h2 : s.buffer = t.buffer) : s = t := by
  cases s; cases t; cases h1; cases h2; rfl

/-- The result of a transition: the new state, the events in order, and the bytes to send
now. -/
structure Step (lim : Limits) (κ : Type) where
  /-- The new state. -/
  state : State lim κ
  /-- What happened, in order. -/
  events : Array (Event κ)
  /-- What the driver must send. -/
  send : ByteArray

variable {lim : Limits}

/-- A new connection: the state and the authentication packet, the first bytes to send. The
name is checked here, so the handshake cannot fail later for a reason of ours. -/
def start (lim : Limits) (name : String) (cookie : Cookie) : Result (State lim κ × ByteArray) :=
  match Request.encode lim authTag (.auth cookie),
      Request.encode lim nameTag (.setClientName name) with
  | .ok auth, .ok hello =>
    .ok (⟨.authenticating (decide (cookie = .zero)) hello, .empty, Phase.wf_authenticating ..,
      by show 0 < _; omega, fun _ => rfl⟩, auth)
  | .error e, _ => .error e
  | _, .error e => .error e

namespace State

/-- The number of the caller's outstanding requests. -/
def outstanding (s : State lim κ) : Nat := s.phase.pending.length

/-- Takes the next bytes from the server, any number of them. -/
def receive (s : State lim κ) (input : ByteArray) : Step lim κ :=
  let scanned := scanFrom lim (s.buffer ++ input) 0 []
  let r := finish (run lim s.phase scanned.1) scanned.2
  have e : scanned = frames lim (s.buffer ++ input) := by
    show scanFrom _ _ _ _ = _
    rw [scanFrom_eq _ _ _ _ (Nat.zero_le _), ByteArray.extract_zero_size]
    rfl
  ⟨⟨r.1.phase, r.2, by show (finish _ _).1.phase.WellFormed _; rw [e]; exact finish_wf _ s.wf,
    by show (finish _ _).2.size < _; rw [e]; exact finish_rest _ _, finish_idle _ _⟩,
    r.1.events, r.1.send⟩

/-- The connection was closed by the server or lost. -/
def disconnect (s : State lim κ) : Step lim κ :=
  if s.phase.isFailed then ⟨s, #[], .empty⟩
  else ⟨⟨.failed .closed, .empty, Phase.wf_failed .., by show 0 < _; omega, fun _ => rfl⟩,
    #[.failed .closed], .empty⟩

end State

/-! ## Sending -/

/-- The `k`-th tag to try, counting from `next` and skipping the reserved one. -/
def candidate (next : UInt32) (k : Nat) : UInt32 := UInt32.ofNat ((next.toNat + k) % 4294967295)

/-- The first tag from `next` on that no outstanding request has. -/
def fresh (next : UInt32) (pending : List (Entry κ)) : Option UInt32 :=
  (List.range (pending.length + 1)).findSome? fun k =>
    if pending.any (Entry.has (candidate next k)) then none else some (candidate next k)

/-- A request on its way. -/
structure Sent (lim : Limits) (κ : Type) where
  /-- The state to go on with once the bytes are queued. -/
  state : State lim κ
  /-- The request as it is now outstanding. -/
  entry : Entry κ
  /-- The packet to send. -/
  bytes : ByteArray

/-- No tag that is tried is the reserved one. -/
theorem candidate_ne (next : UInt32) (k : Nat) : candidate next k ≠ Request.reservedTag := by
  intro h
  have h : (candidate next k).toNat = 4294967295 := by rw [h]; rfl
  unfold candidate at h
  rw [UInt32.toNat_ofNat'] at h
  omega

private theorem candidate_inj {next : UInt32} {i j : Nat} (hi : i < 65537) (hj : j < 65537)
    (h : candidate next i = candidate next j) : i = j := by
  have h := congrArg UInt32.toNat h
  unfold candidate at h
  rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat'] at h
  omega

private theorem nodup_length_le {l m : List UInt32} (h : l.Nodup) (sub : ∀ x ∈ l, x ∈ m) :
    l.length ≤ m.length := by
  induction l generalizing m with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have ha := sub a (by simp)
    have := ih (m := m.erase a) h.of_cons fun x hx => by
      have : x ≠ a := fun e => (List.nodup_cons.mp h).1 (e ▸ hx)
      exact (List.mem_erase_of_ne this).mpr (sub x (by simp [hx]))
    rw [List.length_erase_of_mem ha] at this
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem any_has {l : List (Entry κ)} {tag : UInt32} :
    l.any (Entry.has tag) = true ↔ tag ∈ l.map (·.tag) := by
  simp [Entry.has]

/-- A fresh tag is not reserved and not in use. -/
theorem fresh_some {next tag : UInt32} {l : List (Entry κ)} (h : fresh next l = some tag) :
    tag ≠ Request.reservedTag ∧ tag ∉ l.map (·.tag) := by
  obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some h
  split at hk
  · cases hk
  · rename_i hn
    cases hk
    exact ⟨candidate_ne _ _, fun m => hn (any_has.mpr m)⟩

private theorem wf_cons {lim : Limits} {next tag : UInt32} {l : List (Entry κ)}
    (wf : (Phase.ready next l).WellFormed lim) (room : l.length < maxOutstanding lim)
    (hf : fresh next l = some tag) (command : Command) (key : κ) :
    (Phase.ready (candidate tag 1) (⟨tag, command, key⟩ :: l)).WellFormed lim := by
  have := fresh_some hf
  refine ⟨List.nodup_cons.mpr ⟨this.2, wf.1⟩,
    fun m => (List.mem_cons.mp m).elim (fun e => this.1 e.symm) wf.2.1, ?_⟩
  simp only [Phase.tags, List.map_cons, List.length_cons, List.length_map]
  omega

/-- There is always a fresh tag, also after the numbers have wrapped around. -/
theorem fresh_exists (next : UInt32) (l : List (Entry κ)) (h : l.length ≤ 65535) :
    ∃ tag, fresh next l = some tag := by
  cases hf : fresh next l with
  | some tag => exact ⟨tag, rfl⟩
  | none =>
    exfalso
    have all := List.findSome?_eq_none_iff.mp hf
    have nd : ((List.range (l.length + 1)).map (candidate next)).Nodup := by
      refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ List.nodup_range)
      intro a b ha hb hab e
      rw [List.mem_range] at ha hb
      exact hab (candidate_inj (by omega) (by omega) e)
    have := nodup_length_le (m := l.map (·.tag)) nd fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      have := all k hk
      split at this
      · rename_i ha; exact any_has.mp ha
      · cases this
    simp at this
    omega

namespace State

/-- Whether a request is one the caller may make: the two of the handshake are the client's
own. -/
def Askable (r : Request) : Prop := r.command ≠ .auth ∧ r.command ≠ .setClientName

instance (r : Request) : Decidable (Askable r) := by unfold Askable; infer_instance

/-- Sends a request. The answer comes back as an event with the entry returned here. Fails,
sending nothing and leaving the caller's state as it is, unless the client is ready, the
request is valid and not one of the handshake, and there is room for one more. -/
def request (s : State lim κ) (key : κ) (r : Request) : Result (Sent lim κ) :=
  match h : s.phase with
  | .ready next pending =>
    if ¬ Askable r then .error (.invalidArgument "sound request: belongs to the handshake")
    else if room : pending.length < maxOutstanding lim then
      match hf : fresh next pending with
      | none => .error (.invalidArgument "sound request: no tag left")
      | some tag =>
        match r.encode lim tag with
        | .error e => .error e
        | .ok bytes =>
          let entry : Entry κ := ⟨tag, r.command, key⟩
          .ok ⟨⟨.ready (candidate tag 1) (entry :: pending), s.buffer,
            wf_cons (h ▸ s.wf) room hf _ _,
            s.small, fun f => by cases f⟩, entry, bytes⟩
    else .error (.invalidArgument "sound request: too many outstanding requests")
  | _ => .error (.invalidArgument "sound request: the connection is not ready")

/-- The packet that appends audio to the stream on `channel`, when the client is ready. It
expects no answer and changes no state. Whether the stream exists and has credit is the
caller's business (task 20.13). -/
def audio (s : State lim κ) (channel : UInt32) (data : ByteArray) : Result ByteArray :=
  match s.phase with
  | .ready _ _ => Frame.encodeAudio lim channel data
  | _ => .error (.invalidArgument "sound audio: the connection is not ready")

end State

/-! ## What the operations guarantee -/

/-- Steps are equal when their parts are. -/
theorem Step.ext {a b : Step lim κ} (h1 : a.state = b.state) (h2 : a.events = b.events)
    (h3 : a.send = b.send) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; rfl

namespace State

/-- Receiving, in terms of the reference scanner. -/
theorem receive_eq (s : State lim κ) (input : ByteArray) :
    let r := finish (run lim s.phase (frames lim (s.buffer ++ input)).1)
      (frames lim (s.buffer ++ input)).2
    (s.receive input).state.phase = r.1.phase ∧ (s.receive input).state.buffer = r.2 ∧
      (s.receive input).events = r.1.events ∧ (s.receive input).send = r.1.send := by
  have e : scanFrom lim (s.buffer ++ input) 0 [] = frames lim (s.buffer ++ input) := by
    rw [scanFrom_eq _ _ _ _ (Nat.zero_le _), ByteArray.extract_zero_size]
    rfl
  unfold receive
  simp only [e, and_self]

/-- After a failure nothing that is received changes anything. -/
theorem receive_failed (s : State lim κ) (input : ByteArray) (h : s.phase.isFailed = true) :
    s.receive input = ⟨s, #[], .empty⟩ := by
  obtain ⟨reason, hp⟩ := Phase.isFailed_iff.mp h
  obtain ⟨h1, h2, h3, h4⟩ := s.receive_eq input
  rw [hp, run_failed] at h1 h2 h3 h4
  exact Step.ext (State.ext (h1.trans hp.symm) (h2.trans (s.idle h).symm)) h3 h4

/-- **Cutting the stream does not matter.** Receiving two pieces one after the other gives the
state, the events and the bytes to send of receiving them at once. -/
theorem receive_append (s : State lim κ) (a b : ByteArray) :
    let first := s.receive a
    let second := first.state.receive b
    s.receive (a ++ b) =
      ⟨second.state, first.events ++ second.events, first.send ++ second.send⟩ := by
  intro first second
  obtain ⟨a1, a2, a3, a4⟩ := s.receive_eq a
  obtain ⟨w1, w2, w3, w4⟩ := s.receive_eq (a ++ b)
  rw [← ByteArray.append_assoc, frames_append] at w1 w2 w3 w4
  generalize frames lim (s.buffer ++ a) = t at a1 a2 a3 a4 w1 w2 w3 w4
  obtain ⟨fs, tail⟩ := t
  dsimp only at a1 a2 a3 a4 w1 w2 w3 w4
  -- When the first piece ends the connection, the second does nothing.
  have over (hf : first.state.phase.isFailed = true)
      (h : (s.receive (a ++ b)).state.phase = first.state.phase ∧
        (s.receive (a ++ b)).events = first.events ∧ (s.receive (a ++ b)).send = first.send) :
      s.receive (a ++ b) =
        ⟨second.state, first.events ++ second.events, first.send ++ second.send⟩ := by
    have e : second = ⟨first.state, #[], .empty⟩ := first.state.receive_failed b hf
    rw [e]
    refine Step.ext (State.ext h.1 ?_) (by simpa using h.2.1) (by simpa using h.2.2)
    rw [first.state.idle hf, (s.receive (a ++ b)).state.idle (by rw [h.1]; exact hf)]
  cases tail with
  | error e =>
    dsimp only at w1 w2 w3 w4
    refine over ?_ ⟨w1.trans a1.symm, w3.trans a3.symm, w4.trans a4.symm⟩
    show (s.receive a).state.phase.isFailed = true
    rw [a1]
    unfold finish
    split
    · assumption
    · rfl
  | ok rest =>
    dsimp only at w1 w2 w3 w4
    rw [run_append] at w1 w2 w3 w4
    by_cases hf : (run lim s.phase fs).phase.isFailed = true
    · obtain ⟨reason, hr⟩ := Phase.isFailed_iff.mp hf
      have e : (run lim s.phase fs).append (run lim (run lim s.phase fs).phase
          (frames lim (rest ++ b)).1) = run lim s.phase fs := by
        rw [hr, run_failed, ← hr]
        exact Out.append_start _
      rw [e] at w1 w2 w3 w4
      simp only [finish, hf, ↓reduceIte] at a1 a3 a4 w1 w3 w4
      exact over (by show (s.receive a).state.phase.isFailed = true; rw [a1]; exact hf)
        ⟨w1.trans a1.symm, w3.trans a3.symm, w4.trans a4.symm⟩
    · simp only [finish, hf, Bool.false_eq_true, ↓reduceIte] at a1 a2 a3 a4
      obtain ⟨b1, b2, b3, b4⟩ := first.state.receive_eq b
      rw [show first.state.phase = _ from a1, show first.state.buffer = _ from a2] at b1 b2 b3 b4
      have e : ∀ (o p : Out κ) (tl : Result ByteArray), finish (o.append p) tl =
          (o.append (finish p tl).1, (finish p tl).2) := by
        intro o p tl
        unfold finish
        show (if p.phase.isFailed = true then _ else _) = _
        split
        · rfl
        · cases tl with
          | ok r => rfl
          | error e => simp only [Out.append_assoc]
      rw [e] at w1 w2 w3 w4
      refine Step.ext (State.ext (w1.trans b1.symm) (w2.trans b2.symm)) (w3.trans ?_)
        (w4.trans ?_)
      · show _ = (s.receive a).events ++ second.events
        rw [a3, show second.events = _ from b3]
        rfl
      · show _ = (s.receive a).send ++ second.send
        rw [a4, show second.send = _ from b4]
        rfl

/-- Receiving the last bytes of one frame handles that frame and leaves nothing over. -/
theorem receive_frame (s : State lim κ) (input : ByteArray) (f : Frame)
    (ok : Frame.encode lim f = .ok (s.buffer ++ input)) :
    (s.receive input).state.phase = (handle lim s.phase f).phase ∧
      (s.receive input).state.buffer = .empty ∧
      (s.receive input).events = (handle lim s.phase f).events ∧
      (s.receive input).send = (handle lim s.phase f).send := by
  obtain ⟨h1, h2, h3, h4⟩ := s.receive_eq input
  rw [frames_encode ok, run_one] at h1 h2 h3 h4
  have e : finish (handle lim s.phase f) (.ok .empty) = (handle lim s.phase f, .empty) := by
    unfold finish; split <;> rfl
  rw [e] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end State

/-- A failure the server's bytes can cause. -/
def Failure.FromServer (lim : Limits) (r : Failure) : Prop :=
  (∃ code zeroCookie, r = .denied code zeroCookie) ∨ (∃ code, r = .unnamed code) ∨
    (∃ offset message, r = .peer (.malformed Frame.source offset message)) ∨
    (∃ message, r = .peer (.protocol Frame.source message)) ∨
    ∃ size, r = .peer (.limitExceeded .audioReply size lim.audioReply)

/-- What some input can do to a connection that is not over: it goes on and no event says
otherwise, or it ends and the last event, and no other, says why. -/
def Outcome (lim : Limits) (phase : Phase κ) (events : Array (Event κ)) : Prop :=
  (phase.isFailed = false ∧ ∀ e ∈ events, e.isFailed = false) ∨
    ∃ (reason : Failure) (before : Array (Event κ)), phase = .failed reason ∧
      events = before.push (.failed reason) ∧
      (∀ e ∈ before, e.isFailed = false) ∧ reason.FromServer lim

/-- Every input gives one of the two outcomes. -/
theorem State.receive_outcome (s : State lim κ) (input : ByteArray)
    (h : s.phase.isFailed = false) :
    Outcome lim (s.receive input).state.phase (s.receive input).events := by
  obtain ⟨h1, -, h3, -⟩ := s.receive_eq input
  rw [h1, h3]
  have quiet (p : Phase κ) (e : Event κ) (send : ByteArray) (hp : p.isFailed = false)
      (he : e.isFailed = false) : Outcome lim p (Out.mk p #[e] send).events :=
    .inl ⟨hp, by simpa using he⟩
  have failing (r : Failure) (hr : r.FromServer lim) :
      Outcome lim (Out.fail r : Out κ).phase (Out.fail r : Out κ).events :=
    .inr ⟨r, #[], rfl, rfl, by simp, hr⟩
  refine (finish_induction (lim := lim) (fun p o => (p.isFailed = true → o = { phase := p }) ∧
    (p.isFailed = false → Outcome lim o.phase o.events)) ?_ ?_ ?_ ?_ s.phase _).2 h
  · exact fun p => ⟨fun _ => rfl, fun hp => .inl ⟨hp, by simp⟩⟩
  · intro p f
    refine ⟨fun hp => (by unfold handle; simp only [hp, ↓reduceIte]), ?_⟩
    refine handle_cases (lim := lim) (fun p o => p.isFailed = false → Outcome lim o.phase o.events)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ p f
    · exact fun p hp => .inl ⟨hp, by simp⟩
    · exact fun p r _ hr _ => failing r hr
    · exact fun _ _ _ _ => quiet _ _ .empty rfl rfl
    · exact fun _ _ => quiet _ _ .empty rfl rfl
    · exact fun _ _ _ _ _ _ _ _ => quiet _ _ .empty rfl rfl
    · exact fun _ _ _ _ _ _ _ => quiet _ _ .empty rfl rfl
    · exact fun _ _ hp _ _ _ => quiet _ _ .empty hp rfl
  · intro p a b ha hb
    constructor
    · intro hp
      have ea := ha.1 hp
      subst ea
      rw [Out.start_append]
      exact hb.1 hp
    · intro hp
      rcases ha.2 hp with ⟨hq, qa⟩ | ⟨r, before, hr, he, qa, hs⟩
      · rcases hb.2 hq with ⟨h1, qb⟩ | ⟨r, before, hr, he, qb, hs⟩
        · refine .inl ⟨h1, fun e he => ?_⟩
          rcases Array.mem_append.mp he with h | h
          · exact qa e h
          · exact qb e h
        · refine .inr ⟨r, a.events ++ before, hr, ?_, fun e h => ?_, hs⟩
          · show a.events ++ b.events = _
            rw [he, Array.append_push]
          · rcases Array.mem_append.mp h with h | h
            · exact qa e h
            · exact qb e h
      · have eb := hb.1 (Phase.isFailed_iff.mpr ⟨r, hr⟩)
        rw [eb, Out.append_start]
        exact .inr ⟨r, before, hr, he, qa, hs⟩
  · intro p e hp he
    refine ⟨fun h => (by rw [hp] at h; cases h), fun _ => failing _ ?_⟩
    rcases he with ⟨o, m, rfl⟩ | ⟨n, rfl⟩
    · exact .inr (.inr (.inl ⟨_, _, rfl⟩))
    · exact .inr (.inr (.inr (.inr ⟨_, rfl⟩)))

/-- The outstanding requests before some input are those answered by its events, those still
outstanding, and, when the connection ended, those given up. -/
theorem State.receive_answers (s : State lim κ) (input : ByteArray) :
    ∃ lost, s.phase.pending.Perm (answered (s.receive input).events ++
        ((s.receive input).state.phase.pending ++ lost)) ∧
      ((s.receive input).state.phase.isFailed = false → lost = []) := by
  obtain ⟨h1, -, h3, -⟩ := s.receive_eq input
  rw [h1, h3]
  let P : Phase κ → Out κ → Prop := fun p o => ∃ lost, p.pending.Perm (answered o.events ++
    (o.phase.pending ++ lost)) ∧ (o.phase.isFailed = false → lost = [] ∧ p.isFailed = false)
  suffices h : P s.phase _ from h.elim fun lost h => ⟨lost, h.1, fun hf => (h.2 hf).1⟩
  have failing : ∀ p r, P p (.fail r) := fun p _ => ⟨p.pending, .refl _, fun h => by cases h⟩
  have idle : ∀ p, P p { phase := p } :=
    fun p => ⟨[], by simp [answered], fun h => ⟨rfl, h⟩⟩
  refine finish_induction (lim := lim) P idle ?_ ?_ (fun p _ _ _ => failing p _) s.phase _
  · refine handle_cases P idle (fun p r _ _ => failing p r) ?_ ?_ ?_ ?_ ?_
    · exact fun _ _ _ => ⟨[], .refl _, fun _ => ⟨rfl, rfl⟩⟩
    · exact fun _ => ⟨[], .refl _, fun _ => ⟨rfl, rfl⟩⟩
    · intro n l tag e body he _
      refine ⟨[], ?_, fun _ => ⟨rfl, rfl⟩⟩
      rw [List.append_nil]
      exact (find_split he).2.2
    · intro n l tag e code he
      refine ⟨[], ?_, fun _ => ⟨rfl, rfl⟩⟩
      rw [List.append_nil]
      exact (find_split he).2.2
    · exact fun p m hp _ _ => ⟨[], by rw [List.append_nil]; exact .refl _, fun _ => ⟨rfl, hp⟩⟩
  · rintro p a b ⟨la, pa, ha⟩ ⟨lb, pb, hb⟩
    refine ⟨lb ++ la, ?_, fun h => ?_⟩
    · have e : answered (a.append b).events = answered a.events ++ answered b.events := by
        simp [answered, Out.append]
      rw [e, List.append_assoc]
      refine pa.trans (List.Perm.append_left _ ?_)
      refine (pb.append_right la).trans ?_
      rw [List.append_assoc, List.append_assoc]
      exact .refl _
    · obtain ⟨rfl, h⟩ := hb h
      obtain ⟨rfl, h⟩ := ha h
      exact ⟨rfl, h⟩

/-- Receiving sends nothing, or the packet that names the client while it authenticates. -/
theorem State.receive_send (s : State lim κ) (input : ByteArray) :
    (s.receive input).send = .empty ∨
      ∃ zeroCookie, s.phase = .authenticating zeroCookie (s.receive input).send := by
  obtain ⟨-, -, -, h4⟩ := s.receive_eq input
  rw [h4]
  -- Besides the claim: after it is sent, and after a failure, nothing can send again.
  let P : Phase κ → Out κ → Prop := fun p o =>
    (o.send = .empty ∧ (o.phase = p ∨ o.phase.isAuthenticating = false)) ∨
      (o.phase.isAuthenticating = false ∧ ∃ z, p = .authenticating z o.send)
  suffices h : P s.phase _ from h.elim (fun h => .inl h.1) fun h => .inr h.2
  refine finish_induction (lim := lim) P (fun p => .inl ⟨rfl, .inl rfl⟩) ?_ ?_
    (fun p _ _ _ => .inl ⟨rfl, .inr rfl⟩) s.phase _
  · exact handle_cases P (fun p => .inl ⟨rfl, .inl rfl⟩) (fun _ _ _ _ => .inl ⟨rfl, .inr rfl⟩)
      (fun z _ _ => .inr ⟨rfl, z, rfl⟩) (fun _ => .inl ⟨rfl, .inr rfl⟩)
      (fun _ _ _ _ _ _ _ => .inl ⟨rfl, .inr rfl⟩) (fun _ _ _ _ _ _ => .inl ⟨rfl, .inr rfl⟩)
      (fun _ _ _ _ _ => .inl ⟨rfl, .inl rfl⟩)
  · intro p a b ha hb
    have still (h : a.phase.isAuthenticating = false) :
        b.send = .empty ∧ b.phase.isAuthenticating = false := by
      rcases hb with ⟨e, q | q⟩ | ⟨-, z, e⟩
      · exact ⟨e, by rw [q]; exact h⟩
      · exact ⟨e, q⟩
      · rw [e] at h; cases h
    rcases ha with ⟨e, q | q⟩ | ⟨q, z, e⟩
    · show ((a.send ++ b.send = _) ∧ _) ∨ (_ ∧ ∃ z, p = .authenticating z (a.send ++ b.send))
      rw [e, ByteArray.empty_append, ← q]
      exact hb
    · obtain ⟨e', q'⟩ := still q
      refine .inl ⟨?_, .inr q'⟩
      show a.send ++ b.send = _
      rw [e, e', ByteArray.append_empty]
    · obtain ⟨e', q'⟩ := still q
      refine .inr ⟨q', z, ?_⟩
      show p = .authenticating z (a.send ++ b.send)
      rw [e', ByteArray.append_empty]
      exact e

/-! ### Requests -/

/-- A request that is sent: it was allowed, its tag is new, and the packet is its encoding
with that tag. Nothing else changes. -/
theorem State.request_ok {s : State lim κ} {key : κ} {r : Request} {sent : Sent lim κ}
    (ok : s.request key r = .ok sent) :
    s.phase.isReady = true ∧ State.Askable r ∧ s.outstanding < maxOutstanding lim ∧
      sent.entry.key = key ∧ sent.entry.command = r.command ∧
      sent.entry.tag ≠ Request.reservedTag ∧ sent.entry.tag ∉ s.phase.tags ∧
      r.encode lim sent.entry.tag = .ok sent.bytes ∧
      sent.state.phase.isReady = true ∧
      sent.state.phase.pending = sent.entry :: s.phase.pending ∧
      sent.state.buffer = s.buffer := by
  unfold State.request at ok
  split at ok
  · rename_i next pending hp
    split at ok
    · cases ok
    · rename_i ask
      split at ok
      · rename_i room
        split at ok
        · cases ok
        · rename_i tag hf
          split at ok
          · cases ok
          · rename_i bytes he
            cases ok
            have := fresh_some hf
            have h1 : s.phase.isReady = true := by rw [hp]; rfl
            have h2 : s.phase.pending = pending := by rw [hp]; rfl
            have h3 : s.phase.tags = pending.map (·.tag) := by rw [hp]; rfl
            exact ⟨h1, Decidable.not_not.mp ask, by unfold State.outstanding; rw [h2]; exact room,
              rfl, rfl, this.1, by rw [h3]; exact this.2, he, rfl, by rw [h2]; rfl, rfl⟩
      · cases ok
  · cases ok

/-- Exactly which requests are sent. -/
theorem State.request_iff {s : State lim κ} {key : κ} {r : Request} :
    (∃ sent, s.request key r = .ok sent) ↔
      s.phase.isReady = true ∧ State.Askable r ∧ s.outstanding < maxOutstanding lim ∧
        r.Valid lim ∧ r.payloadSize ≤ lim.audioReply := by
  constructor
  · rintro ⟨sent, ok⟩
    obtain ⟨h1, h2, h3, -, -, -, -, he, -⟩ := State.request_ok ok
    have := (Request.encode_ok_iff.mp ⟨_, he⟩).2
    exact ⟨h1, h2, h3, this.1, this.2⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    unfold State.request
    unfold State.outstanding at h3
    split
    · rename_i next pending hp
      rw [hp] at h3
      have h3 : pending.length < maxOutstanding lim := h3
      have cap : maxOutstanding lim ≤ 65535 := by unfold maxOutstanding; omega
      simp only [h2, not_true_eq_false, ↓reduceIte, h3, ↓reduceDIte]
      split
      · rename_i hf
        obtain ⟨tag, ht⟩ := fresh_exists next pending (by omega)
        rw [ht] at hf
        cases hf
      · rename_i tag hf
        obtain ⟨bytes, he⟩ := Request.encode_ok_iff.mpr ⟨(fresh_some hf).1, h4, h5⟩
        split
        · rename_i e he'
          rw [he] at he'
          cases he'
        · exact ⟨_, rfl⟩
    · rename_i hn
      cases hp : s.phase with
      | ready n l => exact absurd hp (hn n l)
      | _ => rw [hp] at h1; cases h1

/-! ## Histories -/

/-- One thing that happens to a client. A request that is refused changes nothing. -/
inductive Op (κ : Type) where
  /-- Bytes arrive. -/
  | receive (input : ByteArray)
  /-- The caller makes a request. -/
  | request (key : κ) (request : Request)
  /-- The connection is lost. -/
  | disconnect

/-- A client with a record of what happened: the requests that were sent and the events, both
in order. The machine does not keep this record; it is for proofs and tests. -/
structure History (lim : Limits) (κ : Type) where
  /-- The client. -/
  state : State lim κ
  /-- Every request sent so far. -/
  asked : List (Entry κ) := []
  /-- Every event so far. -/
  events : Array (Event κ) := #[]

/-- One operation. -/
def History.step (h : History lim κ) : Op κ → History lim κ
  | .receive input =>
    let r := h.state.receive input
    { h with state := r.state, events := h.events ++ r.events }
  | .request key r =>
    match h.state.request key r with
    | .ok sent => { h with state := sent.state, asked := h.asked ++ [sent.entry] }
    | .error _ => h
  | .disconnect =>
    let r := h.state.disconnect
    { h with state := r.state, events := h.events ++ r.events }

/-- Several operations. -/
def History.run (h : History lim κ) (ops : List (Op κ)) : History lim κ := ops.foldl step h

/-- Every request sent is answered, outstanding or given up. -/
def History.Accounted (h : History lim κ) : Prop :=
  ∃ lost, h.asked.Perm (answered h.events ++ (h.state.phase.pending ++ lost)) ∧
    (h.state.phase.isFailed = false → lost = [])

private theorem answered_append (a b : Array (Event κ)) :
    answered (a ++ b) = answered a ++ answered b := by simp [answered]

private theorem accounted_step {h : History lim κ} (a : h.Accounted) (op : Op κ) :
    (h.step op).Accounted := by
  -- Events that answer some outstanding requests and give up others.
  have settle (r : Step lim κ) (hr : ∃ lost, h.state.phase.pending.Perm
      (answered r.events ++ (r.state.phase.pending ++ lost)) ∧
        (r.state.phase.isFailed = false → lost = [] ∧ h.state.phase.isFailed = false)) :
      ({ h with state := r.state, events := h.events ++ r.events } : History lim κ).Accounted := by
    obtain ⟨la, pa, ha⟩ := a
    obtain ⟨lb, pb, hb⟩ := hr
    refine ⟨lb ++ la, ?_, fun hf => ?_⟩
    · show h.asked.Perm (answered (h.events ++ r.events) ++ _)
      rw [answered_append, List.append_assoc]
      refine pa.trans (List.Perm.append_left _ ?_)
      refine (pb.append_right la).trans ?_
      rw [List.append_assoc, List.append_assoc]
    · obtain ⟨rfl, hf⟩ := hb hf
      rw [ha hf, List.append_nil]
  cases op with
  | receive input =>
    refine settle _ ?_
    obtain ⟨lost, p, hl⟩ := h.state.receive_answers input
    refine ⟨lost, p, fun hf => ⟨hl hf, ?_⟩⟩
    cases hs : h.state.phase.isFailed with
    | false => rfl
    | true =>
      rw [h.state.receive_failed input hs, hs] at hf
      cases hf
  | request key r =>
    unfold History.step
    dsimp only
    split
    · rename_i sent ok
      obtain ⟨hr, -, -, -, -, -, -, -, hr', hp, -⟩ := State.request_ok ok
      obtain ⟨lost, p, hl⟩ := a
      have hf : h.state.phase.isFailed = false := by
        cases hq : h.state.phase <;> rw [hq] at hr <;> first | rfl | cases hr
      rw [hl hf, List.append_nil] at p
      refine ⟨[], ?_, fun _ => rfl⟩
      show (h.asked ++ [sent.entry]).Perm (answered h.events ++ (sent.state.phase.pending ++ []))
      rw [hp, List.append_nil]
      exact (p.append_right _).trans ((List.append_assoc ..) ▸
        List.Perm.append_left _ List.perm_append_comm)
    · exact a
  | disconnect =>
    refine settle _ ?_
    unfold State.disconnect
    split
    · rename_i hf
      exact ⟨[], by simp [answered], fun h => by rw [hf] at h; cases h⟩
    · exact ⟨h.state.phase.pending, .refl _, fun h => by cases h⟩

/-- **At most one answer each (M-7 (a)).** After any operations every request that was sent is
answered, outstanding or, if the connection is over, given up; and no other request is
answered. -/
theorem History.accounted {h : History lim κ} (a : h.Accounted) (ops : List (Op κ)) :
    (h.run ops).Accounted := by
  induction ops generalizing h with
  | nil => exact a
  | cons op ops ih => exact ih (accounted_step a op)

/-- A new connection has asked nothing. -/
theorem History.accounted_start {name : String} {cookie : Cookie} {s : State lim κ}
    {bytes : ByteArray} (ok : start lim name cookie = .ok (s, bytes)) :
    ({ state := s } : History lim κ).Accounted := by
  unfold start at ok
  split at ok
  · cases ok
    exact ⟨[], .refl _, fun _ => rfl⟩
  · cases ok
  · cases ok

end LeanGtk.Pulse.Client
