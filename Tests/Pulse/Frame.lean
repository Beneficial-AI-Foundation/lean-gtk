import LeanGtk.Backend.Pulse.Wire.Frame
import Tests.Kit.Suite
import Tests.Kit.Prop

/-!
# Sound-server descriptor framing (Plan.md §4.15 M-6; §4.10 B-1, B-2)

Literal packets as the probe client builds them (`docs/sound-protocol.md`), streams cut at
every offset, the receive limit, the send cap and the protocol's own cap, flag, channel and
offset edge cases, and property tests against a reference model written directly on the
bytes.
-/

namespace Tests.Pulse.Frame
open LeanGtk LeanGtk.Pulse.Wire Tests.Kit

private def lim : Limits := .default

/-- The channel word of a control packet. -/
private def marker : Nat := 4294967295

@[noinline] private def two32 : Nat := 4294967296

private def bytes (xs : List Nat) : ByteArray := ⟨(xs.map UInt8.ofNat).toArray⟩

private def u32be (n : Nat) : List Nat :=
  [n / 16777216 % 256, n / 65536 % 256, n / 256 % 256, n % 256]

/-- A descriptor written by hand: five big-endian words. -/
private def desc (length channel hi lo flags : Nat) : ByteArray :=
  bytes (u32be length ++ u32be channel ++ u32be hi ++ u32be lo ++ u32be flags)

private def errIs {α : Type} (r : Result α) (e : Error) : Bool :=
  match r with
  | .error e' => e' == e
  | .ok _ => false

private def overLimit {α : Type} (r : Result α) (value bound : Nat) : Bool :=
  errIs r (.limitExceeded .audioReply value bound)

private def malformedAt {α : Type} (r : Result α) (offset : Nat) : Bool :=
  match r with
  | .error (.malformed s o _) => s == Frame.source && o == offset
  | _ => false

private def invalidArg {α : Type} (r : Result α) : Bool :=
  match r with
  | .error (.invalidArgument _) => true
  | _ => false

/-! ## Literal packets -/

private def cookie : List Nat := (List.range 256).map fun i => (i * 7 + 3) % 256

/-- The authentication request of the probe: command 8, tag 1, version 13 with no flag
bits, and a 256-byte cookie. -/
private def authPayload : ByteArray :=
  bytes ([76,0,0,0,8, 76,0,0,0,1, 76,0,0,0,13, 120,0,0,1,0] ++ cookie)

private def authPacket : ByteArray :=
  bytes [0,0,1,20, 255,255,255,255, 0,0,0,0, 0,0,0,0, 0,0,0,0] ++ authPayload

/-- Two frames of signed 16-bit stereo. -/
private def pcm : ByteArray := bytes [16,138, 255,127, 0,128, 1,0]

private def audioPacket : ByteArray :=
  bytes [0,0,0,8, 0,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0] ++ pcm

/-- A reply to tag 1 carrying protocol version 35, as both servers answer. -/
private def authReply : ByteArray := bytes [76,0,0,0,2, 76,0,0,0,1, 76,0,0,0,35]

private def authReplyPacket : ByteArray :=
  bytes [0,0,0,15, 255,255,255,255, 0,0,0,0, 0,0,0,0, 0,0,0,0] ++ authReply

/-- A credit message: command 61, a tag, channel 0, 8820 bytes. -/
private def request : ByteArray :=
  bytes [76,0,0,0,61, 76,255,255,255,255, 76,0,0,0,0, 76,0,0,34,116]

private def requestPacket : ByteArray :=
  bytes [0,0,0,20, 255,255,255,255, 0,0,0,0, 0,0,0,0, 0,0,0,0] ++ request

private def vectors : Bool :=
  authPacket.size == 296 &&
  (Frame.encodeControl lim authPayload).toOption == some authPacket &&
  (Frame.decode lim authPacket).toOption == some (.control authPayload) &&
  (Frame.encodeAudio lim 0 pcm).toOption == some audioPacket &&
  (Frame.encode lim (.audio 0 0 .relative pcm)).toOption == some audioPacket &&
  (Frame.decode lim audioPacket).toOption == some (.audio 0 0 .relative pcm) &&
  (Frame.decode lim authReplyPacket).toOption == some (.control authReply) &&
  (Frame.decode lim requestPacket).toOption == some (.control request) &&
  (Frame.encode lim (.control request)).toOption == some requestPacket &&
  (Frame.readDescriptor authPacket).toOption == some ⟨276, 0xFFFFFFFF, 0, 0, 0⟩ &&
  (Descriptor.mk 276 0xFFFFFFFF 0 0 0).fixed.bytes == authPacket.extract 0 20

/-! ## Streams cut at every offset -/

private def stream : ByteArray := authReplyPacket ++ audioPacket ++ requestPacket

/-- Start, size and content of the three frames of `stream`. -/
private def frames : List (Nat × Nat × Frame) :=
  [(0, 35, .control authReply), (35, 28, .audio 0 0 .relative pcm), (63, 40, .control request)]

/-- Scans frame after frame, as a receive loop does. Gives the frames found and the offset
the last step asked for; `none` on an error or when the fuel runs out. -/
private def drive (b : ByteArray) : Nat → Nat → List Frame → Option (List Frame × Nat)
  | 0, _, _ => none
  | fuel + 1, start, acc =>
    match Frame.scan lim b start with
    | .error _ => none
    | .ok (.need n) => some (acc.reverse, n)
    | .ok (.done f next) => drive b fuel next (f :: acc)

private def cuts : Bool := Id.run do
  if stream.size != 103 || (Frame.decode lim stream).isOk then return false
  for (start, size, f) in frames do
    if (Frame.scan lim stream start).toOption != some (.done f (start + size)) then return false
    if (Frame.decode lim (stream.extract start (start + size))).toOption != some f then
      return false
    for n in [:size] do
      let target := start + (if n < 20 then 20 else size)
      if (Frame.scan lim (stream.extract 0 (start + n)) start).toOption != some (.need target) ||
          (Frame.decode lim (stream.extract start (start + n))).isOk then return false
  for n in [:stream.size + 1] do
    let whole := (frames.filter fun (s, z, _) => s + z ≤ n).map fun (_, _, f) => f
    let target := match frames.filter fun (s, z, _) => n < s + z with
      | [] => stream.size + 20
      | (s, z, _) :: _ => if n < s + 20 then s + 20 else s + z
    if drive (stream.extract 0 n) 8 0 [] != some (whole, target) then return false
  return true

/-! ## Caps -/

private def raised : Limits := { Limits.default with audioReply := 33554432 }
private def lowered : Limits := { Limits.default with audioReply := 100 }
private def closed : Limits := { Limits.default with audioReply := 0 }

private def caps : Bool := Id.run do
  let cap := lim.audioReply
  if cap != 65536 then return false
  -- One above the cap and far above 2^31: refused from the descriptor alone, whatever the
  -- other words say, at any start offset.
  for len in [cap + 1, 2147483648, 2147483649, 4294967295] do
    for (channel, flags) in [(marker, 0), (0, 0), (marker, 7), (3, 2147483648)] do
      let d := desc len channel 0 0 flags
      if !overLimit (Frame.scan lim d) len cap || !overLimit (Frame.decode lim d) len cap ||
          !overLimit (Frame.scan lim (bytes [9, 9] ++ d ++ bytes [1]) 2) len cap then
        return false
  -- Exactly at the cap: awaited, encoded and decoded.
  if (Frame.scan lim (desc cap marker 0 0 0)).toOption != some (.need (20 + cap)) then
    return false
  let full := bytes (List.replicate cap 7)
  let .ok packet := Frame.encodeControl lim full | return false
  if packet.size != cap + 20 || (Frame.decode lim packet).toOption != some (.control full) ||
      (Frame.scan lim (packet.extract 0 (cap + 19))).toOption != some (.need (cap + 20)) then
    return false
  -- The send cap does not move with the limit.
  if !invalidArg (Frame.encodeControl lim (full.push 7)) ||
      !invalidArg (Frame.encodeAudio raised 1 (full.push 7)) ||
      !(Frame.encodeAudio raised 1 full).isOk then return false
  -- A lowered limit binds both directions.
  let p100 := bytes (List.replicate 100 1)
  if !(Frame.encodeAudio lowered 5 p100).isOk ||
      !overLimit (Frame.encodeAudio lowered 5 (p100.push 1)) 101 100 ||
      !overLimit (Frame.scan lowered (desc 101 5 0 0 0)) 101 100 ||
      (Frame.scan lowered (desc 100 5 0 0 0)).toOption != some (.need 120) then return false
  -- The protocol's own 16 MiB cap shows only when the local limit is above it.
  if (Frame.scan raised (desc 16777216 1 0 0 0)).toOption != some (.need (20 + 16777216)) ||
      !malformedAt (Frame.scan raised (bytes [0] ++ desc 16777217 1 0 0 0) 1) 1 ||
      !overLimit (Frame.scan raised (desc 33554433 1 0 0 0)) 33554433 33554432 then
    return false
  -- A zero limit accepts nothing.
  return overLimit (Frame.scan closed (desc 1 1 0 0 0)) 1 0 &&
    malformedAt (Frame.scan closed (desc 0 1 0 0 0)) 0 &&
    overLimit (Frame.encodeControl closed (bytes [1])) 1 0

/-! ## Flags, channels, offsets and start offsets -/

private def edges : Bool := Id.run do
  -- Empty frames, including the payload-free shared-memory release and revoke forms.
  for (channel, flags) in [(marker, 0), (0, 0), (7, 1073741824), (7, 3221225472)] do
    if !malformedAt (Frame.scan lim (bytes [5] ++ desc 0 channel 0 0 flags) 1) 1 then
      return false
  if !invalidArg (Frame.encodeControl lim .empty) || !invalidArg (Frame.encodeAudio lim 0 .empty)
    then return false
  -- Control packets: any flag is refused; the offset words are not examined.
  for flags in [1, 3, 256, 8388608, 2147483648, 4294967295] do
    if !malformedAt (Frame.scan lim (bytes [5, 5, 5] ++ desc 1 marker 0 0 flags ++ bytes [9]) 3) 19
      then return false
  if (Frame.decode lim (desc 1 marker 305419896 2271560481 0 ++ bytes [9])).toOption !=
      some (.control (bytes [9])) then return false
  -- Audio packets: the flags word is exactly a seek mode.
  for (flags, seek) in [(0, Seek.relative), (1, .absolute), (2, .relativeOnRead), (3, .relativeEnd)] do
    let b := desc 2 6 0 0 flags ++ bytes [1, 2]
    if (Frame.decode lim b).toOption != some (.audio 6 0 seek (bytes [1, 2])) ||
        (Frame.encodeAudio lim 6 (bytes [1, 2]) 0 seek).toOption != some b then return false
  for flags in [4, 255, 256, 8388608, 536870912, 1073741824, 2147483648, 3221225472, 4294967295] do
    if !malformedAt (Frame.scan lim (desc 16 6 0 0 flags ++ bytes (List.replicate 16 0))) 16 then
      return false
  -- Channels next to the marker; the marker itself is never an audio channel.
  for channel in [0, 1, 4294967294] do
    let b := desc 1 channel 0 0 0 ++ bytes [8]
    if (Frame.decode lim b).toOption != some (.audio (UInt32.ofNat channel) 0 .relative (bytes [8])) ||
        (Frame.encodeAudio lim (UInt32.ofNat channel) (bytes [8])).toOption != some b then
      return false
  if !invalidArg (Frame.encodeAudio lim 0xFFFFFFFF (bytes [8])) ||
      !invalidArg (Frame.encode lim (.audio 0xFFFFFFFF 9 .absolute (bytes [8]))) then return false
  -- The 64-bit offset is the high word, then the low word.
  let split := desc 1 2 19088743 2309737967 3 ++ bytes [5]
  if (Frame.decode lim split).toOption != some (.audio 2 0x0123456789ABCDEF .relativeEnd (bytes [5])) ||
      (Frame.encodeAudio lim 2 (bytes [5]) 0x0123456789ABCDEF .relativeEnd).toOption != some split ||
      (Frame.encodeAudio lim 2 (bytes [5]) 0xFFFFFFFFFFFFFFFF).toOption !=
        some (desc 1 2 marker marker 0 ++ bytes [5]) ||
      (Frame.encodeAudio lim 2 (bytes [5]) 0x100000000).toOption !=
        some (desc 1 2 1 0 0 ++ bytes [5]) then return false
  -- Start offsets: past the end, at the end, and short buffers.
  if !malformedAt (Frame.scan lim (bytes [1, 2, 3]) 4) 4 ||
      (Frame.scan lim (bytes [1, 2, 3]) 3).toOption != some (.need 23) ||
      (Frame.scan lim .empty).toOption != some (.need 20) || (Frame.decode lim .empty).isOk then
    return false
  let nineteen := (desc 5 marker 0 0 0).extract 0 19
  return (Frame.scan lim nineteen).toOption == some (.need 20) &&
    (Frame.scan lim (desc 5 marker 0 0 0)).toOption == some (.need 25) &&
    (Frame.scan lim (desc 5 marker 0 0 0 ++ bytes [1, 2, 3, 4])).toOption == some (.need 25) &&
    !(Frame.decode lim (desc 5 marker 0 0 0 ++ bytes [1, 2, 3, 4, 5, 6])).isOk

/-! ## Properties -/

private def word (b : ByteArray) (i : Nat) : Nat :=
  (((b.get! i).toNat * 256 + (b.get! (i + 1)).toNat) * 256 + (b.get! (i + 2)).toNat) * 256 +
    (b.get! (i + 3)).toNat

private def seekOf : Nat → Seek
  | 0 => .relative
  | 1 => .absolute
  | 2 => .relativeOnRead
  | _ => .relativeEnd

/-- What the protocol document says one scanning step answers, written directly on the
bytes with `Nat` arithmetic. `none` stands for every error. -/
private def model (l : Limits) (b : ByteArray) (start : Nat) : Option Frame.Scan :=
  if start > b.size then none
  else if b.size < start + 20 then some (.need (start + 20))
  else
    let length := word b start
    let channel := word b (start + 4)
    let flags := word b (start + 16)
    if length > l.audioReply || length == 0 || length > 16777216 then none
    else if channel == marker && flags != 0 then none
    else if channel != marker && flags > 3 then none
    else if b.size < start + 20 + length then some (.need (start + 20 + length))
    else
      let payload := b.extract (start + 20) (start + 20 + length)
      let frame : Frame :=
        if channel == marker then .control payload
        else .audio (UInt32.ofNat channel)
          (UInt64.ofNat (word b (start + 8) * two32 + word b (start + 12))) (seekOf flags) payload
      some (.done frame (start + 20 + length))

/-- The promises of a successful step, checked on the answer itself. -/
private def promises (l : Limits) (b : ByteArray) (start : Nat) : Bool :=
  match Frame.scan l b start with
  | .error _ => true
  | .ok (.need n) => start ≤ b.size && b.size < n && start + 20 ≤ n && n ≤ start + 20 + l.audioReply
  | .ok (.done f next) =>
    start + 20 < next && next ≤ b.size && next == start + 20 + f.payload.size &&
      f.payload.size ≤ l.audioReply && f.payload == b.extract (start + 20) next

/-- The scanner agrees with the model, keeps its promises, and names the limit whenever a
complete descriptor announces more than the limit. -/
private def agrees (l : Limits) (b : ByteArray) (start : Nat) : Bool :=
  let r := Frame.scan l b start
  r.toOption == model l b start && promises l b start &&
    (if start + 20 ≤ b.size && word b start > l.audioReply then
      overLimit r (word b start) l.audioReply else true)

/-- Kind (0 is a control packet), channel, offset, seek mode, payload, bytes before the
frame and bytes after it. -/
private abbrev Case := Nat × Nat × Nat × Nat × List Nat × List Nat × List Nat

private def genByte : Gen Nat :=
  Gen.frequency (Gen.nat 255) [(2, Gen.pure 0), (2, Gen.pure 255), (1, Gen.nat 3), (4, Gen.nat 255)]

private def genChannel : Gen Nat :=
  Gen.frequency (Gen.nat marker)
    [(2, Gen.pure 0), (1, Gen.pure 1), (2, Gen.pure (marker - 1)), (1, Gen.pure marker),
     (3, Gen.nat marker)]

private def genOffset : Gen Nat :=
  Gen.frequency (Gen.pure 0)
    [(3, Gen.pure 0), (1, Gen.pure marker), (1, Gen.pure two32), (1, Gen.pure (two32 * two32 - 1)),
     (2, do return (← Gen.nat marker) * two32 + (← Gen.nat marker))]

private def genPayload : Gen (List Nat) :=
  Gen.frequency (Gen.listOf 64 genByte)
    [(1, Gen.pure []), (2, Gen.vector 1 genByte), (5, Gen.listOf 64 genByte),
     (1, Gen.vector 300 genByte)]

private def genCase : Gen Case := do
  return (← Gen.nat 2, ← genChannel, ← genOffset, ← Gen.nat 3, ← genPayload,
    ← Gen.listOf 24 genByte, ← Gen.listOf 44 genByte)

private def frameOf : Case → Frame
  | (kind, channel, offset, seek, payload, _, _) =>
    if kind == 0 then .control (bytes payload)
    else .audio (UInt32.ofNat channel) (UInt64.ofNat offset) (seekOf seek) (bytes payload)

/-- The encoder succeeds exactly on valid frames, and an encoding is recovered between any
prefix and suffix. -/
private def roundTrip (c : Case) : Bool :=
  let (kind, channel, _, _, payload, pre, tail) := c
  let f := frameOf c
  let valid := payload.length != 0 && payload.length ≤ 65536 &&
    (kind == 0 || channel % two32 != marker)
  match Frame.encode lim f with
  | .error _ => !valid
  | .ok b =>
    let buffer := bytes pre ++ b ++ bytes tail
    let expected : Option Frame.Scan := some (.done f (pre.length + b.size))
    valid && b.size == 20 + payload.length && word b 0 == payload.length &&
      b.extract 20 b.size == bytes payload &&
      (Frame.scan lim buffer pre.length).toOption == expected &&
      model lim buffer pre.length == expected &&
      (Frame.decode lim b).toOption == some f

/-- A case, byte edits (position, value), bytes cut from the end, and a second start. -/
private abbrev Mutation := Case × List (Nat × Nat) × Nat × Nat

private def genMutation : Gen Mutation := do
  let c ← genCase
  let (_, _, _, _, _, pre, _) := c
  let edit : Gen (Nat × Nat) := do
    let pos ← Gen.frequency (Gen.nat 400)
      [(3, do return pre.length + (← Gen.nat 19)), (1, Gen.nat 400)]
    return (pos, ← genByte)
  return (c, ← Gen.listOf 3 edit, ← Gen.frequency (Gen.pure 0) [(2, Gen.pure 0), (1, Gen.nat 60)],
    ← Gen.nat 80)

private def applyEdits (b : ByteArray) : List (Nat × Nat) → ByteArray
  | [] => b
  | (i, v) :: rest =>
    applyEdits (if b.size == 0 then b else b.set! (i % b.size) (UInt8.ofNat v)) rest

/-- A valid stream with a few bytes changed and its end cut off still gets a model answer,
under the default limit and under a small one. -/
private def mutated (m : Mutation) : Bool :=
  let (c, edits, cut, start) := m
  let (_, _, _, _, _, pre, tail) := c
  match Frame.encode lim (frameOf c) with
  | .error _ => true
  | .ok b =>
    let whole := applyEdits (bytes pre ++ b ++ bytes tail) edits
    let part := whole.extract 0 (whole.size - cut % (whole.size + 1))
    agrees lim part pre.length && agrees lim part (start % (part.size + 2)) &&
      agrees lowered part pre.length

/-- Bytes, a start offset and an index into a list of limits. -/
private abbrev Garbage := List Nat × Nat × Nat

private def genGarbage : Gen Garbage := do
  let size ← Gen.frequency (Gen.nat 60)
    [(1, Gen.pure 0), (1, Gen.pure 19), (1, Gen.pure 20), (1, Gen.pure 21), (6, Gen.nat 60)]
  return (← Gen.vector size genByte, ← Gen.nat 62, ← Gen.nat 4)

/-- Arbitrary bytes get a model answer under limits from zero to above the protocol cap. -/
private def garbage (g : Garbage) : Bool :=
  let (xs, start, pick) := g
  let cap := [0, 1, 5, 65536, 33554432].getD pick 65536
  agrees { Limits.default with audioReply := cap } (bytes xs) (start % (xs.length + 3))

/-- Every check of the suite, with `trials` cases per property. -/
def checks (trials : Nat) : IO Nat := do
  let a ← expect "probe packets: auth, audio, auth reply and credit, byte for byte" vectors
  let b ← expect "three frames back to back, cut at every offset" cuts
  let c ← expect "lengths at, one above and far above the limit; send and protocol caps" caps
  let d ← expect "empty frames, flags, channels, 64-bit offsets and start offsets" edges
  let e ← check "valid frames round-trip between a prefix and a suffix" genCase roundTrip trials
  let f ← check "mutated and cut streams agree with the reference model" genMutation mutated trials
  let g ← check "random bytes agree with the reference model under five limits" genGarbage
    garbage trials
  return a + b + c + d + e + f + g

/-- Literal packets, cuts, caps, edge cases and three properties of the descriptor codec. -/
def suite : Suite where
  name := "pulse.frame"
  run := checks 500

end Tests.Pulse.Frame
