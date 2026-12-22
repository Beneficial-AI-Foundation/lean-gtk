import LeanGtk.Backend.Pulse.Wire.Message
import Tests.Kit.Suite
import Tests.Kit.Prop

/-!
# Messages from the sound server (Plan.md §4.15 M-6, M-7 (d); §4.10 B-1, B-2)

Control payloads written by hand from `docs/sound-protocol.md` (sections 6 and 7), each cut at
every length and followed by bytes that are no tagged value; unknown commands; fields of the
wrong kind and out of range; error codes; the receive limit; frames; and property tests
against a reference decoder written on lists of byte values.
-/

namespace Tests.Pulse.Message
open LeanGtk LeanGtk.Pulse.Wire Tests.Kit

private def lim : Limits := .default

private def bytes (xs : List Nat) : ByteArray := ⟨(xs.map UInt8.ofNat).toArray⟩

private def ascii (s : String) : List Nat := s.toList.map Char.toNat

private def be32 (n : Nat) : List Nat :=
  [n / 16777216 % 256, n / 65536 % 256, n / 256 % 256, n % 256]

/-- A tagged 32-bit value. -/
private def word (n : Nat) : List Nat := 76 :: be32 n

/-- The tag of a message that answers nothing. -/
private def noTag : List Nat := [76, 255, 255, 255, 255]

private def decode (xs : List Nat) : Result ServerMessage := ServerMessage.decode lim (bytes xs)

private def reply (s : ReplyShape) (xs : List Nat) : Result Reply := decodeReply lim s (bytes xs)

private def gives (xs : List Nat) (m : ServerMessage) : Bool := (decode xs).toOption == some m

private def protocolErr {α : Type} : Result α → Bool
  | .error (.protocol s _) => s == "sound server"
  | _ => false

private def malformedAt {α : Type} (r : Result α) (offset : Nat) : Bool :=
  match r with
  | .error (.malformed s o _) => s == "sound server" && o == offset
  | _ => false

/-- One of the two errors a payload within the limit can give. -/
private def refused {α : Type} : Result α → Bool
  | .error (.protocol s _) | .error (.malformed s _ _) => s == "sound server"
  | _ => false

private def overLimit {α : Type} (r : Result α) (value : Nat) : Bool :=
  match r with
  | .error e => e == .limitExceeded .audioReply value lim.audioReply
  | .ok _ => false

/-! ## Literal payloads -/

/-- Every message of section 7: its bytes, how many of them must be there, and its meaning.
The moved message has the fields after the channel that the document describes. -/
private def messages : List (List Nat × Nat × ServerMessage) :=
  [([76,0,0,0,2, 76,0,0,0,7], 10, .reply 7),
   ([76,0,0,0,0, 76,0,0,0,9, 76,0,0,0,5], 15, .error 9 5),
   ([76,0,0,0,61, 76,255,255,255,255, 76,0,0,0,3, 76,0,0,16,0], 20, .request 3 4096),
   ([76,0,0,0,62, 76,255,255,255,255, 76,0,0,0,3], 15, .overflow 3),
   ([76,0,0,0,63, 76,255,255,255,255, 76,0,0,0,3], 15, .underflow (some 3)),
   ([76,0,0,0,86, 76,255,255,255,255, 76,0,0,0,0], 15, .started (some 0)),
   ([76,0,0,0,64, 76,255,255,255,255, 76,0,0,1,0], 15, .killed 256),
   ([76,0,0,0,76, 76,255,255,255,255, 76,0,0,0,3, 49], 16, .suspended 3 true),
   ([76,0,0,0,76, 76,0,0,0,0, 76,0,0,0,3, 48], 16, .suspended 3 false),
   ([76,0,0,0,78, 76,255,255,255,255, 76,0,0,0,5, 76,0,0,0,1, 116] ++ ascii "null" ++
      [0, 48], 15, .moved 5),
   ([76,0,0,0,94, 76,255,255,255,255], 10, .other 94)]

/-- Creation reply (section 6.6), all thirteen fields: channel 2, index 40, first credit
9600, cap 4 MiB, target 9600, prebuffer 7200, smallest request 2400, 48 kHz signed 16-bit
stereo, then map, sink, sink name, suspended and latency. -/
private def createdBytes : List Nat :=
  [76,0,0,0,2, 76,0,0,0,3, 76,0,0,0,2, 76,0,0,0,40, 76,0,0,37,128, 76,0,64,0,0, 76,0,0,37,128,
    76,0,0,28,32, 76,0,0,9,96, 97,3,2,0,0,187,128,
    109,2,1,2, 76,0,0,0,0, 116] ++ ascii "null" ++ [0, 48, 85,0,0,0,0,0,0,0,0]

private def createdStream : CreatedStream :=
  ⟨2, 40, 9600, ⟨4194304, 9600, 7200, 2400⟩, ⟨3, 2, 48000⟩⟩

/-- Latency reply (section 6.10): nine fields, a negative read index and an all-ones
"underrun for". -/
private def latencyBytes : List Nat :=
  [76,0,0,0,2, 76,0,0,0,7, 85,0,0,0,0,0,0,78,32, 85,0,0,0,0,0,0,0,0, 49,
    84,0,0,0,1,0,0,0,2, 84,0,0,0,3,0,0,0,4, 114,0,0,0,0,0,0,16,0,
    114,255,255,255,255,255,255,255,254, 82,255,255,255,255,255,255,255,255,
    82,0,0,0,0,0,0,1,0]

/-- Every shape of reply: its bytes, how many of them must be there, and its meaning. -/
private def replies : List (List Nat × Nat × Reply) :=
  -- Version word 35 with both flag bits of section 6.4 set.
  [([76,0,0,0,2, 76,0,0,0,1, 76,192,0,0,35], 15, .auth 35),
   ([76,0,0,0,2, 76,0,0,0,1, 76,0,0,0,13], 15, .auth 13),
   ([76,0,0,0,2, 76,0,0,0,2, 76,0,0,0,77], 15, .clientName 77),
   (createdBytes, 52, .created createdStream),
   (latencyBytes, 65, .latency ⟨true, 4096, -2⟩),
   ([76,0,0,0,2, 76,0,0,0,8], 10, .ack)]

/-- Each payload says what the document says, and also with bytes after it that are no
tagged value. -/
private def vectors : Bool :=
  (messages.all fun (xs, _, m) => gives xs m && gives (xs ++ [0, 255, 86]) m) &&
  (replies.all fun (xs, _, r) =>
    (reply r.shape xs).toOption == some r &&
      (reply r.shape (xs ++ [0, 255, 86])).toOption == some r &&
      (decode xs).toOption.any fun | .reply _ => true | _ => false) &&
  (PlaybackPosition.mk true 4096 (-2)).buffered == 4098 &&
  (PlaybackPosition.mk true (-5) 4).buffered == -9

/-- Every payload cut at every length: it decodes exactly when the fields that are read are
whole. An underflow or started message cut after its tag names no stream. -/
private def cuts : Bool := Id.run do
  for (xs, need, m) in messages do
    for n in [:xs.length + 1] do
      let r := decode (xs.take n)
      if n < need then
        let nameless : Bool := match m with
          | .underflow _ => r.toOption == some (.underflow none)
          | .started _ => r.toOption == some (.started none)
          | _ => false
        if !(if nameless then n == 10 else refused r) then return false
      else if r.toOption != some m then return false
  for (xs, need, r) in replies do
    for n in [:xs.length + 1] do
      let got := reply r.shape (xs.take n)
      if !(if n < need then refused got else got.toOption == some r) then return false
  return true

/-! ## Unknown commands, wrong fields -/

/-- Every command number up to 300 that is not listed, and some large ones, whatever follows
the tag; and unlisted commands without a tag. -/
private def unknown : Bool :=
  let listed := [0, 2, 61, 62, 63, 64, 76, 78, 86]
  ((List.range 300 ++ [65535, 4294901760, 4294967295]).all fun n =>
    listed.contains n ||
      (gives (word n ++ noTag) (.other (UInt32.ofNat n)) &&
        gives (word n ++ word 1 ++ [90, 1, 2]) (.other (UInt32.ofNat n)))) &&
  protocolErr (decode (word 94)) && protocolErr (decode (word 94 ++ [78]))

/-- Fields that are missing, of another kind, or malformed. -/
private def wrongFields : Bool :=
  protocolErr (decode []) && protocolErr (decode [78]) && protocolErr (decode [49, 48]) &&
  malformedAt (decode [90, 1, 2, 3, 4]) 0 &&
  malformedAt (decode (word 61 ++ [76, 255, 255])) 6 &&
  -- A string where the channel or the credit belongs, a number for a boolean.
  protocolErr (decode (word 61 ++ noTag ++ [116, 99, 0] ++ word 4096)) &&
  protocolErr (decode (word 61 ++ noTag ++ word 3 ++ [78])) &&
  protocolErr (decode (word 76 ++ noTag ++ word 3 ++ word 1)) &&
  protocolErr (decode (word 78 ++ noTag ++ [116, 99, 0])) &&
  protocolErr (decode (word 0 ++ word 1 ++ [49])) &&
  -- The control channel is never a stream.
  ([61, 62, 64, 76, 78].all fun n =>
    protocolErr (decode (word n ++ noTag ++ word 4294967295 ++ word 1))) &&
  gives (word 63 ++ noTag ++ word 4294967295) (.underflow none) &&
  gives (word 86 ++ noTag ++ [49]) (.started none) &&
  malformedAt (decode (word 63 ++ noTag ++ [76, 0])) 11 &&
  -- The smallest and the largest credit are kept as they are.
  gives (word 61 ++ noTag ++ word 3 ++ word 0) (.request 3 0) &&
  gives (word 61 ++ noTag ++ word 3 ++ word 4294967295) (.request 3 4294967295)

/-- The creation reply with these fields. -/
private def creation (channel cap target prebuffer minRequest format channels rate : Nat) :
    Result Reply :=
  reply .created (word 2 ++ word 3 ++ word channel ++ word 40 ++ word 9600 ++ word cap ++
    word target ++ word prebuffer ++ word minRequest ++ [97, format, channels] ++ be32 rate)

private def wrongReplies : Bool :=
  -- A version below 13, whatever the flag bits; and one shape read as another.
  protocolErr (reply .auth (word 2 ++ word 1 ++ word 12)) &&
  protocolErr (reply .auth (word 2 ++ word 1 ++ [76, 255, 255, 0, 12])) &&
  protocolErr (reply .auth (word 2 ++ word 1 ++ [78])) &&
  protocolErr (reply .clientName (word 2 ++ word 1)) &&
  protocolErr (reply .latency createdBytes) && protocolErr (reply .created latencyBytes) &&
  -- An error or another message is not a reply.
  protocolErr (reply .ack (word 0 ++ word 1 ++ word 5)) &&
  protocolErr (reply .clientName (word 61 ++ word 1 ++ word 5)) &&
  -- The unconfirmed values of a latency reply may be of any kind, but not malformed.
  (reply .latency (word 2 ++ word 7 ++ [78, 49, 48, 116, 0] ++ word 1 ++
      [114,0,0,0,0,0,0,0,9, 114,0,0,0,0,0,0,0,4])).toOption ==
    some (.latency ⟨false, 9, 4⟩) &&
  malformedAt (reply .latency (word 2 ++ word 7 ++ [86, 0, 0, 0, 0])) 10 &&
  -- The limits of the creation reply's fields, on both sides.
  (creation 0 1 1 1 1 0 1 1).isOk && (creation 4294967294 9 9 9 9 12 32 768000).isOk &&
  (creation 1 4294967295 9600 4294967295 4294967295 3 2 48000).isOk &&
  (creation 1 1 0 0 0 3 2 48000).isOk &&
  protocolErr (creation 4294967295 9 9 9 9 3 2 48000) &&
  protocolErr (creation 1 0 0 0 0 3 2 48000) && protocolErr (creation 1 9 10 9 9 3 2 48000) &&
  protocolErr (creation 1 9 9 10 9 3 2 48000) && protocolErr (creation 1 9 9 9 10 3 2 48000) &&
  protocolErr (creation 1 9 9 9 9 13 2 48000) && protocolErr (creation 1 9 9 9 9 3 0 48000) &&
  protocolErr (creation 1 9 9 9 9 3 33 48000) && protocolErr (creation 1 9 9 9 9 3 2 0) &&
  protocolErr (creation 1 9 9 9 9 3 2 768001)

private def errorCodes : Bool :=
  ([0, 1, 5, 7, 19, 26, 27, 4294967295].all fun n =>
    gives (word 0 ++ word 4 ++ word n) (.error 4 (UInt32.ofNat n))) &&
  ServerError.name ServerError.accessDenied == some "access denied" &&
  ServerError.name ServerError.noEntity == some "no such entity" &&
  ServerError.name 7 == some "protocol error" &&
  ServerError.name 19 == some "operation not supported" &&
  ServerError.name 26 == some "device or resource busy" &&
  ServerError.name 27 == none && ServerError.name 4294967295 == none &&
  ServerError.describe 5 == "no such entity (code 5)" &&
  ServerError.describe 27 == "unknown error (code 27)"

/-! ## The limit, frames and the model server -/

private def caps : Bool :=
  let cap := lim.audioReply
  let full := bytes (word 94 ++ noTag ++ List.replicate (cap - 10) 255)
  let ack := bytes (word 2 ++ noTag ++ List.replicate (cap - 10) 0)
  (ServerMessage.decode lim full).toOption == some (.other 94) &&
    (decodeReply lim .ack ack).toOption == some .ack &&
    overLimit (ServerMessage.decode lim (full.push 0)) (cap + 1) &&
    overLimit (decodeReply lim .ack (ack.push 0)) (cap + 1)

private def frames : Bool :=
  (messages.all fun (xs, _, m) =>
    match Frame.encodeControl lim (bytes xs) with
    | .error _ => false
    | .ok f =>
      match Frame.scan lim (bytes [1, 2, 3] ++ f ++ bytes [4, 5]) 3 with
      | .ok (.done frame next) => next == 3 + f.size &&
        (ServerMessage.ofFrame lim frame).toOption == some (some m)
      | _ => false) &&
  -- Audio from the server is dropped, even when its bytes look like a message.
  (ServerMessage.ofFrame lim (.audio 3 0 .relative (bytes (word 2 ++ word 7)))).toOption ==
    some none &&
  protocolErr (ServerMessage.ofFrame lim (.control (bytes (word 2))))

/-- What the model server refuses to send, and one of its encodings byte for byte. -/
private def model : Bool :=
  !(ServerMessage.encode lim (.request 0xFFFFFFFF 1)).isOk &&
  !(ServerMessage.encode lim (.underflow (some 0xFFFFFFFF))).isOk &&
  !(ServerMessage.encode lim (.other 61)).isOk && (ServerMessage.encode lim (.other 60)).isOk &&
  !(Reply.encode lim 1 (.auth 12)).isOk && !(Reply.encode lim 1 (.auth 65536)).isOk &&
  !(Reply.encode lim 1 (.created { createdStream with channel := 0xFFFFFFFF })).isOk &&
  (ServerMessage.encode lim (.request 3 4096)).toOption ==
    some (bytes (word 61 ++ noTag ++ word 3 ++ word 4096)) &&
  (Reply.encode lim 3 (.created createdStream)).toOption == some (bytes (createdBytes.take 52))

/-! ## Properties -/

private def genWord : Gen Nat :=
  Gen.frequency (Gen.nat 300)
    [(1, Gen.pure 0), (1, Gen.pure 4294967295), (3, Gen.nat 300), (2, Gen.nat 4294967295)]

private def genByte : Gen Nat := Gen.frequency (Gen.nat 255) [(1, Gen.pure 0), (4, Gen.nat 255)]

/-- Kind, three words, a boolean, and bytes that follow. -/
private abbrev Seed := Nat × Nat × Nat × Nat × Bool × List Nat

private def genSeed : Gen Seed := do
  return (← Gen.nat 14, ← genWord, ← genWord, ← genWord, ← Gen.bool, ← Gen.listOf 12 genByte)

private def messageOf : Seed → ServerMessage
  | (kind, a, b, _, on, _) =>
    let x := UInt32.ofNat a
    let y := UInt32.ofNat b
    match kind with
    | 0 => .reply x
    | 1 => .error x y
    | 2 | 3 => .request x y
    | 4 => .overflow x
    | 5 => .underflow (some x)
    | 6 => .underflow none
    | 7 => .started (some x)
    | 8 => .started none
    | 9 => .killed x
    | 10 => .suspended x on
    | 11 => .moved x
    | _ => .other x

/-- A message with any tag, some more values and any bytes after them. -/
private def messageTrip (c : Seed) : Bool :=
  let m := messageOf c
  let (_, a, _, tag, on, junk) := c
  let nameless := m == .underflow none || m == .started none
  let extra : List Value := if nameless || !on then [] else [.text "more", .u64 9]
  let junk := if nameless then [] else junk
  match m.encode lim (UInt32.ofNat tag) extra with
  | .error _ => match m with
    | .other n => [0, 2, 61, 62, 63, 64, 76, 78, 86].contains n
    | _ => a == 4294967295
  | .ok b => (ServerMessage.decode lim (b ++ bytes junk)).toOption == some m

private def replyOf : Seed → Reply
  | (kind, a, b, c, on, _) =>
    let x := UInt32.ofNat a
    let y := UInt32.ofNat b
    let z := UInt32.ofNat c
    match kind % 5 with
    | 0 => .auth (a % 65600)
    | 1 => .clientName x
    | 2 => .created ⟨x, y, z, ⟨max y z, y, min y z, z⟩,
        ⟨UInt8.ofNat (b % 14), UInt8.ofNat (c % 34), UInt32.ofNat (a % 800000)⟩⟩
    | 3 => .latency ⟨on, x.toUInt64.toInt64 - 1000, (y.toUInt64 <<< 32).toInt64⟩
    | _ => .ack

private def replyTrip (c : Seed) : Bool :=
  let r := replyOf c
  let (_, _, _, tag, on, junk) := c
  let extra : List Value := if on then [.null, .u32 1] else []
  match r.encode lim (UInt32.ofNat tag) extra with
  | .error _ => !decide r.Valid
  | .ok b =>
    let b := b ++ bytes junk
    decide r.Valid && (decodeReply lim r.shape b).toOption == some r &&
      (ServerMessage.decode lim b).toOption == some (.reply (UInt32.ofNat tag))

private def refWord : List Nat → Option (Nat × List Nat)
  | 76 :: a :: b :: c :: d :: t => some (a * 16777216 + b * 65536 + c * 256 + d, t)
  | _ => none

/-- The reference decoder for payloads of 32-bit words and booleans: `none` for every
error. -/
private def refDecode (xs : List Nat) : Option ServerMessage := do
  let (command, t) ← refWord xs
  let (tag, t) ← refWord t
  let stream : Option (UInt32 × List Nat) := do
    let (c, t) ← refWord t
    if c == 4294967295 then none else some (UInt32.ofNat c, t)
  match command with
  | 0 => return .error (UInt32.ofNat tag) (UInt32.ofNat (← refWord t).1)
  | 2 => return .reply (UInt32.ofNat tag)
  | 61 =>
    let (c, t) ← stream
    return .request c (UInt32.ofNat (← refWord t).1)
  | 62 => return .overflow (← stream).1
  | 63 => return .underflow (stream.map (·.1))
  | 64 => return .killed (← stream).1
  | 76 =>
    let (c, t) ← stream
    match t with
    | 48 :: _ => return .suspended c false
    | 49 :: _ => return .suspended c true
    | _ => none
  | 78 => return .moved (← stream).1
  | 86 => return .started (stream.map (·.1))
  | n => return .other (UInt32.ofNat n)

/-- Words, booleans and null strings after a command that is mostly a listed one. -/
private def genFields : Gen (List Nat) := do
  let command ← Gen.frequency genWord
    [(5, do return [0, 2, 61, 62, 63, 64, 76, 78, 86].getD (← Gen.nat 8) 0), (1, genWord)]
  let part := Gen.frequency (do return word (← genWord))
    [(6, do return word (← genWord)), (1, Gen.pure [48]), (1, Gen.pure [49]), (1, Gen.pure [78])]
  return word command ++ (← Gen.listOf 4 part).flatten

private def agrees (xs : List Nat) : Bool :=
  let r := decode xs
  r.toOption == refDecode xs && (r.isOk || refused r)

/-- Every payload, however broken, gives a message or one of the two errors, in every
shape; and a reply of any shape is a reply message. -/
private def total (xs : List Nat) : Bool :=
  let r := decode xs
  (r.isOk || refused r) &&
    [ReplyShape.auth, .clientName, .created, .latency, .ack].all fun s =>
      match reply s xs with
      | .ok body => body.shape == s && r.toOption.any fun | .reply _ => true | _ => false
      | e => refused e

/-- A payload from the document with some bytes changed and the end cut off. -/
private def genMutation : Gen (List Nat) := do
  let all := messages.map (·.1) ++ replies.map (·.1)
  let xs := all.getD (← Gen.nat (all.length - 1)) []
  let edits ← Gen.listOf 3 (Gen.pair (Gen.nat 90) genByte)
  let xs := edits.foldl (fun xs (i, x) => xs.set (i % xs.length) x) xs
  let cut ← Gen.frequency (Gen.pure 0) [(3, Gen.pure 0), (1, Gen.nat 20)]
  return xs.take (xs.length - cut)

/-- Every check of the suite, with `trials` cases per property. -/
def checks (trials : Nat) : IO Nat := do
  let a ← expect "messages and replies from the protocol document" vectors
  let b ← expect "every payload cut at every length" cuts
  let c ← expect "unknown commands are skipped" unknown
  let d ← expect "message fields missing, wrong or out of range" wrongFields
  let e ← expect "reply fields missing, wrong or out of range" wrongReplies
  let f ← expect "error codes, known and unknown" errorCodes
  let g ← expect "payloads at and one above the limit" caps
  let h ← expect "messages inside frames, audio frames dropped" frames
  let i ← expect "what the model server sends and refuses" model
  let j ← check "messages round-trip with more after them" genSeed messageTrip trials
  let k ← check "replies round-trip with more after them" genSeed replyTrip trials
  let l ← check "random fields agree with the reference decoder" genFields agrees trials
  let m ← check "mutated payloads give a message or an error" genMutation total trials
  return a + b + c + d + e + f + g + h + i + j + k + l + m

/-- Literal payloads, cuts, unknown commands, ranges, caps, frames and four properties of the
server message decoder. -/
def suite : Suite where
  name := "pulse.message"
  run := checks 400

end Tests.Pulse.Message
