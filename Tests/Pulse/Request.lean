import LeanGtk.Backend.Pulse.Wire.RequestModel
import Tests.Kit.Suite
import Tests.Kit.Prop

/-!
# Sound-server requests (Plan.md §4.15 M-6, M-9; §4.10 B-2)

Every request written by hand from the tables of `docs/sound-protocol.md` (sections 4 and 6),
descriptor included; what the encoder refuses, at each bound; what the model decoder refuses,
with every fixed byte of a creation request changed and every packet cut at every length; and
property tests against a reference encoder written on lists of byte values.
-/

namespace Tests.Pulse.Request
open LeanGtk LeanGtk.Pulse.Wire Tests.Kit
open LeanGtk.Pulse.Wire.Request (Packet Cookie Stream)

private def lim : Limits := .default

private def bytes (xs : List Nat) : ByteArray := ⟨(xs.map UInt8.ofNat).toArray⟩

private def ascii (s : String) : List Nat := s.toList.map Char.toNat

private def be32 (n : Nat) : List Nat :=
  [n / 16777216 % 256, n / 65536 % 256, n / 256 % 256, n % 256]

/-- All ones: "none", "server default", the control channel and the reserved tag. -/
private def ones : List Nat := [255, 255, 255, 255]

private def invalidArg {α : Type} (r : Result α) : Bool :=
  match r with
  | .error (.invalidArgument _) => true
  | _ => false

private def overLimit {α : Type} (r : Result α) (kind : LimitKind) (value bound : Nat) : Bool :=
  match r with
  | .error e => e == .limitExceeded kind value bound
  | .ok _ => false

/-- A control frame around a payload: length, control channel, three zero words. -/
private def control (payload : List Nat) : ByteArray :=
  bytes (be32 payload.length ++ ones ++ List.replicate 12 0 ++ payload)

/-! ## Literal packets -/

private def cookieBytes : List Nat := (List.range 256).map fun i => (i * 7 + 3) % 256

private def cookie : Cookie :=
  match Cookie.ofBytes (bytes cookieBytes) with
  | .ok c => c
  | .error _ => .zero

/-- 48 kHz signed 16-bit stereo, 9600 bytes of target, sync id 0. -/
private def stereo : Stream :=
  { spec := {}, name := "x", buffer := { target := 9600 }, syncId := 0 }

/-- 8 kHz unsigned 8-bit mono, every size given, paused, sync id 7. -/
private def mono : Stream :=
  { spec := { rate := 8000, channels := .mono, format := .u8 }, name := "é", corked := true,
    buffer := { target := 258, capacity := some 4096, prebuffer := some 1, minRequest := some 2 },
    syncId := 7 }

/-- The creation payload of `stereo` with tag 3 (section 6.6). -/
private def stereoPayload : List Nat :=
  [76,0,0,0,3, 76,0,0,0,3, 97,3,2,0,0,187,128, 109,2,1,2, 76,255,255,255,255, 78,
    76,255,255,255,255, 48, 76,0,0,37,128, 76,255,255,255,255, 76,255,255,255,255,
    76,0,0,0,0, 118,2,0,1,0,0,0,1,0,0, 48,48,48,48,48,48,48,48,48, 80, 116] ++
    ascii "media.name" ++ [0, 76,0,0,0,2, 120,0,0,0,2, 120,0, 78]

private def monoPayload : List Nat :=
  [76,0,0,0,3, 76,0,0,1,0, 97,0,1,0,0,31,64, 109,1,0, 76,255,255,255,255, 78,
    76,0,0,16,0, 49, 76,0,0,1,2, 76,0,0,0,1, 76,0,0,0,2,
    76,0,0,0,7, 118,1,0,1,0,0, 48,48,48,48,48,48,48,48,48, 80, 116] ++
    ascii "media.name" ++ [0, 76,0,0,0,3, 120,0,0,0,3, 195,169,0, 78]

private def literals : List (Packet × ByteArray) :=
  [ (.control 1 (.auth cookie),
      control ([76,0,0,0,8, 76,0,0,0,1, 76,0,0,0,13, 120,0,0,1,0] ++ cookieBytes)),
    (.control 2 (.setClientName "demo"),
      control ([76,0,0,0,9, 76,0,0,0,2, 80, 116] ++ ascii "application.name" ++
        [0, 76,0,0,0,5, 120,0,0,0,5] ++ ascii "demo" ++ [0, 78])),
    (.control 3 (.create stereo), control stereoPayload),
    (.control 256 (.create mono), control monoPayload),
    (.control 4 (.delete 5), control [76,0,0,0,4, 76,0,0,0,4, 76,0,0,0,5]),
    (.control 5 (.cork 5 true), control [76,0,0,0,41, 76,0,0,0,5, 76,0,0,0,5, 49]),
    (.control 6 (.cork 258 false), control [76,0,0,0,41, 76,0,0,0,6, 76,0,0,1,2, 48]),
    (.control 0 (.flush 0), control [76,0,0,0,42, 76,0,0,0,0, 76,0,0,0,0]),
    (.control 0xFFFFFFFE (.drain 0xFFFFFFFE),
      control [76,0,0,0,12, 76,255,255,255,254, 76,255,255,255,254]),
    (.control 9 (.latency 1),
      control [76,0,0,0,14, 76,0,0,0,9, 76,0,0,0,1, 84,0,0,0,0,0,0,0,0]),
    (.audio 3 (bytes [1, 2, 3, 4]),
      bytes [0,0,0,4, 0,0,0,3, 0,0,0,0, 0,0,0,0, 0,0,0,0, 1,2,3,4]) ]

private def vectors : Bool :=
  literals.all fun (p, b) =>
    (p.encode lim).toOption == some b && (Packet.decode lim b).toOption == some p &&
      match p with
      | .control _ r => b.size == 20 + r.payloadSize
      | .audio _ d => b.size == 20 + d.size

/-- Every packet cut at every length is refused; one more byte is refused by the strict
decoder and ignored by the other. -/
private def cuts : Bool :=
  literals.all fun (p, b) =>
    ((List.range b.size).all fun n => !(Packet.decode lim (b.extract 0 n)).isOk) &&
      !(Packet.decode lim (b.push 0)).isOk &&
      (Packet.decodeAt lim (b.push 0) 0).toOption == some (p, b.size)

/-! ## Refusals -/

private def enc (r : LeanGtk.Pulse.Wire.Request) : Result ByteArray := r.encode lim 1

private def withRate (rate : Nat) : Stream := { stereo with spec := { rate } }

private def withTarget (target : Nat) : Stream := { stereo with buffer := { target } }

/-- The largest 32-bit word. -/
@[noinline] private def top : Nat := 4294967295

/-- Limits that would let through a rate no server takes, and one that needs 33 bits. -/
private def loose : Limits := { Limits.default with audioRate := top * 4 }

private def text (n : Nat) : String := String.ofList (List.replicate n 'a')

private def refusals : Bool :=
  -- Cookies are exactly 256 bytes.
  [0, 255, 257].all (fun n => invalidArg (Cookie.ofBytes (bytes (List.replicate n 1)))) &&
  (enc (.auth .zero)).isOk &&
  -- The reserved tag and the control channel.
  invalidArg (LeanGtk.Pulse.Wire.Request.encode lim 0xFFFFFFFF (.flush 1)) &&
  [.delete 0xFFFFFFFF, .cork 0xFFFFFFFF true, .flush 0xFFFFFFFF, .drain 0xFFFFFFFF,
    .latency 0xFFFFFFFF].all (fun r => invalidArg (enc r)) &&
  invalidArg (Packet.encode lim (.audio 0xFFFFFFFF (bytes [1]))) &&
  -- Names: no NUL, at most 256 bytes (not characters).
  invalidArg (enc (.setClientName "a\x00b")) && invalidArg (enc (.setClientName (text 257))) &&
  (enc (.setClientName (text 256))).isOk && (enc (.setClientName "")).isOk &&
  invalidArg (enc (.setClientName (String.ofList (List.replicate 129 'é')))) &&
  invalidArg (enc (.create { stereo with name := "\x00" })) &&
  invalidArg (enc (.create { stereo with name := text 257 })) &&
  -- Rates.
  !(enc (.create (withRate 7999))).isOk && (enc (.create (withRate 8000))).isOk &&
  (enc (.create (withRate 192000))).isOk &&
  overLimit (enc (.create (withRate 192001))) .audioRate 192001 192000 &&
  ((LeanGtk.Pulse.Wire.Request.create (withRate 768000)).encode loose 1).isOk &&
  invalidArg ((LeanGtk.Pulse.Wire.Request.create (withRate 768001)).encode loose 1) &&
  invalidArg ((LeanGtk.Pulse.Wire.Request.create (withRate (top + 48001))).encode loose 1) &&
  -- Sizes: 0, all ones and more than 32 bits.
  [0, top, top + 1, top + 9601].all (fun n =>
    invalidArg (enc (.create (withTarget n))) &&
    invalidArg (enc (.create { stereo with buffer := { target := 1, capacity := some n } })) &&
    invalidArg (enc (.create { stereo with buffer := { target := 1, prebuffer := some n } })) &&
    invalidArg (enc (.create { stereo with buffer := { target := 1, minRequest := some n } }))) &&
  (enc (.create (withTarget (top - 1)))).isOk &&
  (enc (.create { stereo with syncId := top })).isOk &&
  invalidArg (enc (.create { stereo with syncId := top + 1 }))

/-- The payload limit: at the size of the request, and one below it. -/
private def caps : Bool :=
  let tight (n : Nat) : Limits := { Limits.default with audioReply := n }
  (LeanGtk.Pulse.Wire.Request.encode (tight 276) 1 (.auth cookie)).isOk &&
  overLimit (LeanGtk.Pulse.Wire.Request.encode (tight 275) 1 (.auth cookie)) .audioReply 276 275 &&
  (Packet.encode lim (.audio 1 (bytes (List.replicate 65536 1)))).isOk &&
  invalidArg (Packet.encode lim (.audio 1 (bytes (List.replicate 65537 1)))) &&
  invalidArg (Packet.encode lim (.audio 1 .empty))

/-- The payload offsets of `stereoPayload` whose bytes the caller chooses: the tag, the
sample rate, the capacity, the paused flag, the three other sizes, the sync id and the name's
own byte. -/
private def chosen : List Nat :=
  let word (i : Nat) : List Nat := [i, i + 1, i + 2, i + 3]
  word 6 ++ word 13 ++ word 28 ++ [32] ++ word 34 ++ word 39 ++ word 44 ++ word 49 ++
    [stereoPayload.length - 3]

/-- Changing any other byte of a creation request, to any value, is refused, except that format
code 0 (unsigned 8-bit) is as good as 3; so is any other
command number, a second property, and audio that is not appended. -/
private def strict : Bool := Id.run do
  let b := control stereoPayload
  for i in [:stereoPayload.length] do
    if chosen.contains i then continue
    for x in [:256] do
      if i == 11 && x == 0 then continue
      if b[20 + i]? != some (UInt8.ofNat x) &&
          (Packet.decode lim (b.set! (20 + i) (UInt8.ofNat x))).isOk then return false
  for c in [:256] do
    let allowed := [4, 12, 42].contains c
    if (Packet.decode lim (control [76,0,0,0,c, 76,0,0,0,1, 76,0,0,0,1])).isOk != allowed then
      return false
  let entry := [116, 97, 0, 76,0,0,0,1, 120,0,0,0,1, 0]
  for extra in [[], entry, entry ++ entry] do
    if (Packet.decode lim (control ([76,0,0,0,9, 76,0,0,0,1, 80] ++ extra ++ [78]))).isOk then
      return false
  -- Shared-memory bits in the version word, a seek mode, an offset.
  return !(Packet.decode lim (control ([76,0,0,0,8, 76,0,0,0,1, 76,128,0,0,13, 120,0,0,1,0] ++
      cookieBytes))).isOk &&
    !(Packet.decode lim (bytes [0,0,0,1, 0,0,0,3, 0,0,0,0, 0,0,0,0, 0,0,0,1, 9])).isOk &&
    !(Packet.decode lim (bytes [0,0,0,1, 0,0,0,3, 0,0,0,0, 0,0,0,1, 0,0,0,0, 9])).isOk

/-! ## Properties -/

private def list (b : ByteArray) : List Nat := b.toList.map UInt8.toNat

private def l32 (n : Nat) : List Nat := 76 :: be32 n

private def nameProps (key name : String) : List Nat :=
  let v := list name.toUTF8 ++ [0]
  [80, 116] ++ ascii key ++ [0] ++ l32 v.length ++ [120] ++ be32 v.length ++ v ++ [78]

/-- The bytes of a packet as the document gives them, for any numbers. -/
private def model : Packet → ByteArray
  | .audio c d =>
    bytes (be32 d.size ++ be32 c.toNat ++ List.replicate 12 0 ++ list d)
  | .control tag r =>
    let packet (command : Nat) (fields : List Nat) :=
      control (l32 command ++ l32 tag.toNat ++ fields)
    match r with
    | .auth c => packet 8 (l32 13 ++ [120] ++ be32 256 ++ list c.bytes)
    | .setClientName n => packet 9 (nameProps "application.name" n)
    | .delete c => packet 4 (l32 c.toNat)
    | .cork c p => packet 41 (l32 c.toNat ++ [if p then 49 else 48])
    | .flush c => packet 42 (l32 c.toNat)
    | .drain c => packet 12 (l32 c.toNat)
    | .latency c => packet 14 (l32 c.toNat ++ [84, 0, 0, 0, 0, 0, 0, 0, 0])
    | .create s =>
      let n := if s.spec.channels = .mono then 1 else 2
      let size (o : Option Nat) := l32 (o.getD top)
      packet 3 ([97, if s.spec.format = .u8 then 0 else 3, n] ++ be32 s.spec.rate ++
        (if n = 1 then [109, 1, 0] else [109, 2, 1, 2]) ++ l32 top ++ [78] ++
        size s.buffer.capacity ++ [if s.corked then 49 else 48] ++ l32 s.buffer.target ++
        size s.buffer.prebuffer ++ size s.buffer.minRequest ++ l32 s.syncId ++
        [118, n] ++ (List.replicate n (be32 65536)).flatten ++ List.replicate 9 48 ++
        nameProps "media.name" s.name)

private def okName (s : String) : Bool := !(list s.toUTF8).contains 0 && s.toUTF8.size ≤ 256

private def okSize (n : Nat) : Bool := 0 < n && n < top

/-- Whether a packet can be encoded, by the document's rules and ours. -/
private def sound : Packet → Bool
  | .audio c d => c.toNat != top && 0 < d.size && d.size ≤ 65536
  | .control tag r => tag.toNat != top && match r with
    | .auth _ => true
    | .setClientName n => okName n
    | .create s => 8000 ≤ s.spec.rate && s.spec.rate ≤ 192000 && okName s.name &&
        okSize s.buffer.target && s.syncId ≤ top &&
        [s.buffer.capacity, s.buffer.prebuffer, s.buffer.minRequest].all (·.all okSize)
    | .delete c | .cork c _ | .flush c | .drain c | .latency c => c.toNat != top

/-- A kind, a tag, a channel, six numbers for a stream, and characters or audio bytes. -/
private abbrev Seed := Nat × Nat × Nat × List Nat × List Nat

private def genWord : Gen Nat :=
  Gen.frequency (Gen.nat top)
    [(1, Gen.pure 0), (1, Gen.pure top), (8, Gen.nat 300), (12, Gen.nat top)]

private def genSize : Gen Nat :=
  Gen.frequency genWord [(1, Gen.pure (top + 5)), (30, Gen.natRange 1 (top - 1))]

private def genSeed : Gen Seed := do
  let rate ← Gen.frequency (Gen.natRange 8000 192000)
    [(20, Gen.natRange 8000 192000), (1, Gen.nat 200000)]
  let chars := Gen.listOf 40 (Gen.frequency (Gen.natRange 1 2000)
    [(400, Gen.natRange 1 2000), (1, Gen.pure 0)])
  let text ← Gen.frequency chars [(12, chars), (1, Gen.vector 256 (Gen.natRange 1 140))]
  return (← Gen.nat 9, ← genWord, ← genWord,
    [rate, ← genSize, ← genSize, ← genSize, ← genSize, ← genSize, ← Gen.nat 63], text)

private def packetOf : Seed → Packet
  | (kind, tag, channel, ns, data) =>
    let c := UInt32.ofNat channel
    let name := String.ofList (data.map Char.ofNat)
    let n (i : Nat) := ns.getD i 0
    let bit (i : Nat) : Bool := (n 6 >>> i) % 2 == 1
    let opt (i : Nat) : Option Nat := if bit i then some (n i) else none
    let control := Packet.control (UInt32.ofNat tag)
    match kind with
    | 0 => .audio c (bytes data)
    | 1 =>
      match Cookie.ofBytes (bytes ((List.range 256).map fun i => i * tag + channel)) with
      | .ok k => control (.auth k)
      | .error _ => control (.auth .zero)
    | 2 => control (.setClientName name)
    | 3 => control (.delete c)
    | 4 => control (.cork c (bit 0))
    | 5 => control (.flush c)
    | 6 => control (.drain c)
    | 7 => control (.latency c)
    | _ => control (.create
        { spec := { rate := n 0, channels := if bit 4 then .mono else .stereo,
                    format := if bit 5 then .u8 else .s16le },
          name, corked := bit 0, syncId := n 5,
          buffer := { target := n 4, capacity := opt 1, prebuffer := opt 2, minRequest := opt 3 } })

/-- A packet encodes exactly when the rules allow it, to the reference bytes, and decodes from
between a prefix and a suffix. -/
private def roundTrip (c : Seed × List Nat × List Nat) : Bool :=
  let (seed, pre, suf) := c
  let p := packetOf seed
  match p.encode lim with
  | .error _ => !sound p
  | .ok b =>
    sound p && b == model p && (Packet.decode lim b).toOption == some p &&
      (Packet.decodeAt lim (bytes pre ++ b ++ bytes suf) pre.length).toOption ==
        some (p, pre.length + b.size)

/-- After a few changed bytes, the model decoder refuses the packet or reads one that encodes
to those same bytes: nothing it ignores can differ. -/
private def canonical (c : Seed × List (Nat × Nat)) : Bool :=
  let (seed, edits) := c
  match (packetOf seed).encode lim with
  | .error _ => true
  | .ok b =>
    -- The three words after the channel are skipped: the offset words of a control frame are free.
    let b := edits.foldl (fun b (i, x) =>
      let i := i % b.size
      if 8 ≤ i && i < 20 then b else b.set! i (UInt8.ofNat x)) b
    match Packet.decode lim b with
    | .error _ => true
    | .ok p => (p.encode lim).toOption == some b

/-- Every check of the suite, with `trials` cases per property. -/
def checks (trials : Nat) : IO Nat := do
  let a ← expect "every request from the protocol document, byte for byte" vectors
  let b ← expect "every packet cut at every length" cuts
  let c ← expect "requests the encoder refuses, at each bound" refusals
  let d ← expect "payloads at and beyond the limits" caps
  let e ← expect "every fixed byte of a creation request, every command number" strict
  let f ← check "packets round-trip between a prefix and a suffix"
    (Gen.pair genSeed (Gen.pair (Gen.listOf 20 (Gen.nat 255)) (Gen.listOf 20 (Gen.nat 255))))
    roundTrip trials
  let g ← check "changed packets are refused or read exactly"
    (Gen.pair genSeed (Gen.listOf 3 (Gen.pair (Gen.nat 400) (Gen.nat 255)))) canonical trials
  return a + b + c + d + e + f + g

/-- Literal requests, cuts, refusals, strictness of the model decoder and two properties of
the request codec. -/
def suite : Suite where
  name := "pulse.request"
  run := checks 400

end Tests.Pulse.Request
