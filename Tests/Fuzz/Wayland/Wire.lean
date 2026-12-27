import LeanGtk.Backend.Wayland.Wire.Arguments
import Tests.Fuzz.Common

/-!
# Wayland messages against a second reader (Plan.md §3.4, §4.10 B-1, B-2, §9)

One part of `lake exe fuzz wayland`. A case is a stream of messages in one byte order, each with
the schema that the client would look up for it and with the number of descriptors that wait in
the queue. The schemas are some of the real protocol and random ones. The generator writes the
messages with its own encoder and then damages sizes, senders, opcodes, lengths of strings and
arrays, terminators, null identifiers and single bytes.

`judge` reads the same bytes on plain offsets, as the
[wire format](https://wayland.freedesktop.org/docs/book/Protocol.html#wire-format) describes them.
`Arguments.scan` must agree with it on every message: the same arguments and the same position
after it, the same demand for bytes or descriptors, or a refusal of the same kind. Besides:

* an accepted message encodes to the bytes it was read from, apart from the padding, which the
  protocol leaves open on input and the library must write as zeros;
* no beginning of an accepted message is accepted, and `Frame.scan` cuts out the same bytes;
* the exact decoder accepts the message with exactly its number of descriptors only.
-/

namespace Tests.Fuzz.Wayland.Wire
open LeanGtk Tests.Kit Tests.Fuzz.Common
open LeanGtk.Wayland.Wire (ArgType Arg Schema Arguments.scan Arguments.encode Arguments.decode
  Frame.scan)

/-- Low bounds, so that messages reach them. -/
def limits : Limits := { Limits.default with displayReply := 1024, nodes := 24 }

/-- The byte order as the library names it. -/
def endian (big : Bool) : LeanGtk.Wayland.Wire.Endian := if big then .big else .little

/-! ## A second reading -/

private abbrev Read := Except Refusal

/-- The number in the four bytes at `i`. It is `number` for this size, without a list. -/
def four (big : Bool) (b : ByteArray) (i : Nat) : Nat :=
  let (w, x, y, z) := (byte b i, byte b (i + 1), byte b (i + 2), byte b (i + 3))
  if big then ((w * 256 + x) * 256 + y) * 256 + z else ((z * 256 + y) * 256 + x) * 256 + w

example (big : Bool) (b : ByteArray) (i : Nat) : four big b i = number big b i 4 := by
  cases big <;> simp [four, number, List.range_succ]

/-- A string at `p` and the offset after its padding. Length 0 is the null string. -/
private def text (big : Bool) (b : ByteArray) (p stop : Nat) : Read (Option String × Nat) := do
  if p + 4 > stop then throw .bad
  let n := four big b p
  if n == 0 then return (none, p + 4)
  let last := p + 4 + n - 1
  if last ≥ stop || byte b last != 0 then throw .bad
  let s := b.extract (p + 4) last
  if s.data.contains 0 then throw .bad
  let some s := String.fromUTF8? s | throw .bad
  return (some s, last + 1 + gap n 4)

/-- One argument at `p`, with `slot` descriptors before it, and the offset after it. -/
private def argument (big : Bool) (b : ByteArray) (t : ArgType) (slot p stop : Nat) :
    Read (Arg × Nat) := do
  let word (p : Nat) : Read Nat := if p + 4 > stop then throw .bad else pure (four big b p)
  let name (p : Nat) : Read Nat := do
    let n ← word p
    if n == 0 then throw .bad else return n
  match t with
  | .fd => return (.fd slot, p)
  | .int => return (.int (UInt32.ofNat (← word p)).toInt32, p + 4)
  | .fixed => return (.fixed (UInt32.ofNat (← word p)).toInt32, p + 4)
  | .uint => return (.uint (UInt32.ofNat (← word p)), p + 4)
  | .object true => return (.object (UInt32.ofNat (← word p)), p + 4)
  | .object false => return (.object (UInt32.ofNat (← name p)), p + 4)
  | .newId => return (.newId (UInt32.ofNat (← name p)), p + 4)
  | .string nullable =>
    let (s, q) ← text big b p stop
    if s.isNone && !nullable then throw .bad
    return (.string s, q)
  | .array =>
    let n ← word p
    if p + 4 + n > stop then throw .bad
    return (.array (b.extract (p + 4) (p + 4 + n)), p + 4 + n + gap n 4)
  | .dynamicId =>
    let (some s, q) ← text big b p stop | throw .bad
    if s == "" then throw .bad
    return (.dynamicId s (UInt32.ofNat (← name q)) (UInt32.ofNat (← name (q + 4))), q + 8)

/-- What the bytes from an offset on should give. -/
inductive Verdict where
  /-- More bytes, at least up to this offset. -/
  | need (stop : Nat)
  /-- A good message that waits for this number of descriptors. -/
  | waits (count : Nat)
  /-- A message, and the offset after it. -/
  | message (args : List Arg) (next : Nat)
  /-- A refusal. -/
  | refused (why : Refusal)

/-- The sender, the opcode and the size in the eight bytes at `start`. -/
def head (big : Bool) (b : ByteArray) (start : Nat) : Nat × Nat × Nat :=
  let control := four big b (start + 4)
  (four big b start, control % 65536, control / 65536)

/-- The arguments of these types in `[start, stop)`, and nothing else. -/
def arguments (big : Bool) (b : ByteArray) (types : List ArgType) (start stop : Nat) :
    Except Refusal (List Arg) := do
  let mut p := start
  let mut slot := 0
  let mut out := #[]
  for t in types do
    let (x, q) ← argument big b t slot p stop
    p := q
    out := out.push x
    if t == .fd then slot := slot + 1
  if p != stop then throw .bad
  return out.toList

/-- What the bytes from `start` on should give for this schema, with `fds` descriptors. -/
def judge (lim : Limits) (big : Bool) (s : Schema) (b : ByteArray) (start fds : Nat) :
    Verdict := Id.run do
  if b.size < start + 8 then return .need (start + 8)
  let (sender, opcode, size) := head big b start
  if sender == 0 || size < 8 || size % 4 != 0 then return .refused .bad
  if size > lim.displayReply then return .refused (.limit .displayReply)
  if b.size < start + size then return .need (start + size)
  if s.types.length > lim.nodes then return .refused (.limit .nodes)
  if sender != s.objectId.toNat || opcode != s.opcode.toNat then return .refused .bad
  match arguments big b s.types (start + 8) (start + size) with
  | .error why => return .refused why
  | .ok args =>
    let slots := s.types.countP (· == .fd)
    return if fds < slots then .waits slots else .message args (start + size)

/-! ## Writing -/

/-- The bytes of one argument, with `pad` in the bytes that the protocol leaves open. -/
private def write (big : Bool) (pad : Nat) : Arg → ByteArray
  | .fd _ => ByteArray.empty
  | .int x | .fixed x => put big 4 x.toUInt32.toNat
  | .uint x | .newId x | .object x => put big 4 x.toNat
  | .string none => put big 4 0
  | .string (some s) => chars s
  | .array b => put big 4 b.size ++ b ++ fill (gap b.size 4) pad
  | .dynamicId s v id => chars s ++ put big 4 v.toNat ++ put big 4 id.toNat
where
  chars (s : String) : ByteArray :=
    let n := s.utf8ByteSize + 1
    put big 4 n ++ s.toUTF8 ++ bytesOf [0] ++ fill (gap n 4) pad

/-- The bytes of a message from its parts. `off` is added to the size in the header. -/
def packet (big : Bool) (sender opcode : Nat) (body : ByteArray) (off : Nat := 0) : ByteArray :=
  put big 4 sender ++ put big 4 ((8 + body.size + off) % 65536 * 65536 + opcode % 65536) ++ body

/-- The bytes of these arguments. -/
def bodyOf (big : Bool) (args : List Arg) (pad : Nat := 0) : ByteArray :=
  args.foldl (fun b x => b ++ write big pad x) ByteArray.empty

/-! ## Cases -/

/-- One message before it becomes bytes, and what is wrong with it. -/
structure Draft where
  /-- What the reader expects. -/
  schema : Schema
  /-- What the message contains. -/
  args : List Arg
  /-- Descriptors in the queue. -/
  fds : Nat := 0
  /-- Another sender. -/
  sender : Option Nat := none
  /-- Another opcode. -/
  opcode : Option Nat := none
  /-- The padding bytes. -/
  pad : Nat := 0
  /-- Added to the size in the header, modulo 2¹⁶. -/
  off : Nat := 0
  /-- Bytes after the last argument. -/
  extra : ByteArray := ByteArray.empty
  /-- Changed bytes of the arguments. -/
  edits : List (Nat × Nat) := []

private def Draft.bytes (big : Bool) (d : Draft) : ByteArray :=
  packet big (d.sender.getD d.schema.objectId.toNat) (d.opcode.getD d.schema.opcode.toNat)
    (edit (bodyOf big d.args d.pad) d.edits ++ d.extra) d.off

/-- One stream. -/
structure Case where
  /-- The byte order. -/
  big : Bool := false
  /-- The messages. -/
  drafts : List Draft := []
  /-- Changed bytes. -/
  edits : List (Nat × Nat) := []
  /-- Only so many bytes arrive. -/
  cut : Option Nat := none

/-- The bytes of the stream. -/
def Case.bytes (c : Case) : ByteArray :=
  let b := edit (c.drafts.foldl (fun b d => b ++ d.bytes c.big) ByteArray.empty) c.edits
  b.extract 0 (c.cut.getD b.size)

/-! ## Checking -/

/-- How many streams and messages ended how. -/
structure Stats where
  /-- Checked streams. -/
  cases : Nat := 0
  /-- Streams in which every message was good. -/
  clean : Nat := 0
  /-- Accepted messages. -/
  messages : Nat := 0
  /-- Accepted messages with padding that is not zero. -/
  padded : Nat := 0
  /-- Good messages that waited for a descriptor. -/
  waits : Nat := 0
  /-- Malformed messages. -/
  bad : Nat := 0
  /-- Messages that are too long. -/
  long : Nat := 0
  /-- Messages with too many arguments. -/
  nodes : Nat := 0
  /-- Streams that end inside a message. -/
  short : Nat := 0
  /-- The longest accepted message. -/
  maxMessage : Nat := 0
  deriving Repr

/-- Every outcome was reached. -/
def Stats.covered (s : Stats) (count : Nat) : Bool :=
  s.cases == count && (count < 5000 ||
    (4 * s.clean ≥ count && s.messages ≥ count && s.maxMessage == limits.displayReply &&
      [s.padded, s.waits, s.bad, s.long, s.nodes, s.short].all (0 < ·)))

private def Verdict.show : Verdict → String
  | .need n => s!"a demand for {n} bytes"
  | .waits n => s!"a demand for {n} descriptors"
  | .message args n => s!"{args.length} arguments up to {n}"
  | .refused why => s!"a refusal ({repr why})"

private def say : Result LeanGtk.Wayland.Wire.Arguments.Scan → String
  | .ok (.needBytes n) => s!"a demand for {n} bytes"
  | .ok (.needFDs n) => s!"a demand for {n} descriptors"
  | .ok (.done args n used) => s!"{args.length} arguments up to {n} with {used} descriptors"
  | .error e => s!"the error '{e}'"

private def agrees (lim : Limits) (slots size : Nat) :
    Verdict → Result LeanGtk.Wayland.Wire.Arguments.Scan → Bool
  | .need n, .ok (.needBytes k) => n == k
  | .waits n, .ok (.needFDs k) => n == k
  | .message args n, .ok (.done xs k used) => args == xs && n == k && used == slots
  | .refused why, .error e => refusal e == why && sound size e && match e with
    | .limitExceeded kind _ bound => bound == lim.get kind
    | _ => true
  | _, _ => false

/-- Reads the messages one after the other, each with its schema and its number of descriptors, up
to the first that is not accepted. -/
def checkStream (big : Bool) (readers : List (Schema × Nat)) (b : ByteArray) (stats : Stats) :
    Except String Stats := do
  let e := endian big
  let mut stats := { stats with cases := stats.cases + 1 }
  let mut p := 0
  for (s, fds) in readers do
    let slots := s.types.countP (· == .fd)
    let scan (b : ByteArray) (fds : Nat) := Arguments.scan limits e s b p fds
    let mut v := judge limits big s b p fds
    let r := scan b fds
    unless agrees limits slots b.size v r do throw s!"at {p}: expected {v.show}, but got {say r}"
    if v matches .waits _ then
      stats := { stats with waits := stats.waits + 1 }
      v := judge limits big s b p slots
      let r := scan b slots
      unless (v matches .message ..) && agrees limits slots b.size v r do
        throw s!"at {p}: expected {v.show} with all descriptors, but got {say r}"
    match v with
    | .message args next =>
      let own := b.extract p next
      let clean := packet big s.objectId.toNat s.opcode.toNat (bodyOf big args)
      unless clean.size == own.size do throw s!"at {p}: these arguments have another size"
      match Arguments.encode limits e s args with
      | .error e => throw s!"at {p}: not encoded again: '{e}'"
      | .ok again => unless again == clean do throw s!"at {p}: encoded as {hex again}"
      match Frame.scan limits e b p with
      | .ok (.done f k) =>
        unless k == next && f.objectId == s.objectId && f.opcode == s.opcode &&
            f.body == own.extract 8 own.size do throw s!"at {p}: another frame"
      | _ => throw s!"at {p}: no frame"
      unless (Arguments.decode limits e s own slots).toOption == some args do
        throw s!"at {p}: another message when alone"
      if (Arguments.decode limits e s own (slots + 1)).isOk then
        throw s!"at {p}: accepted with too many descriptors"
      for n in [0, 4, 7, 8, own.size / 2, own.size - 1] do
        if n ≥ own.size then continue
        let part := b.extract 0 (p + n)
        let r := scan part slots
        unless (r matches .ok (.needBytes _)) &&
            agrees limits slots part.size (judge limits big s part p slots) r do
          throw s!"at {p}: {say r} after {n} of {own.size} bytes"
        if (Arguments.decode limits e s (own.extract 0 n) slots).isOk then
          throw s!"at {p}: decoded from {n} of {own.size} bytes"
      stats := { stats with
        messages := stats.messages + 1
        padded := stats.padded + (if own == clean then 0 else 1)
        maxMessage := max stats.maxMessage own.size }
      p := next
    | .need _ => return { stats with short := stats.short + 1 }
    | .waits _ => throw "unreachable"
    | .refused (.limit .nodes) => return { stats with nodes := stats.nodes + 1 }
    | .refused (.limit _) => return { stats with long := stats.long + 1 }
    | .refused _ => return { stats with bad := stats.bad + 1 }
  return { stats with clean := stats.clean + 1 }

/-- What the client expects of every message: the schema, and the descriptors in the queue. -/
def Case.readers (c : Case) : List (Schema × Nat) := c.drafts.map fun d => (d.schema, d.fds)

/-- Checks one stream. -/
def Case.check (c : Case) (stats : Stats) : Except String Stats :=
  checkStream c.big c.readers c.bytes stats

/-! ## Generating -/

private def someWord : Gen Nat :=
  Gen.oneOf (Gen.nat 9) [pick 1 [0x7fffffff, 0x80000000, 0xffffffff, 0xff000000],
    return (← Gen.uint64).toUInt32.toNat]

private def someName : Gen Nat := return max 1 (← someWord)

/-- Texts of all lengths modulo four, with letters of one to four bytes. -/
private def someText : Gen String :=
  pick "" ["a", "ab", "abc", "abcd", "wl_seat", "xdg_wm_base", "ä", "€", "😀", "Grüße 😀"]

private def someType : Gen ArgType :=
  pick .uint [.int, .fixed, .array, .fd, .newId, .dynamicId, .object true, .object false,
    .string true, .string false]

/-- A value of this type. Descriptors are numbered afterwards. -/
private def someArg : ArgType → Gen Arg
  | .int => return .int (UInt32.ofNat (← someWord)).toInt32
  | .fixed => return .fixed (UInt32.ofNat (← someWord)).toInt32
  | .uint => return .uint (UInt32.ofNat (← someWord))
  | .array => return .array (← noise (← Gen.nat 9))
  | .fd => return .fd 0
  | .newId => return .newId (UInt32.ofNat (← someName))
  | .object nullable => return .object (UInt32.ofNat (← if nullable then someWord else someName))
  | .string nullable => do
    if nullable && (← oneIn 3) then return .string none
    return .string (some (← someText))
  | .dynamicId => do
    let s ← someText
    return .dynamicId (if s == "" then "wl_shm" else s) (UInt32.ofNat (← someName))
      (UInt32.ofNat (← someName))

private def numbered (args : List Arg) : List Arg :=
  (args.foldl (fun (out, n) x => match x with
    | .fd _ => (out.push (.fd n), n + 1)
    | x => (out.push x, n)) ((#[] : Array Arg), 0)).1.toList

/-- Argument types of real messages, and random ones. -/
private def someTypes : Gen (List ArgType) := do
  if ← Gen.bool then Gen.vector (← Gen.nat 6) someType else
  pick [.uint, .string false, .uint]
    [[], [.uint], [.object true, .uint, .string false], [.uint, .fd, .uint],
      [.uint, .object false, .array], [.uint, .object false, .fixed, .fixed], [.int, .int, .array],
      [.uint, .dynamicId], [.newId, .fd, .int], [.object false], [.uint, .uint, .uint, .uint]]

/-- A message near the bound of its size, or near the number of its arguments. -/
private def extreme : Gen (List ArgType × List Arg) := do
  if ← Gen.bool then
    let n ← Gen.natRange 22 27
    return (List.replicate n .uint, ← Gen.vector n (someArg .uint))
  -- 1024 bytes are 8 of the header, 4 of the length and 1012 with the terminator.
  let n ← Gen.natRange 1004 1014
  return ([.string false], [.string (some (String.ofList (List.replicate n 'x')))])

private def someDraft : Gen Draft := do
  let (types, args) ← if ← oneIn 12 then extreme else do
    let ts ← someTypes
    let mut out := #[]
    for t in ts do out := out.push (← someArg t)
    pure (ts, numbered out.toList)
  let slots := types.countP (· == .fd)
  let fds ← if ← oneIn 3 then Gen.nat (slots + 2) else pure slots
  return { schema := ⟨UInt32.ofNat (← someName), UInt16.ofNat (← pick 0 [1, 2, 9, 65535]), types⟩
           args, fds, pad := ← pick 0 [0, 1, 255] }

/-- One thing wrong with a message. -/
private def damage (d : Draft) : Gen Draft := do
  match ← Gen.nat 10 with
  | 0 => return { d with off := ← pick 4 [1, 2, 3, 65535, 65532, 65528, 0x3f0, 0x400, 0x8000] }
  | 1 => return { d with sender := some (← pick 0 [1, 0xff000000]) }
  | 2 => return { d with opcode := some (← Gen.nat 3) }
  | 3 => return { d with extra := ← noise (4 * (← Gen.natRange 1 2)) }
  | 4 => return { d with extra := ← noise (← Gen.natRange 1 3) }
  | 5 =>
    -- The reader expects one argument more, less, or of another type.
    let ts := d.schema.types
    let i ← Gen.nat ts.length
    let t ← someType
    let ts ← pick (ts.take i ++ [t] ++ ts.drop i) [ts.eraseIdx i, ts.set i t]
    return { d with schema := { d.schema with types := ts } }
  | 6 =>
    -- Text with a zero inside, or without its last byte.
    let s ← pick "a\x00b" ["ab\x00", "\x00"]
    return { d with args := d.args ++ [.string (some s)]
                    schema := { d.schema with types := d.schema.types ++ [.string true] } }
  | 7 =>
    -- Half a letter, or a terminator that is none.
    let i ← Gen.natRange 4 6
    let x ← pick 0xe4 [0xc0, 0xff, 1]
    return { d with args := .string (some "äb") :: d.args, edits := [(i, x)]
                    schema := { d.schema with types := .string true :: d.schema.types } }
  | 8 =>
    -- A null identifier or version where the protocol has none.
    let (types, args) ← pick ([.object false], [.object 0]) [([.newId], [.newId 0]),
      ([.dynamicId], [.dynamicId "wl_seat" 0 5]), ([.dynamicId], [.dynamicId "wl_seat" 5 0]),
      ([.dynamicId], [.dynamicId "" 1 5]), ([.string false], [.string none])]
    return { d with args := args ++ d.args, schema := { d.schema with types := types ++ d.schema.types } }
  | _ => return { d with edits := ← someEdits 60 }

/-- A random stream. -/
def gen : Gen Case := do
  let big ← Gen.bool
  let mut drafts ← Gen.vector (← Gen.natRange 1 4) someDraft
  if ← oneIn 2 then drafts := drafts ++ [← damage (← someDraft)]
  let c : Case := { big, drafts }
  let size := c.bytes.size
  match ← Gen.nat 15 with
  | 0 => return { c with cut := some (← Gen.nat size) }
  | 1 => return { c with edits := ← someEdits size }
  | _ => return c

private def Draft.shrink (d : Draft) : List Draft :=
  (if d.off != 0 then [{ d with off := 0 }] else []) ++
    (if d.pad != 0 then [{ d with pad := 0 }] else []) ++
    (if d.fds != 0 then [{ d with fds := d.fds - 1 }] else []) ++
    (if d.sender.isSome then [{ d with sender := none }] else []) ++
    (if d.opcode.isSome then [{ d with opcode := none }] else []) ++
    (List.range d.args.length).map (fun i => { d with
      args := numbered (d.args.eraseIdx i)
      schema := { d.schema with types := d.schema.types.eraseIdx i } }) ++
    (shrinkBytes d.extra).map ({ d with extra := · }) ++
    (shrinkList (fun _ => []) d.edits).map ({ d with edits := · })

/-- Simpler cases: with fewer messages, arguments and less damage. -/
def Case.shrink (c : Case) : List Case :=
  (if c.cut.isSome then [{ c with cut := none }] else []) ++
    (if c.big then [{ c with big := false }] else []) ++
    (shrinkList Shrink.shrink c.edits).map ({ c with edits := · }) ++
    (shrinkList Draft.shrink c.drafts).map ({ c with drafts := · })

end Tests.Fuzz.Wayland.Wire
