import LeanGtk.Backend.DBus.Wire.Value

/-! # D-Bus messages (Plan.md §3.7, §4.10 B-1/B-2)

[Message format and header fields](https://dbus.freedesktop.org/doc/dbus-specification.html#message-protocol-messages).
Preserve the wire order of header fields and retain extension fields and
unknown flags without assigning them meaning. Dispatch must ignore unknown
kinds. The transport supplies the actual number of descriptors accompanying
this message, zero on a connection without descriptor passing.
-/

namespace LeanGtk.DBus.Wire

/-- A message with ordered (byte, variant) fields and typed body arguments.
The kind byte identifies calls (1), returns (2), errors (3) and signals (4). -/
structure Message where
  endian : Endian
  kind : UInt8
  flags : UInt8 := 0
  serial : UInt32
  fields : List Value := []
  body : List Value := []

namespace Message

/-- Construct one header field, given its variant type and payload. -/
def field (code : UInt8) (tag : String) (v : Value) : Value :=
  .record [.atom (.byte code),.variant tag v]

private def codeOf : Value → UInt8
  | .record [.atom (.byte k),.variant ..] => k
  | _ => 0

/-- Look up a field payload after validation. Roles and authority of the
sender depend on the connection and are checked separately by the client. -/
def lookup (fields : List Value) (k : UInt8) : Option Value := do
  let .record [_,.variant _ v] ← fields.find? (fun f => codeOf f == k) | none
  return v

private def validField : Value → Bool
  | .record [.atom (.byte k),.variant tag v] =>
    match k,tag,v with
    | 1,"o",.atom (.objectPath s) => validObjectPath s && s != "/org/freedesktop/DBus/Local"
    | 2,"s",.atom (.string s) => validInterface s && s != "org.freedesktop.DBus.Local"
    | 3,"s",.atom (.string s) => validMember s
    | 4,"s",.atom (.string s) => validErrorName s
    | 5,"u",.atom (.uint32 n) => n != 0
    | 6,"s",.atom (.string s) | 7,"s",.atom (.string s) => validBusName s
    | 8,"g",.atom (.signature _) | 9,"u",.atom (.uint32 _) => true
    | _,_,_ => k > 9
  | _ => false

private def unique (fields : List Value) : Bool := Id.run do
  let mut seen : Std.TreeSet UInt8 := ∅
  for f in fields do
    let k := codeOf f
    if seen.contains k then return false
    seen := seen.insert k
  return true

/-- Required fields by message type. Future kinds have no known required fields. -/
def required (kind : UInt8) (fields : List Value) : Bool :=
  let has := fun k => (lookup fields k).isSome
  match kind with
  | 0 => false
  | 1 => has 1 && has 3
  | 2 => has 5
  | 3 => has 4 && has 5
  | 4 => has 1 && has 2 && has 3
  | _ => true

/-- Missing SIGNATURE denotes exactly zero arguments. -/
def signature (fields : List Value) : Result Signature :=
  match lookup fields 8 with
  | none => Signature.ofTypes []
  | some (.atom (.signature s)) => Signature.ofString s
  | _ => .error (.malformed "D-Bus" 16 "invalid SIGNATURE field")

/-- UNIX_FDS defaults to zero. The type is checked by the header validator. -/
def descriptorCount (fields : List Value) : Nat :=
  match lookup fields 9 with
  | some (.atom (.uint32 n)) => n.toNat
  | _ => 0

private def indexOK (fds : Nat) : Atom → Bool
  | .unixFd x => x.toNat < fds
  | _ => true

/-- Check indices even in dictionary keys, variants and extension fields. -/
def indices (fds : Nat) (v : Value) : Bool :=
  match v with
  | .atom a => indexOK fds a
  | .array xs | .record xs => xs.all (indices fds)
  | .dict xs => xs.all (fun x => indexOK fds x.1 && indices fds x.2)
  | .variant _ x => indices fds x
termination_by sizeOf v
decreasing_by
  all_goals simp <;> try omega
  all_goals
    rename_i h
    have hh := List.sizeOf_lt_of_mem h
    first | omega | (cases x; simp at *; omega)

/-- Header and descriptor invariants common to both directions.
Run only after the value codec has checked nesting and node budgets. -/
def valid (m : Message) (fds : Nat) : Bool :=
  m.kind != 0 && m.serial != 0 && unique m.fields && m.fields.all validField &&
  required m.kind m.fields && descriptorCount m.fields == fds &&
  m.fields.all (indices fds) && m.body.all (indices fds)

private def bad := Error.malformed "D-Bus" 16 "invalid header fields or descriptor references"

/-- Interpret a framed payload using its checked SIGNATURE. -/
def unpack (lim : Limits) (fds : Nat) (f : Frame) : Result Message := do
  let fields ← Value.decodeFields lim f.endian f.fields
  let sig ← signature fields
  let body ← Value.decode lim f.endian sig f.body
  let m : Message := ⟨f.endian,f.kind,f.flags,f.serial,fields,body⟩
  if m.valid fds then return m else throw bad

/-- Marshal the typed payloads in message byte order. -/
def pack (lim : Limits) (fds : Nat) (m : Message) : Result Frame := do
  let fields ← Value.encodeFields lim m.endian m.fields
  let sig ← signature m.fields
  let body ← Value.encode lim m.endian sig m.body
  if m.valid fds then return ⟨m.endian,m.kind,m.flags,m.serial,fields,body⟩
  else throw bad

/-- Emit a complete message. Supply the number of descriptors sent with it. -/
def encode (lim : Limits) (m : Message) (fds : Nat := 0) : Result ByteArray := do
  Frame.encode lim (← m.pack lim fds)

/-- Decode exactly one complete message, rejecting a suffix. -/
def decode (lim : Limits) (b : ByteArray) (fds : Nat := 0) : Result Message := do
  unpack lim fds (← Frame.decode lim b)

/-- Absolute minimum buffer size, or a checked message and the next offset. -/
inductive Scan where
  | need (endOffset : Nat)
  | done (message : Message) (next : Nat)

/-- Parse one message in a stream. Descriptor count applies to this frame only. -/
def scan (lim : Limits) (b : ByteArray) (start : Nat := 0) (fds : Nat := 0) : Result Scan := do
  match ← Frame.scan lim b start with
  | .need n => return .need n
  | .done f next => return .done (← unpack lim fds f) next

/-- The controls, ordered fields and exact body all originate from the same
frame. Both sections satisfy their byte, depth and node limits. -/
def Represents (lim : Limits) (fds : Nat) (f : Frame) (m : Message) : Prop :=
  m.valid fds = true ∧ required m.kind m.fields = true ∧ descriptorCount m.fields = fds ∧
  m.fields.all (indices fds) = true ∧ m.body.all (indices fds) = true ∧
  f.endian = m.endian ∧ f.kind = m.kind ∧ f.serial = m.serial ∧ f.flags = m.flags ∧
  Value.decodeFields lim f.endian f.fields = .ok m.fields ∧
  Value.Consumed lim f.endian none f.fields m.fields ∧
  ∃ sig, signature m.fields = .ok sig ∧ Value.decode lim f.endian sig f.body = .ok m.body ∧
    Value.Consumed lim f.endian (some sig) f.body m.body

/-- A valid message is obtained only from the two exact decoders. -/
theorem unpack_ok {lim : Limits} {fds : Nat} {f : Frame} {m : Message}
    (ok : unpack lim fds f = .ok m) : Represents lim fds f m := by
  simp only [unpack,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i fields hf
  split at ok <;> try contradiction
  rename_i sig hs
  split at ok <;> try contradiction
  rename_i body hb
  split at ok <;> try contradiction
  next hv =>
    cases ok
    have parts := hv
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at parts
    exact ⟨hv,parts.1.1.1.2,parts.1.1.2,parts.1.2,parts.2,rfl,rfl,rfl,rfl,hf,
      Value.consumed hf,sig,hs,hb,Value.consumed hb⟩

/-- Composition of the checked value round trips, with the signature
derived from the recovered fields. -/
theorem unpack_pack {lim : Limits} {fds : Nat} {f : Frame} {m : Message}
    (ok : m.pack lim fds = .ok f) : unpack lim fds f = .ok m := by
  simp only [pack,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i fields hf
  split at ok <;> try contradiction
  rename_i sig hs
  split at ok <;> try contradiction
  rename_i body hb
  split at ok <;> try contradiction
  next hv =>
    cases ok
    simp only [unpack,bind,Except.bind,pure,Except.pure,Value.fields_roundtrip hf,hs,
      Value.decode_encode hb,hv,ite_true]

/-- Stream progress includes exact correspondence with the checked raw frame. -/
def Progress (lim : Limits) (fds : Nat) (b : ByteArray) (start : Nat) : Scan → Prop
  | .need n => Frame.Progress lim b start (.need n)
  | .done m next => ∃ f, Frame.Progress lim b start (.done f next) ∧ Represents lim fds f m

/-- Stream success either demands strictly more data or consumes a bounded frame. -/
theorem scan_progress {lim : Limits} {fds start : Nat} {b : ByteArray} {s : Scan}
    (ok : scan lim b start fds = .ok s) : Progress lim fds b start s := by
  simp only [scan,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i raw hr
  cases raw with
  | need => cases ok; exact Frame.scan_progress hr
  | done f next =>
    dsimp only at ok
    split at ok <;> try contradiction
    next m hm =>
      cases ok
      exact ⟨f,Frame.scan_progress hr,unpack_ok hm⟩

/-- Strict decoding exhausts the input. -/
theorem decode_ok {lim : Limits} {fds : Nat} {b : ByteArray} {m : Message}
    (ok : decode lim b fds = .ok m) : Progress lim fds b 0 (.done m b.size) := by
  simp only [decode,bind,Except.bind] at ok
  split at ok <;> try contradiction
  next f hf => exact ⟨f,Frame.decode_ok hf,unpack_ok ok⟩

/-- Exact frame and typed readback for every successful encoding. -/
theorem encoded {lim : Limits} {fds : Nat} {b : ByteArray} {m : Message}
    (ok : encode lim m fds = .ok b) :
    (∃ f, Frame.encode lim f = .ok b ∧ Represents lim fds f m) ∧
    (∀ tail, scan lim (b ++ tail) 0 fds = .ok (.done m b.size)) ∧ decode lim b fds = .ok m := by
  simp only [encode,bind,Except.bind] at ok
  split at ok <;> try contradiction
  next f hf =>
    have round := unpack_pack hf
    refine ⟨⟨f,ok,unpack_ok round⟩,fun tail => ?_,?_⟩
    · simp only [scan,bind,Except.bind,pure,Except.pure,Frame.scan_encode ok,round]
    · simp only [decode,bind,Except.bind,Frame.decode_encode ok,round]

end Message
end LeanGtk.DBus.Wire
