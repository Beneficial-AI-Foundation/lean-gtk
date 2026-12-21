import LeanGtk.Backend.Mac.Event
import LeanGtk.Backend.Mac.Menu

/-! # Opt-in AppKit services (Plan.md §3.4, §3.7, §4.6 H-7, §4.10 B-6/B-9)

Only the serialized worker sends requests. An acknowledgement means the
replacement is installed, or the observer is active with its initial value
queued. An error aborts dispatch. Closing the window must remove both the
menu and observer and discard queued callbacks before the next window.
-/
namespace LeanGtk.Mac.Service

/-- Build the keyboard and menu table together for each published model.
With no menu, the application's configured routing policy is untouched.
Appearance is independent and opt-in. -/
structure Config (σ μ : Type) where
  menu : Option (σ → MenuCommands.Table μ) := none
  title : String → String := id
  appearance : Bool := false

/-- A checked publication retains native metadata beside the transcript.
The bridge consumes typed rows directly, avoiding a second parser in C. -/
structure Publication where
  bytes : ByteArray
  revision : UInt64
  groups : Array Menu.Group

/-- One operation at a time, with no application pointers or messages. -/
inductive Request where
  | menu (publication : Publication)
  | watchAppearance

/-- LGM1 is the exact Menu.Snapshot.publish packet. LGA1 alone registers
for the initial appearance and subsequent changes until window close. -/
def Request.packet : Request → ByteArray
  | .menu publication => publication.bytes
  | .watchAppearance => "LGA1".toUTF8

/-- Native rows use boxed tuples so the shim needs no Lean structure layout. -/
abbrev Rows := Array (String × Array (String × UInt32 × Bool))

/-- Native registration has revision zero. A positive revision atomically
replaces all groups. The shim returns only a success code or an IO error. -/
def send {m : Type → Type} [Monad m] (native : UInt64 → Rows → m Unit)
    (req : Request) : m ByteArray := do
  match req with
  | .watchAppearance => native 0 #[]
  | .menu p =>
    native p.revision (p.groups.map fun g => (g.title,g.items.map fun i =>
      (if i.hint.isEmpty then i.title else i.title ++ "  " ++ i.hint,i.tag,i.enabled)))
  return .empty

/-- Both operations acknowledge success with zero bytes. No untrusted
result is retained or passed to application code. -/
def Request.check (_ : Request) (bytes : ByteArray) : Result Unit := do
  if bytes.size != 0 then throw (.malformed "AppKit service" 0 "unexpected reply payload")

/-- Checked selection or environment change. Neither is a keyboard or
pointer gesture. Ordinary input keeps the original event decoder. -/
inductive Input where
  | event (value : Event)
  | menu (revision : UInt64) (tag : UInt32)
  | appearance (value : Appearance)

/-- Extend the 128-byte little-endian event ABI. Tag 17 has a positive
item tag at offset 4 and nonzero u64 revision at 8. Tag 18 has dark,
increased contrast and reduced motion bits (0,1,2) at 4 and a positive
text multiplier in 64ths at 8. Cap it at 8× before layout. Unused bits
and trailing bytes must be zero, even for stale callbacks. -/
def decode (lim : Limits) (b : ByteArray) : Result Input := do
  if b.size != 128 then throw (.malformed "AppKit" 0 "expected one event")
  lim.check .displayReply b.size
  let (kind,r) ← (Bytes.Reader.ofBytes b "AppKit").u32le
  if kind != 17 && kind != 18 then return .event (← Event.decode lim b)
  let (code,r) ← r.u32le
  let (lo,r) ← r.u32le
  let (hi,r) ← r.u32le
  let (reserved,_) ← r.bytesN 112
  if reserved.data.any (· != 0) then throw (.malformed "AppKit" 16 "reserved service bytes")
  if kind == 17 then
    let revision := lo.toUInt64 ||| (hi.toUInt64 <<< 32)
    if code == 0 || revision == 0 then throw (.malformed "AppKit" 4 "invalid menu address")
    return .menu revision code
  if code > 7 || lo == 0 || lo > 512 || hi != 0 then
    throw (.malformed "AppKit" 4 "invalid appearance")
  return .appearance {
    dark := code &&& 1 != 0,highContrast := code &&& 2 != 0,reduceMotion := code &&& 4 != 0
    textScale := (lo.toNat : Rat) / 64}

end LeanGtk.Mac.Service
