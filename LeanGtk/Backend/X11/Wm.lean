import LeanGtk.Backend.X11.Client
import LeanGtk.Core.Decimal
import LeanGtk.Core.Scale

/-! # X11 window-manager conventions (Plan.md §3.4, §4.10)

[ICCCM §4](https://www.x.org/releases/X11R7.7/doc/xorg-docs/icccm/icccm.html)
and [EWMH §§5–6](https://specifications.freedesktop.org/wm/latest-single/).
All requests go through `Client.State.issue`. No local allocation, release or
destruction is implied by a window-manager message.
-/

namespace LeanGtk.X11.Wm

open Wire Ids

variable {lim : Limits}

/-- Intern these names using the same connection as the target window. -/
def atomNames : List ByteArray :=
  ["WM_PROTOCOLS","WM_DELETE_WINDOW","_NET_WM_PING","_NET_WM_PID"].map String.toUTF8

private structure Protocols where
  protocols : UInt32
  delete : UInt32
  ping : UInt32

private def protocols? (atoms : Atoms.Cache lim) : Option Protocols := do
  let p ← atoms.lookup "WM_PROTOCOLS".toUTF8
  let d ← atoms.lookup "WM_DELETE_WINDOW".toUTF8
  let q ← atoms.lookup "_NET_WM_PING".toUTF8
  guard (p > 68 && d > 68 && q > 68 && p != d && p != q && d != q)
  return ⟨p,d,q⟩

/-- ICCCM minimum and optional maximum client dimensions in device pixels. -/
structure SizeHints where
  minimum : UInt16 × UInt16 := (1,1)
  maximum : Option (UInt16 × UInt16) := none

/-- The host supplies these together. EWMH requires the fully qualified name
of the machine hosting the process whenever the process ID is advertised. -/
structure Process where
  pid : UInt32
  fqdn : String

/-- Client properties installed before mapping a new top-level window. -/
structure Config where
  instanceName : String
  className : String
  hints : SizeHints := {}
  process : Option Process := none

private def words (xs : List UInt32) : ByteArray :=
  xs.foldl (fun bytes x => bytes ++ Fields.w32 x) ByteArray.empty

private def sizeData (h : SizeHints) : Result ByteArray := do
  let (w,k) := h.minimum
  if w == 0 || k == 0 then throw (.invalidArgument "zero minimum window size")
  let (a,b) := h.maximum.getD (0,0)
  if h.maximum.isSome && (a < w || b < k) then
    throw (.invalidArgument "inconsistent window size hints")
  -- PMinSize (bit 4), PMaxSize (bit 5). No position or aspect-ratio hint.
  return words [if h.maximum.isSome then 48 else 16,0,0,0,0,w.toUInt32,k.toUInt32,
    a.toUInt32,b.toUInt32,0,0,0,0,0,0,0,0,0]

private def classString (s : String) : Result ByteArray := do
  if s.isEmpty then throw (.invalidArgument "empty WM_CLASS field")
  let mut b := ByteArray.empty
  for c in s do
    let n := c.toNat
    if n < 32 || (127 ≤ n && n < 160) || n > 255 then
      throw (.invalidArgument "WM_CLASS requires printable Latin-1")
    b := b.push n.toUInt8
  return b.push 0

private def machine (name : String) : Bool :=
  name.utf8ByteSize ≤ 253 && name.contains '.' && (name.splitOn ".").all fun part =>
    !part.isEmpty && part.utf8ByteSize ≤ 63 && !part.startsWith "-" && !part.endsWith "-" &&
      part.toList.all (fun c => c.isAlphanum || c == '-')

/-- Build the property writes. Issue each with `[window]` as authority and
retry any request displaced by a sequence barrier. Title and icon are separate. -/
def properties (atoms : Atoms.Cache lim) (window : Handle) (config : Config) :
    Result (List WindowRequest) := do
  if window.kind != .window then throw (.invalidArgument "expected X11 window")
  let some a := protocols? atoms | throw (.protocol "X11" "missing WM atoms")
  lim.check .paragraphBytes (config.instanceName.utf8ByteSize + config.className.utf8ByteSize + 2)
  let cls := (← classString config.instanceName) ++ (← classString config.className)
  let w := window.id
  let base : List WindowRequest := [
    .changeProperty 0 w a.protocols 4 32 (words [a.delete,a.ping]),
    .changeProperty 0 w 67 31 8 cls,
    .changeProperty 0 w 40 41 32 (← sizeData config.hints)]
  let some process := config.process | return base
  if process.pid == 0 || !machine process.fqdn then
    throw (.invalidArgument "invalid process or client machine")
  let some pid := atoms.lookup "_NET_WM_PID".toUTF8 | throw (.protocol "X11" "missing PID atom")
  if pid ≤ 68 || [a.protocols,a.delete,a.ping].contains pid then
    throw (.protocol "X11" "invalid PID atom")
  return base ++ [.changeProperty 0 w 36 31 8 process.fqdn.toUTF8,
    .changeProperty 0 w pid 6 32 (Fields.w32 process.pid)]

/-- Closing is a request to the application. Issue a pong with the supplied
window handle as authority even though both envelope windows name the root. -/
inductive Action where
  | ignore
  | close (window : Handle) (time : UInt32)
  | pong (window : Handle) (request : WindowRequest)

/-- Recognize a routed, synthetic WM_PROTOCOLS message for a live generation.
The ping reply replaces the envelope window with the selected screen root.
Its data still names the original window and preserves both reserved words. -/
def handle (s : Client.State lim) (message : Client.Message) : Action := Id.run do
  let .window h n e := message | return .ignore
  let .clientMessage w ty (.words kind time id d f) := e.data | return .ignore
  if s.closed || !e.sent || e.code != 33 || e.sequence != some n.toUInt16 ||
      n ≥ s.seq.next || s.ids.window? w n != some h then return .ignore
  let some a := protocols? s.atoms | return .ignore
  if ty != a.protocols then return .ignore
  if kind == a.delete then return .close h time
  if kind != a.ping || id != w then return .ignore
  let root := s.choice.screen.root
  -- SendEvent expects the event type without the synthetic flag. X11 sets it on delivery.
  let event := (ByteArray.mk #[33,32]) ++ Fields.w16 n.toUInt16 ++
    words [root,ty,kind,time,id,d,f]
  return .pong h (.sendEvent false root 0x180000 event)

/-- XResourceManagerString reads screen zero, independently of which screen
owns the application window. GetProperty counts 4-byte words, including room
in the response budget for the fixed reply header. -/
def resourceQuery (s : Client.State lim) : Result WindowRequest := do
  let some screen := s.info.screens[0]? | throw (.protocol "X11" "missing screen zero")
  lim.check .displayReply 32
  let count := min ((lim.displayReply - 32) / 4) 0xffffffff
  return .getProperty false screen.root 23 31 0 count.toUInt32

private def decimal (s : String) : Option Scale := do
  let (whole,fraction) ← match s.splitOn "." with
    | [a] => some (a,"")
    | [a,b] => some (a,b)
    | _ => none
  guard (whole.utf8ByteSize ≤ 4 && fraction.utf8ByteSize ≤ 6 && !whole.isEmpty)
  let digits := whole ++ fraction
  let n ← Decimal.nat? (10 ^ digits.utf8ByteSize) digits
  Scale.ofRat? ((n : Rat) / (96 * 10 ^ fraction.utf8ByteSize))

private def resourceLine (bytes : ByteArray) : Option Scale := do
  let text ← String.fromUTF8? bytes
  let [name,value] := text.splitOn ":" | none
  guard (name.trimAscii == "Xft.dpi".toSlice)
  decimal value.trimAscii.toString

/-- Parse the last valid explicit Xft.dpi binding, using 96 dpi for scale 1.
Read bytes linearly, skipping unrelated non-UTF-8 entries and lines beyond
128 bytes. Limit decimal arithmetic to four integer and six fractional digits.
Missing, incomplete and mistyped RESOURCE_MANAGER replies use the default. -/
def scale (lim : Limits) (reply : ReplyData) : Scale := Id.run do
  let .property 8 31 0 bytes := reply | return .one
  if 32 + bytes.size + pad4 bytes.size > lim.displayReply then return .one
  let mut start := 0
  let mut result := Scale.one
  for i in [:bytes.size + 1] do
    let b := bytes[i]?.getD 0
    if b == 10 || b == 0 then
      if i - start ≤ 128 then
        if let some x := resourceLine (bytes.extract start i) then result := x
      if b == 0 then break
      start := i + 1
  return result

end LeanGtk.X11.Wm
