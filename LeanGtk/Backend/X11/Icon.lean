import LeanGtk.Backend.X11.Client
import LeanGtk.Graphics.Image

/-! # Window title and icon properties (Plan.md §3.4, §4.10 B-2/B-4, §4.11 C-5)

[Extended Window Manager Hints](https://specifications.freedesktop.org/wm/latest/ar01s05.html)
specify UTF-8 window titles and ARGB icon words. The core WM_NAME fallback
uses the predefined STRING atom. Submit the resulting requests in order with
`client.issue (.window op) [window]`. Retain the unsubmitted suffix at barriers.
-/

namespace LeanGtk.X11.Icon

open Bytes Wire
open Ids (Handle)

variable {lim : Limits}

/-- Intern these atoms with the window manager protocol atoms at startup. -/
def atomNames : List ByteArray :=
  ["_NET_WM_NAME".toUTF8,"UTF8_STRING".toUTF8,"_NET_WM_ICON".toUTF8]

private def atom (atoms : Atoms.Cache lim) (name : String) : Result UInt32 := do
  let some id := atoms.lookup name.toUTF8 | throw (.notFound name)
  if id == 0 then throw (.protocol "X11" "invalid property atom")
  return id

private def checkWindow (window : Handle) : Result Unit := do
  if window.kind != .window then throw (.invalidArgument "X11 property target is not a window")

-- Use one replacement per unrepresentable scalar. Embedded NUL would make
-- legacy and Unicode readers disagree about the displayed title.
private def legacy (name : String) : Result ByteArray := do
  let mut bytes := ByteArray.emptyWithCapacity name.utf8ByteSize
  for c in name do
    if c.toNat == 0 then throw (.invalidArgument "NUL in window title")
    bytes := bytes.push (if c.toNat ≤ 255 then c.toNat.toUInt8 else 63)
  return bytes

/-- Replace both WM_NAME (STRING) and _NET_WM_NAME (UTF8_STRING). Empty
titles are valid replacements. Both strings omit the trailing terminator. -/
def title (atoms : Atoms.Cache lim) (window : Handle) (name : String) :
    Result (List WindowRequest) := do
  checkWindow window
  lim.check .paragraphBytes name.utf8ByteSize
  lim.check .displayReply (24 + name.utf8ByteSize + pad4 name.utf8ByteSize)
  let property ← atom atoms "_NET_WM_NAME"
  let utf8 ← atom atoms "UTF8_STRING"
  let fallback ← legacy name
  return [.changeProperty 0 window.id 39 31 8 fallback,
    .changeProperty 0 window.id property utf8 8 name.toUTF8]

@[noinline] private def card32Limit : Nat := 2^32

private def size (lim : Limits) (images : Array Image) : Result Nat := do
  lim.check .eventQueue images.size
  let mut bytes := 0
  for img in images do
    if img.w == 0 || img.h == 0 || img.w ≥ card32Limit || img.h ≥ card32Limit then
      throw (.invalidArgument "invalid X11 icon dimensions")
    lim.check .imageSide img.w
    lim.check .imageSide img.h
    bytes := bytes + 8 + 4*img.w*img.h
    lim.check .displayReply bytes
  return bytes

/-- Encode all sizes in one property, in caller order. Each starts with
width and height. Unpremultiply once and write the straight ARGB word in
little-endian order as blue, green, red and alpha. -/
def encode (lim : Limits) (images : Array Image) : Result ByteArray := do
  let bytes ← size lim images
  let mut w := Writer.empty bytes
  for img in images do
    w := (w.u32le img.w.toUInt32).u32le img.h.toUInt32
    for y in [:img.h] do
      for x in [:img.w] do
        let c := (img.get x y).toStraight
        w := (((w.u8 c.b).u8 c.g).u8 c.r).u8 c.a
  return w.bytes

/-- Space after the ChangeProperty fields, in whole CARD32s. BIG-REQUESTS
adds one length word and is available only when negotiated. -/
def payloadWords (lim : Limits) (caps : Request.Caps) : Nat :=
  let available := lim.displayReply / 4
  max (min available caps.standard.toNat - 6) (min available caps.extended - 7)

/-- Replace the first icon chunk and append the remaining whole words. A
zero-length list removes the property. The client validates each target
generation on submission, including after a sync barrier. -/
def properties (atoms : Atoms.Cache lim) (window : Handle) (caps : Request.Caps)
    (images : Array Image) : Result (List WindowRequest) := do
  checkWindow window
  let id ← atom atoms "_NET_WM_ICON"
  if images.isEmpty then return [.deleteProperty window.id id]
  let chunk := 4 * payloadWords lim caps
  if chunk == 0 then throw (.invalidArgument "X11 property request has no payload capacity")
  let data ← encode lim images
  let count := (data.size + chunk - 1) / chunk
  lim.check .eventQueue count
  let mut rev := []
  for i in [:count] do
    let part := data.extract (i*chunk) ((i+1)*chunk)
    rev := WindowRequest.changeProperty (if i == 0 then 0 else 2) window.id id 6 32 part :: rev
  return rev.reverse

end LeanGtk.X11.Icon
