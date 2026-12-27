import LeanGtk.Backend.DBus.Session
import LeanGtk.Core.Decimal

/-! # OpenURI portal payloads (Plan.md §4.9, §4.10, C-1)

[OpenURI](https://flatpak.github.io/xdg-desktop-portal/docs/doc-org.freedesktop.portal.OpenURI.html)
and [Request](https://flatpak.github.io/xdg-desktop-portal/docs/doc-org.freedesktop.portal.Request.html).
These values carry no execution authority. The host must still check genuine
user activation at execution, resolve org.freedesktop.portal.Desktop and
supply a fresh unpredictable handle token per request. Subscribe before
sending, buffer any early Response until the handle is confirmed, and
retire the subscription after completion or failure.
-/

namespace LeanGtk.Portal.OpenUri
open DBus DBus.Wire

private def hex (c : Char) : Bool := c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f')

private def ipv6 (host : String) : Bool := Id.run do
  let groups := fun (s : String) => if s.isEmpty then [] else s.splitOn ":"
  let parts := match host.splitOn "::" with
    | [s] => if (groups s).length == 8 then some (groups s) else none
    | [l,r] =>
      let both := groups l ++ groups r
      if both.length < 8 then some both else none
    | _ => none
  let some parts := parts | return false
  return parts.all fun x => !x.isEmpty && x.utf8ByteSize ≤ 4 && x.toList.all hex

private def dns (host : String) : Bool := Id.run do
  let labels := host.splitOn "."
  if labels.all (fun x => x.toList.all Char.isDigit) then
    return labels.length == 4 && labels.all fun x =>
      x.utf8ByteSize ≤ 3 && (x == "0" || !x.startsWith "0") && (Decimal.nat? 255 x).isSome
  return labels.all fun x => !x.isEmpty && x.utf8ByteSize ≤ 63 &&
    !x.startsWith "-" && !x.endsWith "-" && x.toList.all (fun c => c.isAlphanum || c == '-')

private def port (s : String) : Bool :=
  s.utf8ByteSize ≤ 5 && (Decimal.nat? 65535 s).any (0 < ·)

private def authority (s : String) : Bool := Id.run do
  if s.utf8ByteSize > 259 then return false
  if s.startsWith "[" then
    let [host,tail] := (s.drop 1).toString.splitOn "]" | return false
    return ipv6 host && (tail.isEmpty || (tail.startsWith ":" && port (tail.drop 1).toString))
  match s.splitOn ":" with
  | [host] => return host.utf8ByteSize ≤ 253 && dns host
  | [host,p] => return host.utf8ByteSize ≤ 253 && dns host && port p
  | _ => return false

-- RFC 3986 path, query and fragment characters. Leave escapes intact.
private def suffix (s : String) : Bool := Id.run do
  let mut fragment := false
  let mut digits := 0
  let mut high := '0'
  for c in s do
    if digits > 0 then
      if !hex c then return false
      if digits == 2 then high := c
      else if high == '0' || high == '1' || (high == '7' && c.toLower == 'f') then return false
      digits := digits - 1
    else if c == '%' then digits := 2
    else if c == '#' then
      if fragment then return false
      fragment := true
    else if !c.isAlphanum && !"-._~!$&'()*+,;=:@/?".contains c then return false
  return digits == 0

/-- Initial web subset, at most 8192 bytes. Accept ASCII DNS labels,
dotted decimal IPv4 or bracketed hex IPv6 and optional ports 1–65535.
Exclude credentials, zone IDs, embedded IPv4 in IPv6, raw non-ASCII,
controls (also escaped), file links and non-web schemes. -/
def validUri (uri : String) : Bool := Id.run do
  if uri.utf8ByteSize > 8192 then return false
  let scheme := (uri.take 8).toString.toLower
  let n := if scheme == "https://" then 8 else if scheme.startsWith "http://" then 7 else 0
  if n == 0 then return false
  let rest := (uri.drop n).toString
  let host := (rest.takeWhile fun (c : Char) => !"/?#".contains c).toString
  return authority host && suffix (rest.drop host.length).toString

private def path := "/org/freedesktop/portal/desktop"

/-- Payload and exact signal match for one modern (0.9+) portal request. -/
structure Request where
  private mk ::
  call : Client.Call
  rule : Session.Rule
  handle : String

/-- Prepare a web link with no parent or a nonzero hexadecimal X11 XID.
The caller is the authenticated connection's own unique name. -/
def prepare (lim : Limits) (owner caller token uri : String) (parent := "") : Result Request := do
  lim.check .displayReply (token.utf8ByteSize + uri.utf8ByteSize + parent.utf8ByteSize)
  if !validUniqueName owner || !validUniqueName caller || !validUri uri then
    throw (.invalidArgument "invalid OpenURI peer or URI")
  if token.isEmpty || token.utf8ByteSize > 255 ||
      !token.toList.all (fun c => c.isAlphanum || c == '_') then
    throw (.invalidArgument "invalid OpenURI token")
  if !parent.isEmpty then
    if !parent.startsWith "x11:" || parent.utf8ByteSize > 12 then
      throw (.invalidArgument "invalid OpenURI parent")
    let xid := (parent.drop 4).toString.toList
    if !xid.all hex || xid.all (· == '0') then throw (.invalidArgument "invalid XID")
  let sender := (caller.drop 1).toString.replace "." "_"
  let handle := path ++ "/request/" ++ sender ++ "/" ++ token
  let rule : Session.Rule := ⟨owner,"org.freedesktop.portal.Request","Response",some handle,"ua{sv}"⟩
  let _ ← rule.render lim
  let options := Value.dict [(.string "handle_token",.variant "s" (.atom (.string token)))]
  let call : Client.Call := {
    destination := owner,path := path,
    interface := some "org.freedesktop.portal.OpenURI",member := "OpenURI",
    signature := "ssa{sv}",body := [.atom (.string parent),.atom (.string uri),options]}
  return ⟨call,rule,handle⟩

/-- Whatever is prepared here is a call to OpenURI, never to another interface of the portal. -/
theorem prepare_interface {lim : Limits} {owner caller token uri parent : String} {r : Request}
    (ok : prepare lim owner caller token uri parent = .ok r) :
    r.call.interface = some "org.freedesktop.portal.OpenURI" := by
  simp only [prepare,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | (cases ok; done) | (cases Except.ok.inj ok; rfl)

/-- A request with the predicted handle confirmed by the matched reply. -/
structure Pending where
  private mk ::
  private rule : Session.Rule

private def invalid : Error := .protocol "OpenURI" "unmatched or malformed portal response"

/-- Fail closed for older portals returning unrelated request paths. -/
def Request.confirm (r : Request) (serial : UInt32) (event : Session.Event) : Result Pending := do
  let .returned id m := event | throw invalid
  let some (.atom (.uint32 reply)) := Message.lookup m.fields 5 | throw invalid
  let [.atom (.objectPath handle)] := m.body | throw invalid
  if serial == 0 || serial != id || serial != reply || m.kind != 2 || handle != r.handle ||
      Export.text m 7 != some r.rule.sender || Export.text m 8 != some "o" then throw invalid
  return ⟨r.rule⟩

/-- Standard portal completion codes. -/
inductive Outcome where
  | success | cancelled | other
  deriving DecidableEq, Repr

/-- Accept only the resolved sender and confirmed request path. -/
def Pending.response (p : Pending) (event : Session.Event) : Result Outcome := do
  let .signal sender m := event | throw invalid
  if !p.rule.accepts sender m then throw invalid
  let [.atom (.uint32 code),.dict _] := m.body | throw invalid
  match code with
  | 0 => return .success
  | 1 => return .cancelled
  | 2 => return .other
  | _ => throw invalid

end LeanGtk.Portal.OpenUri
