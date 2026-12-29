import LeanGtk.Core.Error
import LeanGtk.Core.Fold

/-!
# Local file drop data (Plan.md §3.7, §4.11 C-3, C-4)

A strict local subset of [RFC 8089](https://www.rfc-editor.org/rfc/rfc8089)
and [text/uri-list](https://www.rfc-editor.org/rfc/rfc2483#section-5).
No name service, filesystem operation, normalization or path resolution.
The host still controls allowed roots and symlink handling. A grant is
untrusted data describing the source of a choice, never an open handle.
-/

namespace LeanGtk.FileDrop

private def hex (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 87)
  else none

private def literal (c : Char) : Bool :=
  c.isAlphanum || "-._~!$&'()*+,;=:@/".contains c

-- Decode exactly once. A percent escape cannot introduce a path separator.
private def unescape (s : String) : Option String := do
  let mut digits := 0
  let mut high := 0
  let mut bytes := ByteArray.empty
  for c in s do
    if digits == 2 then
      high ← hex c
      digits := 1
    else if digits == 1 then
      let byte := high*16 + (← hex c)
      if byte == 47 then return ← none
      bytes := bytes.push byte.toUInt8
      digits := 0
    else if c == '%' then digits := 2
    else if literal c then bytes := bytes.push c.toNat.toUInt8
    else return ← none
  guard (digits == 0)
  String.fromUTF8? bytes

/-- A slash-rooted local path without alternate separators, dot traversal,
control characters or explicit bidi formatting controls. Preserve spaces. -/
def validPath (s : String) : Bool :=
  s.startsWith "/" && !s.contains "//" && !s.contains '\\' &&
  !s.contains "/../" && !s.contains "/./" && !s.endsWith "/.." && !s.endsWith "/." &&
  s.all fun c =>
    let n := c.toNat
    32 ≤ n && !(127 ≤ n && n ≤ 159) && !(0x2028 ≤ n && n ≤ 0x202e) &&
      !(0x2066 ≤ n && n ≤ 0x2069) && n != 0x200e && n != 0x200f && n != 0x61c

/-- Accept only file:/path, file:///path and file://localhost/path,
case-insensitive on scheme and host. Non-ASCII path bytes must use UTF-8
percent escapes. Reject raw query strings, fragments and remote hosts. -/
def path? (uri : String) : Option String := do
  let head := (uri.take 17).toString.toLower
  let start ← if head.startsWith "file://localhost/" then some 16
    else if head.startsWith "file:///" then some 7
    else if head.startsWith "file:/" && !head.startsWith "file://" then some 5
    else none
  let path ← unescape (uri.drop start).toString
  guard (validPath path)
  return path

/-- A path from a local file URI. The existential proof retains provenance
without keeping a second copy of the input bytes. -/
structure Grant where
  private mk ::
  /-- Absolute path, decoded from the URI. The file was not opened or checked. -/
  path : String
  valid : validPath path = true
  localUri : ∃ uri, path? uri = some path
  deriving DecidableEq, Repr

/-- The name under which the system knows the file. Everywhere but on Windows it is the path itself.
A file URI writes the file `C:\\a.txt` of Windows as `/C:/a.txt`, and this gives `C:/a.txt`, which
Windows can open. The first argument is `System.Platform.isWindows`. -/
def Grant.nameOn (windows : Bool) (g : Grant) : String :=
  match windows, g.path.toList with
  | true, '/' :: d :: ':' :: '/' :: rest => if d.isAlpha then .ofList (d :: ':' :: '/' :: rest) else g.path
  | _, _ => g.path

/-- The name to open this file with. On Windows it differs from `path`. -/
def Grant.file (g : Grant) : String := g.nameOn System.Platform.isWindows

/-- Successful drops have at least one file and fit both the input and
decoded byte budgets. The file count is independently bounded. -/
structure Payload (lim : Limits) where
  private mk ::
  files : Array Grant
  nonempty : 0 < files.size
  count : files.size ≤ lim.children
  bounded : (files.toList.map (fun f => f.path.utf8ByteSize)).sum ≤ lim.clipboard
  deriving DecidableEq, Repr

private def record (lim : Limits) (out : Array Grant) (s : String) : Result (Array Grant) := do
  if s.isEmpty || s.startsWith "#" then return out
  lim.check .children (out.size+1)
  match h : path? s with
  | none => throw (.invalidArgument "nonlocal or malformed file URI")
  | some path =>
    if ok : validPath path then return out.push ⟨path,ok,s,h⟩
    throw (.invalidArgument "invalid file path")

/-- Parse a complete URI list atomically, checking the byte budget first.
Accept CRLF, LF and a final unterminated URI. Ignore empty and comment
lines. Reject lone CR, NUL, malformed UTF-8 and any invalid entry. -/
def decode (lim : Limits) (bytes : ByteArray) : Result (Payload lim) := do
  lim.check .clipboard bytes.size
  let some text := String.fromUTF8? bytes | throw (.invalidArgument "invalid URI list UTF-8")
  let mut out := #[]
  let mut line := ""
  let mut cr := false
  for c in text do
    if c == '\n' then
      out ← record lim out line
      line := ""
      cr := false
    else if cr || c == '\x00' then throw (.invalidArgument "invalid URI list separator")
    else if c == '\r' then cr := true
    else line := line.push c
  if cr then throw (.invalidArgument "incomplete URI list terminator")
  out ← record lim out line
  if ok : 0 < out.size ∧ out.size ≤ lim.children ∧
      (out.toList.map (fun f => f.path.utf8ByteSize)).sum ≤ lim.clipboard then
    return ⟨out,ok.1,ok.2.1,ok.2.2⟩
  throw (.invalidArgument "empty or over-budget file list")

end LeanGtk.FileDrop
