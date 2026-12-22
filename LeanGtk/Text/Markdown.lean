import LeanGtk.Text.Attributed

/-!
# Inline Markdown (Plan.md §3.7, §4.4 T-2, T-6)

A single left-to-right scan recognizes `*emphasis*`, `**strong**`,
`***both***`, `~~strike~~`, single-backtick code and `[label](target)`.
Spans do not nest. Their contents are literal, including spaces and newlines.
Outside spans, backslash quotes a marker or backslash. Unclosed and empty
spans, unsupported link destinations and image syntax retain their text.
No HTML evaluation, entity expansion, fetching or activation occurs.
-/

namespace LeanGtk.Markdown
open Attributed

/-- Default attributes for unmarked text, plus an optional link colour.
Link labels inherit the base font and are always underlined. -/
structure Options where
  base : Style := {}
  linkColor : Option Rgba := none

private inductive Mode where
  | plain | emphasis | strong | both | strike | code | label
  | target (label : String)
  | alt
  | image (altText : String)

private def Mode.start : Mode → String
  | .plain => ""
  | .emphasis => "*"
  | .strong => "**"
  | .both => "***"
  | .strike => "~~"
  | .code => "`"
  | .label => "["
  | .alt => "!["
  | .image caption => "![" ++ caption ++ "]("
  | .target caption => "[" ++ caption ++ "]("

private def Mode.style (base : Style) : Mode → Style
  | .emphasis => {base with font.italic := true}
  | .strong => {base with font.weight := .bold}
  | .both => {base with font := {base.font with italic := true, weight := .bold}}
  | .strike => {base with strike := true}
  | .code => {base with font.family := .monospaced}
  | _ => base

private def emit (lim : Limits) (ps : Array Piece) (text : String) (style : Style) :
    Result (Array Piece) := do
  if text.isEmpty then return ps
  lim.check .children (ps.size+1)
  return ps.push ⟨text,style⟩

private structure Scan where
  pieces : Array Piece := #[]
  plain : String := ""
  mode : Mode := .plain
  body : String := ""

private def flush (lim : Limits) (opt : Options) (s : Scan) (text : String) (style : Style) :
    Result Scan := do
  let ps ← emit lim s.pieces s.plain opt.base
  return {pieces := ← emit lim ps text style}

private def literal (s : Scan) (close : String) : Scan :=
  {pieces := s.pieces,plain := s.plain ++ s.mode.start ++ s.body ++ close}

private def finish (lim : Limits) (opt : Options) (s : Scan) : Result Scan := do
  if s.body.isEmpty then return literal s s.mode.start
  flush lim opt s s.body (s.mode.style opt.base)

private def link (lim : Limits) (opt : Options) (s : Scan) (label : String) : Result Scan := do
  if label.isEmpty || s.body.contains '(' then return literal s ")"
  match Link.parse lim s.body with
  | .ok dest =>
    return ← flush lim opt s label {opt.base with
      link := some dest,underline := true,color := opt.linkColor.orElse (fun _ => opt.base.color)}
  | .error (.invalidArgument _) => return literal s ")"
  | .error e => throw e

private def scan (lim : Limits) (opt : Options) (xs : List Char) (s : Scan) :
    Result (Array Piece) :=
  match xs,s.mode with
  | [],_ => emit lim s.pieces (s.plain ++ s.mode.start ++ s.body) opt.base
  | '\\' :: c :: rest,.plain =>
    if ['\\','*','~','`','[',']','(',')','!'].contains c then
      scan lim opt rest {s with plain := s.plain.push c}
    else scan lim opt rest {s with plain := (s.plain.push '\\').push c}
  | '!' :: '[' :: rest,.plain => scan lim opt rest {s with mode := .alt}
  | '*' :: '*' :: '*' :: rest,.plain => scan lim opt rest {s with mode := .both}
  | '*' :: '*' :: rest,.plain => scan lim opt rest {s with mode := .strong}
  | '*' :: rest,.plain => scan lim opt rest {s with mode := .emphasis}
  | '~' :: '~' :: rest,.plain => scan lim opt rest {s with mode := .strike}
  | '`' :: rest,.plain => scan lim opt rest {s with mode := .code}
  | '[' :: rest,.plain => scan lim opt rest {s with mode := .label}
  | c :: rest,.plain => scan lim opt rest {s with plain := s.plain.push c}
  | ']' :: '(' :: rest,.alt => scan lim opt rest {s with mode := .image s.body,body := ""}
  | ']' :: rest,.alt => scan lim opt rest (literal s "]")
  | ')' :: rest,.image _ => scan lim opt rest (literal s ")")
  | ']' :: '(' :: rest,.label => scan lim opt rest {s with mode := .target s.body,body := ""}
  | ']' :: rest,.label => scan lim opt rest (literal s "]")
  | ')' :: rest,.target label =>
    match link lim opt s label with
    | .error e => .error e
    | .ok next => scan lim opt rest next
  | '*' :: '*' :: '*' :: rest,.both
  | '*' :: '*' :: rest,.strong
  | '*' :: rest,.emphasis
  | '~' :: '~' :: rest,.strike
  | '`' :: rest,.code =>
    match finish lim opt s with
    | .error e => .error e
    | .ok next => scan lim opt rest next
  | c :: rest,_ => scan lim opt rest {s with body := s.body.push c}
termination_by structural xs

/-- Parse the bounded inline subset. Both the source and the displayed
text with link metadata must fit the paragraph budget. A markup boundary
inside a displayed grapheme is an error. Link targets are inert metadata. -/
def parse (lim : Limits) (source : String) (opt : Options := {}) :
    Result (Attributed lim) := do
  lim.check .paragraphBytes source.utf8ByteSize
  Attributed.ofPieces lim (← scan lim opt source.toList {})

end LeanGtk.Markdown
