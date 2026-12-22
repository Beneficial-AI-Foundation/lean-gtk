import Std.Data.HashSet.Basic
import LeanGtk.Text.Font.Fallback
import LeanGtk.Text.Unicode.Tables.Properties

/-! # Discovery over granted TrueType files (Plan.md §3.7, §4.4 T-5/T-6, §4.11 C-0)

Only caller-provided bytes are examined. A grant ID is an opaque tie-breaker,
never a family name or an instruction to open a file. Use the checked OpenType
[name table](https://learn.microsoft.com/en-us/typography/opentype/spec/name)
and the existing platform/language preference in `Sfnt.NameTable.lookup`.
Matching trims outer ASCII spaces and folds ASCII case. Non-ASCII characters
must match exactly. Resolve once per script run, then shape with `Fallback`.
-/

namespace LeanGtk.FontDiscovery

/-- Stable identifier within this particular directory grant and its owned bytes. -/
structure Grant where
  id : String
  bytes : ByteArray

/-- Family plus an optional exact style. A full or PostScript name also
identifies a particular face. Omit the style to prefer regular faces. -/
structure Request where
  name : String
  style : Option String := none
  deriving Repr, DecidableEq

/-- The typographic name pair and the older style-linking name pair may
differ, for example Inter SemiBold and the Regular of Inter SemiBold. -/
structure Names where
  family : String
  style : String
  legacyFamily : String
  legacyStyle : String
  full : Option String
  postScript : Option String
  deriving Repr, DecidableEq

private def clean (s : String) : Option String := do
  let name := s.trimAscii.toString
  guard (!name.isEmpty)
  for c in s do
    if c.toNat < 32 || (c.toNat ≥ 127 && c.toNat < 160) then return ← none
  return name

private def normalized (s : String) := s.trimAscii.toString.toLower

/-- Resolve only the six needed IDs, so thousands of records sharing a
large string cannot amplify the amount of decoded text. Reject unusable
mandatory names. Missing typographic names inherit the legacy values. -/
def Names.fromTable (t : Sfnt.NameTable) : Result Names := do
  let read := fun id => (t.lookup id).bind clean
  let some legacyFamily := read 1 | throw (.malformed "font name" 0 "missing family")
  let some legacyStyle := read 2 | throw (.malformed "font name" 0 "missing subfamily")
  return {
    family := (read 16).getD legacyFamily,style := (read 17).getD legacyStyle
    legacyFamily,legacyStyle,full := read 4,postScript := t.postScriptName }

/-- A paired legacy style cannot accidentally select a different
typographic family. Require a complete match rather than a prefix. -/
def Names.matches (n : Names) (q : Request) : Bool :=
  let name := normalized q.name
  let ok := fun style => q.style.all (fun s => normalized s == normalized style)
  ((name == normalized n.family || n.full.any (fun f => normalized f == name) ||
    n.postScript.any (fun p => normalized p == name)) && ok n.style) ||
    (name == normalized n.legacyFamily && ok n.legacyStyle)

/-- One checked face and the names taken from that same face. -/
structure Entry (lim : Limits) where
  id : String
  face : Face lim
  names : Names

/-- Valid faces and per-file failures, both in ascending grant-ID order. -/
structure Catalog (lim : Limits) where
  private mk ::
  entries : Array (Entry lim)
  rejected : Array (String × Error)

/-- Bound the whole discovery batch before sorting or parsing. Reusing
`fontBytes` as an aggregate cap keeps all retained font data within one
startup grant. Unsupported and corrupt files leave explicit diagnostics.
Duplicate IDs would make conflicting files order-dependent and are rejected. -/
def load (lim : Limits) (grants : Array Grant) : Result (Catalog lim) := do
  lim.check .children grants.size
  let mut bytes := 0
  let mut ids := 0
  for g in grants do
    bytes := bytes + g.bytes.size
    lim.check .fontBytes bytes
    ids := ids + g.id.utf8ByteSize
    lim.check .paragraphBytes ids
    if g.id.isEmpty then throw (.invalidArgument "empty font grant ID")
  let mut entries := #[]
  let mut rejected := #[]
  let mut last := none
  for g in grants.mergeSort (fun a b => a.id ≤ b.id) do
    if last == some g.id then throw (.invalidArgument "duplicate font grant ID")
    last := some g.id
    match Face.parse lim g.bytes with
    | .error e => rejected := rejected.push (g.id,e)
    | .ok face =>
      match Names.fromTable face.tables.names with
      | .error e => rejected := rejected.push (g.id,e)
      | .ok names => entries := entries.push ⟨g.id,face,names⟩
  return ⟨entries,rejected⟩

/-- Per-script override. The Unicode script name comes from the pinned
Unicode tables. The OpenType tag selects the font's script layout tables. -/
structure Rule where
  script : String
  tag : String
  prefer : List Request := []
  deriving Repr

/-- First applicable rule wins. Its preferred faces precede common choices. -/
structure Preferences where
  rules : List Rule := []
  prefer : List Request := []
  deriving Repr

/-- Default OpenType tags for common scripts. An explicit rule can select
another layout system, such as a newer Indic script tag. -/
def defaultTag : String → String
  | "Latin" => "latn" | "Greek" => "grek" | "Cyrillic" => "cyrl"
  | "Arabic" => "arab" | "Hebrew" => "hebr" | "Devanagari" => "deva"
  | "Han" => "hani" | "Hangul" => "hang" | "Hiragana" | "Katakana" => "kana"
  | "Thai" => "thai" | _ => "DFLT"

variable {lim : Limits}

/-- Change only the selected layout features. Reuse the original checked
cmap, horizontal metrics and glyph locations without a second font parse. -/
def Entry.forTag (e : Entry lim) (tag : String) : Result (Face lim) := do
  let f := e.face
  if tag == f.script then return f
  if tag.utf8ByteSize != 4 || !tag.toList.all (fun c => ' ' ≤ c && c ≤ '~') then
    throw (.invalidArgument "expected a four-byte OpenType script tag")
  match h : f.tables.kerning tag with
  | .error err => throw err
  | .ok k => return ⟨f.tables,tag,f.outlines,k,f.parsed,f.outlines_ok,h⟩

private def priority (e : Entry lim) : Nat :=
  if normalized e.names.style == "regular" then 0 else 1

/-- Find the first best name match. Ties use stable grant IDs regardless
of directory enumeration order. -/
def Catalog.find? (cat : Catalog lim) (q : Request) : Option (Entry lim) := Id.run do
  let mut candidate := none
  for e in cat.entries do
    if e.names.matches q then
      if priority e == 0 then return some e
      if candidate.isNone then candidate := some e
  return candidate

/-- Resolve the preference order for a script. Append every remaining
regular face, then other styles, once per grant. The shaper's cmap
lookup handles real coverage, including Common and Inherited scalars. -/
def Catalog.order (cat : Catalog lim) (prefs : Preferences) (script : String) :
    String × Array (Entry lim) := Id.run do
  let rule := prefs.rules.find? (·.script == script)
  let tag := (rule.map (·.tag)).getD (defaultTag script)
  let mut seen : Std.HashSet String := ∅
  let mut ordered := #[]
  for q in (rule.map (·.prefer)).getD [] ++ prefs.prefer do
    if let some e := cat.find? q then
      if !seen.contains e.id then
        seen := seen.insert e.id
        ordered := ordered.push e
  for rank in [0,1] do
    for e in cat.entries do
      if priority e == rank && !seen.contains e.id then ordered := ordered.push e
  return (tag,ordered)

/-- Build a nonempty chain of checked faces with matching script tags.
Cache the result per script and preferences in the caller. -/
def Catalog.forScript (cat : Catalog lim) (prefs : Preferences) (script : String) :
    Result (Fallback lim) := do
  let (tag,entries) := cat.order prefs script
  let some e := entries[0]? | throw (.notFound "no usable granted fonts")
  let primary ← e.forTag tag
  let mut others := #[]
  for i in [1:entries.size] do
    if let some entry := entries[i]? then others := others.push (← entry.forTag tag)
  return ⟨primary,others⟩

/-- Resolve a run's representative character using Unicode 17 Script.
A layout engine that already resolved Common/Inherited can call forScript. -/
def Catalog.forChar (cat : Catalog lim) (prefs : Preferences) (c : Char) :
    Result (Fallback lim) := cat.forScript prefs (Unicode.script c.toNat)

end LeanGtk.FontDiscovery
