import LeanGtk.Text.Font.Face

/-!
# On-demand TrueType tables (Plan.md §4.4 T-5/T-6, §8.4 P-3)

A file shares a bounded directory and four independent parser results. A caller
can read metrics or name records without asking for a complete face. Full
validation uses the same slots and the same error order as the eager parser.
The script-specific thunk also shares outline indices and kerning across uses.
-/

namespace LeanGtk.LazyFace
open Sfnt

/-- Parsers bound to a single directory and hence to one validated glyph count. -/
structure Slots (d : Directory) where
  metrics : Thunk (Result (Metrics d.numGlyphs))
  names : Thunk (Result NameTable)
  post : Thunk (Result (Post d.numGlyphs))
  cmap : Thunk (Result Cmap)
  metrics_ok : metrics.get = d.metrics
  names_ok : names.get = d.names
  post_ok : post.get = d.post
  cmap_ok : cmap.get = d.cmap

/-- Allocate thunks without extracting or decoding any of the four tables. -/
def slots (d : Directory) : Slots d :=
  ⟨⟨fun _ => d.metrics⟩,⟨fun _ => d.names⟩,⟨fun _ => d.post⟩,⟨fun _ => d.cmap⟩,
   rfl,rfl,rfl,rfl⟩

private def assemble {d : Directory} (s : Slots d) :
    Result {t : Tables // t.directory = d} := do
  let metrics ← s.metrics.get
  let names ← s.names.get
  let post ← s.post.get
  match h : s.cmap.get with
  | .error e => throw e
  | .ok cmap => return ⟨⟨d,metrics,names,post,cmap,s.cmap_ok.symm.trans h⟩,rfl⟩

/-- A successful directory lookup and the parsers using that exact directory. -/
abbrev Opened := (d : Directory) × Slots d

private def inspect (lim : Limits) (bytes : ByteArray) : Result Opened := do
  let d ← parseAt lim bytes 0
  return ⟨d,slots d⟩

private def validate (opened : Result Opened) : Result Tables := do
  let p ← opened
  return (← assemble p.2).val

private theorem validate_eq (lim : Limits) (bytes : ByteArray) :
    validate (inspect lim bytes) = parseTables lim bytes := by
  unfold inspect parseTables parseTablesAt
  cases parseAt lim bytes 0 <;> rfl

/-- A reusable file. Inspection validates the directory, and requesting
all tables validates metrics, names, post and cmap in that order. -/
structure File (lim : Limits) (bytes : ByteArray) where
  opened : Thunk (Result Opened)
  tables : Thunk (Result Tables)
  opened_ok : opened.get = inspect lim bytes
  tables_ok : tables.get = parseTables lim bytes

/-- Delay even directory validation until a query needs it. -/
def load (lim : Limits) (bytes : ByteArray) : File lim bytes :=
  let opened : Thunk (Result Opened) := ⟨fun _ => inspect lim bytes⟩
  ⟨opened,⟨fun _ => validate opened.get⟩,rfl,validate_eq lim bytes⟩

variable {lim : Limits} {bytes : ByteArray}

/-- The directory observable without its cache is the exact bounded parse. -/
theorem directory_eq (f : File lim bytes) :
    f.opened.get.map Sigma.fst = parseAt lim bytes 0 := by
  rw [f.opened_ok,inspect]
  cases parseAt lim bytes 0 <;> rfl

private def complete (f : File lim bytes) (script : String) : Result (Face lim) := do
  if script.utf8ByteSize != 4 || !script.toList.all (fun c => ' ' ≤ c && c ≤ '~') then
    throw (.invalidArgument "OpenType script tag must be four printable ASCII bytes")
  match ht : f.tables.get with
  | .error err => throw err
  | .ok t =>
    match hg : t.glyf lim with
    | .error err => throw err
    | .ok g =>
      match hk : t.kerning script with
      | .error err => throw err
      | .ok k =>
        have parsed := f.tables_ok.symm.trans ht
        have hb : t.directory.bytes = bytes :=
          parseAt_bytes (parseTablesAt_directory (dir := 0) parsed)
        return ⟨t,script,g,k,by rw [hb]; exact parsed,hg,hk⟩

/-- Keep this handle for repeated requests for the checked face under one
script. Rejected script tags do not force the directory. -/
def File.face (f : File lim bytes) (script : String := "latn") : Thunk (Result (Face lim)) :=
  ⟨fun _ => complete f script⟩

/-- Full face queries agree with loading the same bytes and script directly. -/
theorem face_eq (f : File lim bytes) (script : String) :
    (f.face script).get = Face.parse lim bytes script := by
  have eq : f.tables = (⟨fun _ => parseTables lim bytes⟩ : Thunk _) := by
    have h := f.tables_ok
    generalize f.tables = th at *
    cases th
    congr 1
    funext u
    cases u
    exact h
  cases f with
  | mk d t hd ht =>
    change t = _ at eq
    subst t
    rfl

end LeanGtk.LazyFace
