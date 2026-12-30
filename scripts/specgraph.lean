import Lean
open Lean

/-!
# Spec checker (Plan.md §6.1)

Run from the repository root, after `lake build`:

    lake env lean --run scripts/specgraph.lean

Ported from nes-lean `SRC/TOOLS/SpecGraph.lean` (commit 359e024d70121465856aab42316147600bb4aa9d,
MIT): like the original it reads the elaborated environment, not the source text. It imports every
module under `LeanGtk/Spec/` and `LeanGtk/Proofs/` and checks, for every spec:

* A **spec** is a `def` whose type is `Prop` (no arguments), named `LeanGtk.Spec.<suffix>` and not
  under `LeanGtk.Spec.Parts` (nullary helper propositions go there).
* It is declared in a module `LeanGtk.Spec.<Category>.<Group>`, with `<Category>` one of
  `Security`, `Privacy`, `Stability`, `Correctness`.
* Its docstring starts with `PRIMARY SPEC` or `SECONDARY SPEC` and cites a property ID from
  Plan.md §4 (`S-1`, `G-3`, `R-10`, ...).
* Exactly one theorem under `LeanGtk.Proofs` has that constant as its type; it is named
  `LeanGtk.Proofs.<suffix>` and declared in `LeanGtk.Proofs.<Category>.<Group>`.
* That theorem depends on no axiom other than `propext`, `Classical.choice`, `Quot.sound`
  (so a proof by `bv_decide` or `native_decide` is not a spec proof).

A theorem under `LeanGtk.Proofs` whose type is a `LeanGtk.Spec` constant that is not a spec
(for example a `Parts` proposition) is allowed.

Output (stdout): one line `PRIMARY <spec>` or `SECONDARY <spec>` per spec, sorted; then
`specgraph: <n> specs checked`. Every violation is printed to stderr as `error: …`, and the exit
code is 1 if there is any. With no `Spec` or `Proofs` modules it checks nothing and succeeds.

    lake env lean --run scripts/specgraph.lean --report OUT [THEOREM ...]

does the same checks and also writes OUT for `scripts/security-report.py`, one JSON value per line:

* `spec`: every spec, primary or secondary, with its proof, places, docstring and errors, and
  the axioms if the theorem is named;
* `capabilities`: the constructors of `LeanGtk.Capability`;
* `constant`: for the specs of the named theorems, every constant of this project that the statement
  reaches, in a form that depends neither on bound names nor on places in a file. A theorem gives its
  statement only, because its proof cannot change what a definition means. A constant of Lean's own
  library gives its name only: the toolchain is pinned.
-/

namespace SpecGraph

def specNs : Name := `LeanGtk.Spec
def partsNs : Name := `LeanGtk.Spec.Parts
def proofNs : Name := `LeanGtk.Proofs
def categories : List String := ["Security", "Privacy", "Stability", "Correctness"]
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `pre.<suffix>` ↦ `new.<suffix>`, if `pre` is a prefix of `n`. -/
def rebase (pre new n : Name) : Option Name :=
  if pre.isPrefixOf n then
    some (n.components.drop pre.components.length |>.foldl Name.append new)
  else none

/-- Module names of the `.lean` files under `dir` (a path such as `LeanGtk/Spec`). -/
partial def modulesUnder (dir : System.FilePath) : IO (Array Name) := do
  if !(← dir.isDir) then return #[]
  let mut out := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then
      out := out ++ (← modulesUnder e.path)
    else if e.path.extension == some "lean" then
      let comps := (e.path.withExtension "").components.filter (· != ".")
      out := out.push (comps.foldl Name.str .anonymous)
  return out

/-- Does `s` cite a property ID such as `S-1`, `R-10` or `M-1` (Plan.md §4; `M` is the sound
family of §4.15)? -/
def citesId (s : String) : Bool := Id.run do
  let cs := s.toList.toArray
  for i in [0:cs.size] do
    if h : i + 2 < cs.size then
      let before := if i = 0 then ' ' else cs[i - 1]!
      if "SGRTLHVAXBCPM".contains cs[i] && cs[i + 1] = '-' && cs[i + 2].isDigit
          && !before.isAlphanum then
        return true
  return false

/-- The module a constant was declared in. -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv := modify

/-- Axioms a constant depends on (as `#print axioms`). -/
def axiomsOf (env : Environment) (n : Name) : Array Name :=
  (collectAxioms n : StateM Environment (Array Name)).run' env

/-- Every axiom that some of these constants depend on, in one walk over all of them. It goes where
`collectAxioms` goes, so if this has allowed axioms only, so has each constant by itself. -/
def axiomsOfAll (env : Environment) (names : Array Name) : Array Name := Id.run do
  let env := env.setExporting false
  let mut seen : Std.HashSet Name := {}
  let mut todo := names
  let mut found := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    todo := todo ++ ci.type.getUsedConstants
    match ci with
    | .axiomInfo _ => found := found.push n
    | .defnInfo d => todo := todo ++ d.value.getUsedConstants
    | .thmInfo t => todo := todo ++ t.value.getUsedConstants
    | .opaqueInfo o => todo := todo ++ o.value.getUsedConstants
    | .inductInfo i => todo := todo ++ i.ctors
    | _ => pure ()
  return found

/-- Constants of Lean's own library. Everything else counts as this project. -/
def isLibrary (env : Environment) (n : Name) : Bool :=
  [`Init, `Std, `Lean, `Lake].contains (moduleOf env n).getRoot

/-- The nodes of a term written so far, without repetition. -/
structure Canon where
  memo : Std.HashMap Expr Nat := {}
  index : Std.HashMap String Nat := {}
  nodes : Array String := #[]
  uses : NameSet := {}

abbrev CanonM := StateM Canon

/-- The number of a node. Equal nodes have one number. -/
def node (s : String) : CanonM Nat := modifyGet fun c =>
  match c.index[s]? with
  | some i => (i, c)
  | none => (c.nodes.size, {c with index := c.index.insert s c.nodes.size, nodes := c.nodes.push s})

/-- A universe level, with parameters by position. -/
def levelText (params : List Name) : Level → String
  | .zero => "0"
  | .succ l => s!"(s {levelText params l})"
  | .max a b => s!"(max {levelText params a} {levelText params b})"
  | .imax a b => s!"(imax {levelText params a} {levelText params b})"
  | .param n => s!"p{params.idxOf n}"
  | .mvar _ => "?"

/-- Writes a term. Names and kinds of binders and annotations are left out. -/
partial def canon (params : List Name) (e : Expr) : CanonM Nat := do
  if let some i := (← get).memo[e]? then return i
  let go := canon params
  let use (n : Name) : CanonM Unit := modify fun c => {c with uses := c.uses.insert n}
  let i ← match e with
    | .mdata _ e => go e
    | .bvar i => node s!"var {i}"
    | .sort u => node s!"sort {levelText params u}"
    | .const n us => use n; node s!"const {n} {us.map (levelText params)}"
    | .app f a => do let i ← go f; let j ← go a; node s!"app {i} {j}"
    | .lam _ t b _ => do let i ← go t; let j ← go b; node s!"fun {i} {j}"
    | .forallE _ t b _ => do let i ← go t; let j ← go b; node s!"forall {i} {j}"
    | .letE _ t v b _ => do let i ← go t; let j ← go v; let k ← go b; node s!"let {i} {j} {k}"
    | .lit (.natVal n) => node s!"nat {n}"
    | .lit (.strVal s) => node s!"str {s.quote}"
    | .proj s i e => do use s; let j ← go e; node s!"proj {s} {i} {j}"
    | .fvar n => node s!"free {n.name}"
    | .mvar n => node s!"meta {n.name}"
  modify fun c => {c with memo := c.memo.insert e i}
  return i

/-- What a constant means: a kind, its terms, and the constants that these use. -/
def meaning (ci : ConstantInfo) : String × Canon :=
  let terms (es : List Expr) := (es.forM fun e => discard do
    let i ← canon ci.levelParams e
    node s!"term {i}").run {} |>.2
  let also (ns : List Name) (c : Canon) := {c with uses := ns.foldl (·.insert ·) c.uses}
  match ci with
  | .thmInfo t => ("theorem", terms [t.type])
  | .axiomInfo a => ("axiom", terms [a.type])
  | .defnInfo d => ("def", terms [d.type, d.value])
  | .opaqueInfo o => ("opaque", terms [o.type, o.value])
  | .inductInfo i => (s!"inductive {i.numParams} {i.numIndices} {i.ctors}", also i.ctors (terms [i.type]))
  | .ctorInfo c => (s!"constructor {c.cidx} {c.numParams}", also [c.induct] (terms [c.type]))
  -- Lean makes a recursor from the inductive types alone.
  | .recInfo r => (s!"recursor {r.all}", also r.all {})
  | .quotInfo _ => ("quotient", {})

/-- Every constant of this project that the names reach, once. -/
def reached (env : Environment) (names : Array Name) : Array Json := Id.run do
  let mut seen : NameSet := {}
  let mut todo := names
  let mut out := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n || isLibrary env n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let (kind, c) := meaning ci
    let uses := c.uses.toArray.filter (!isLibrary env ·)
    todo := todo ++ uses
    out := out.push <| Json.mkObj [("constant", toJson n.toString), ("module", toJson (moduleOf env n).toString),
      ("text", toJson (kind ++ "\n" ++ "\n".intercalate c.nodes.toList)), ("uses", toJson (uses.map (·.toString)))]
  return out

/-- The line on which a declaration starts. -/
def lineOf (env : Environment) (n : Name) : Nat :=
  (declRangeExt.find? env n |>.map (·.range.pos.line)).getD 0

end SpecGraph

open SpecGraph in
def main (args : List String) : IO UInt32 := do
  let report := match args with
    | "--report" :: out :: names => some (out, names)
    | _ => none
  if !args.isEmpty && report.isNone then
    IO.eprintln "usage: specgraph.lean [--report OUT [THEOREM ...]]"
    return 2
  let mods := (← modulesUnder "LeanGtk/Spec") ++ (← modulesUnder "LeanGtk/Proofs")
  if mods.isEmpty then
    IO.println "specgraph: no Spec or Proofs modules; 0 specs checked"
    if let some (out, _) := report then IO.FS.writeFile out ""
    return 0
  initSearchPath (← findSysroot)
  let env ← importModules (mods.map ({ module := · })) {} 0
  let mut errors : Array String := #[]
  -- specs and candidate proofs
  let mut specs : Array Name := #[]
  let mut proofsOf : Std.HashMap Name (Array Name) := {}
  for (n, ci) in env.constants.toList do
    if n.isInternal then continue
    match ci with
    | .defnInfo d =>
      if specNs.isPrefixOf n && !partsNs.isPrefixOf n && d.type.consumeMData.isProp then
        specs := specs.push n
    | .thmInfo t =>
      if proofNs.isPrefixOf n then
        if let .const s _ := t.type.consumeMData then
          if specNs.isPrefixOf s then
            proofsOf := proofsOf.insert s ((proofsOf.getD s #[]).push n)
    | _ => pure ()
  specs := specs.qsort (·.toString < ·.toString)
  -- One walk for each theorem takes minutes, and is needed only to say which one has a bad axiom.
  let clean := (axiomsOfAll env (proofsOf.fold (fun a _ ps => a ++ ps) #[])).all allowedAxioms.contains
  let mut lines : Array String := #[]
  let mut rows : Array Json := #[]
  let mut roots : Array Name := #[]
  for s in specs do
    let before := errors.size
    let m := moduleOf env s
    let mc := m.components.map toString
    let okModule := mc.length == 4 && mc.take 2 == ["LeanGtk", "Spec"] && categories.contains mc[2]!
    if !okModule then
      errors := errors.push s!"{s}: declared in {m}, expected LeanGtk.Spec.<Category>.<Group> with Category in {categories}"
    let doc := ((← findSimpleDocString? env s).getD "").trimAscii.toString
    let kind := if doc.startsWith "PRIMARY SPEC" then "PRIMARY"
      else if doc.startsWith "SECONDARY SPEC" then "SECONDARY" else ""
    if kind.isEmpty then
      errors := errors.push s!"{s}: docstring must start with 'PRIMARY SPEC' or 'SECONDARY SPEC'"
    else if !citesId doc then
      errors := errors.push s!"{s}: docstring cites no property ID from Plan.md §4 (e.g. S-1, R-10)"
    lines := lines.push s!"{kind} {s}"
    let expected := (rebase specNs proofNs s).getD s
    match proofsOf.getD s #[] with
    | #[p] =>
      if p != expected then
        errors := errors.push s!"{s}: proved by {p}; the proof must be named {expected}"
      let pm := moduleOf env p
      let expectedModule := (rebase `LeanGtk.Spec `LeanGtk.Proofs m).getD m
      if okModule && pm != expectedModule then
        errors := errors.push s!"{p}: declared in {pm}, expected {expectedModule}"
      let bad := if clean then #[] else (axiomsOf env p).filter (!allowedAxioms.contains ·)
      if !bad.isEmpty then
        errors := errors.push s!"{p}: depends on axioms {bad.toList} (only {allowedAxioms} allowed)"
    | #[] => errors := errors.push s!"{s}: no theorem under LeanGtk.Proofs has this type (expected {expected})"
    | ps => errors := errors.push s!"{s}: {ps.size} theorems have this type, expected exactly one: {(ps.qsort (·.toString < ·.toString)).toList}"
    if let some (_, names) := report then
      let proofs := (proofsOf.getD s #[]).qsort (·.toString < ·.toString)
      let asked := proofs.filter (names.contains ·.toString)
      if !asked.isEmpty then roots := roots.push s
      let place (n : Name) := Json.mkObj
        [("name", toJson n.toString), ("module", toJson (moduleOf env n).toString), ("line", toJson (lineOf env n))]
      rows := rows.push <| Json.mkObj [("spec", place s), ("kind", toJson kind), ("doc", toJson doc),
        ("proofs", Json.arr (proofs.map place)), ("errors", toJson (errors.extract before errors.size)),
        ("axioms", toJson ((asked.flatMap (axiomsOf env)).map (·.toString) |>.qsort (· < ·)))]
  if let some (out, _) := report then
    let capabilities := match env.find? `LeanGtk.Capability with
      | some (.inductInfo i) => i.ctors.map (Name.getString! ·)
      | _ => []
    rows := rows.push (Json.mkObj [("capabilities", toJson capabilities)])
    IO.FS.writeFile out ("\n".intercalate ((rows ++ reached env roots).toList.map (·.compress)) ++ "\n")
  for l in lines do IO.println l
  for e in errors do IO.eprintln s!"error: {e}"
  IO.println s!"specgraph: {specs.size} specs checked, {errors.size} errors"
  return if errors.isEmpty then 0 else 1
