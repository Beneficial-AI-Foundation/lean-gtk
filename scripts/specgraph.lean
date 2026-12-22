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

end SpecGraph

open SpecGraph in
def main : IO UInt32 := do
  let mods := (← modulesUnder "LeanGtk/Spec") ++ (← modulesUnder "LeanGtk/Proofs")
  if mods.isEmpty then
    IO.println "specgraph: no Spec or Proofs modules; 0 specs checked"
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
  let mut lines : Array String := #[]
  for s in specs do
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
      let bad := (axiomsOf env p).filter (!allowedAxioms.contains ·)
      if !bad.isEmpty then
        errors := errors.push s!"{p}: depends on axioms {bad.toList} (only {allowedAxioms} allowed)"
    | #[] => errors := errors.push s!"{s}: no theorem under LeanGtk.Proofs has this type (expected {expected})"
    | ps => errors := errors.push s!"{s}: {ps.size} theorems have this type, expected exactly one: {(ps.qsort (·.toString < ·.toString)).toList}"
  for l in lines do IO.println l
  for e in errors do IO.eprintln s!"error: {e}"
  IO.println s!"specgraph: {specs.size} specs checked, {errors.size} errors"
  return if errors.isEmpty then 0 else 1
