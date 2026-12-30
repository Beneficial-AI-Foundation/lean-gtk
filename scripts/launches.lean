import Lean
open Lean

/-!
# Which launches a PRIMARY statement mentions (review/audit.md, finding 18; review/PLAN.md §10)

Run from the repository root, after `lake build`:

    lake env lean --run scripts/launches.lean

An application starts in one of several ways, and each has its own relation of runs. A statement about "every run" is
about the relations that it names. This lists them, so that a reviewer sees when a statement leaves one out.

It unfolds each PRIMARY statement of `LeanGtk/Spec`, and every definition of this project in it that gives a
proposition, and reports which of the constants in `launches` it reaches. **It shows what a statement mentions, not what
it covers.** A statement can mention a launch only to exclude it, and one about every machine covers all launches and
mentions none. The second kind is not in the list.

Output: one line `<statement><TAB><launches>` for each PRIMARY statement that mentions one, sorted. Exit code 1 if a constant
in `launches` does not exist, or if there is no statement.
-/

namespace Launches

/-- The names in the table, and the constants that each stands for. -/
def launches : List (String × List Name) := [
  ("ordinary-or-class", [`LeanGtk.Windows.History.Run]),
  ("ordinary", [`LeanGtk.Windows.Run]),
  ("scoped", [`LeanGtk.Windows.Restricted.Scoped.Trail, `LeanGtk.Windows.Restricted.Scoped.Stored,
    `LeanGtk.Windows.Restricted.Scoped.Session, `LeanGtk.Windows.Restricted.Scoped.startMachine,
    `LeanGtk.Windows.Restricted.Scoped.stepMachine, `LeanGtk.Windows.Restricted.Scoped.resumeMachine,
    `LeanGtk.Windows.Restricted.Scoped.resume]),
  ("profile", [`LeanGtk.Windows.Restricted.Profile]),
  ("x11-ordinary", [`LeanGtk.X11.Multi.start, `LeanGtk.X11.Multi.startWithInputMethod]),
  ("x11-profile", [`LeanGtk.X11.Multi.startProfile, `LeanGtk.X11.Multi.startRestricted]),
  ("x11-scoped", [`LeanGtk.X11.Multi.startScoped]),
  ("x11-opened", [`LeanGtk.X11.Multi.Opened]),
  ("x11-kept", [`LeanGtk.Spec.KeptWindows, `LeanGtk.X11.Multi.Kept.Opened]),
  ("x11-recorded", [`LeanGtk.X11.Multi.Installation.Recorded]),
  ("x11-discovering", [`LeanGtk.X11.Multi.Discovering]),
  ("x11-turns", [`LeanGtk.X11.Multi.Turns]),
  ("x11-restricted-driver", [`LeanGtk.Driver.XHost.connectRestricted]),
  ("one-window", [`LeanGtk.Runtime.History.Run]),
  ("one-window-native", [`LeanGtk.Spec.NativeWindow, `LeanGtk.Runtime.Native.Run])]

/-- Module names of the `.lean` files under `dir`. -/
partial def modulesUnder (dir : System.FilePath) : IO (Array Name) := do
  let mut out := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then
      out := out ++ (← modulesUnder e.path)
    else if e.path.extension == some "lean" then
      let parts := (e.path.withExtension "").components.filter (· != ".")
      out := out.push (parts.foldl Name.str .anonymous)
  return out

/-- Does this type end in `Prop`? -/
def ends : Expr → Bool
  | .forallE _ _ b _ => ends b
  | .mdata _ e => ends e
  | .letE _ _ _ b _ => ends b
  | .sort u => u == .zero
  | _ => false

/-- What to look at behind a constant: the body of a definition that gives a proposition, or the rules of a relation. -/
def behind (env : Environment) (n : Name) : Array Name :=
  if !(`LeanGtk).isPrefixOf n then #[] else
  match env.find? n with
  | some (.defnInfo d) => if ends d.type then d.value.getUsedConstants else #[]
  | some (.inductInfo i) =>
    if ends i.type then
      i.ctors.toArray.flatMap fun c => ((env.find? c).map (·.type.getUsedConstants)).getD #[]
    else #[]
  | _ => #[]

/-- Every constant that a statement reaches in this way. Each is looked at once, so it ends. -/
partial def reached (env : Environment) (seen : NameSet) : List Name → NameSet
  | [] => seen
  | n :: rest =>
    if seen.contains n then reached env seen rest
    else reached env (seen.insert n) ((behind env n).toList ++ rest)

end Launches

open Launches in
def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let modules ← modulesUnder "LeanGtk/Spec"
  let env ← importModules (modules.map ({ module := · })) {} 0
  let mut bad := false
  for (word, names) in launches do
    for n in names do
      unless env.contains n do
        IO.eprintln s!"error: {n} (for '{word}') does not exist; correct the list in scripts/launches.lean"
        bad := true
  let mut lines : Array String := #[]
  let mut count := 0
  for (n, info) in env.constants.toList do
    unless (`LeanGtk.Spec).isPrefixOf n && !(`LeanGtk.Spec.Parts).isPrefixOf n && !n.isInternal do continue
    let .defnInfo d := info | continue
    unless d.type.consumeMData.isProp do continue
    let doc := ((← findSimpleDocString? env n).getD "").trimAscii.toString
    unless doc.startsWith "PRIMARY SPEC" do continue
    count := count + 1
    let seen := reached env {} d.value.getUsedConstants.toList
    let words := launches.filterMap fun (word, names) => if names.any seen.contains then some word else none
    unless words.isEmpty do
      lines := lines.push s!"{n.replacePrefix `LeanGtk.Spec .anonymous}\t{" ".intercalate words}"
  if count == 0 then
    IO.eprintln "error: no PRIMARY statement under LeanGtk/Spec"
    bad := true
  for l in lines.qsort (· < ·) do IO.println l
  IO.eprintln s!"launches: {lines.size} of {count} PRIMARY statements mention a launch"
  return if bad then 1 else 0
