import Lean
import LeanGtk
import LeanGtk.Driver.Mac
import LeanGtk.Driver.MacAudio
import LeanGtk.Driver.Wayland

/-! # Public declarations of the 0.9 import surface (Plan.md §5, §7 phase 14)

Use scripts/check-api.sh after building. Elaboration loads the same environment
as a consumer. Print only on request to avoid flooding interactive editors.
-/

open Lean

private def inventory (env : Environment) : Elab.Command.CommandElabM String := do
  let mut groups : Array (String × Array String) := #[]
  let mut count := 0
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless (`LeanGtk).isPrefixOf m do continue
    let some md := env.header.moduleData[i]? | throwError "no module data for {m}"
    let mut names := #[]
    for n in md.constNames do
      if n.isInternalDetail || !Meta.allowCompletion env n then continue
      if (← findDeclarationRangesCore? n).isNone then continue
      names := names.push n.toString
    unless names.isEmpty do
      count := count + names.size
      groups := groups.push (m.toString, names.qsort (· < ·))
  let mut aliases := #[]
  for (a,targets) in (getAliasState env).toList do
    if (`LeanGtk).isPrefixOf a then
      for t in targets do aliases := aliases.push s!"{a} → {t}"
  let mut lines := #["## Export inventory", "",
    s!"{count} declarations in {groups.size} modules and {aliases.size} export aliases.",
    "", "### Aliases", "", "```text"]
  lines := lines ++ aliases.qsort (· < ·) ++ #["```"]
  for (m,names) in groups.qsort (·.1 < ·.1) do
    lines := lines ++ #["", s!"### `{m}`", "", "```text"] ++ names ++ #["```"]
  return String.intercalate "\n" lines.toList

run_cmd do
  if (← IO.getEnv "LGTK_API_INVENTORY") == some "1" then
    IO.println (← inventory (← getEnv))
