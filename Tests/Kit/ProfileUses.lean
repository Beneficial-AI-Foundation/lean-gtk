import Lean

/-! # Which modules know a restricted profile (Plan.md §4.11 C-1, review/PLAN.md §2c)

A driver that took a profile and ignored it would look restricted and be none. `profileUses` reads the
compiled declarations, so a new entry point, a renamed parameter and a use inside a body are all found. -/

namespace Tests.Kit
open Lean Elab Term

/-- Declarations of the restricted mode: the profile, its sessions, and the grants of the clipboard. -/
private def restricted (n : Name) : Bool :=
  (`LeanGtk.Windows.Restricted).isPrefixOf n || (`LeanGtk.Clipboard.Permissions).isPrefixOf n

/-- `profileUses% [A, B]` is the number of modules `A`, `A.…`, `B`, `B.…` that this file imports, and the
sorted names of their declarations that mention the restricted mode in a type or a body. -/
elab "profileUses% " "[" roots:ident,* "]" : term => do
  let env ← getEnv
  let roots := roots.getElems.map (·.getId)
  let mut modules := 0
  let mut found : Array String := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    if roots.any (·.isPrefixOf name) then
      modules := modules + 1
      for info in data.constants do
        let used := info.type.getUsedConstants ++ ((info.value? (allowOpaque := true)).map
          Expr.getUsedConstants).getD #[]
        if used.any restricted then found := found.push (toString (privateToUserName info.name))
  let names := found.qsort (· < ·)
  return toExpr (modules,names.toList)

end Tests.Kit
