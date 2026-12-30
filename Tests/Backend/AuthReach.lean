import Lean
import LeanGtk.App.Login
import LeanGtk.Driver.Authentication
import Tests.Kit.Suite

/-! # No way from the service to a password field (Plan.md §4.11 C-1, C-5, review/PLAN.md §5, row 5c)

There is no fallback: when nobody can be asked, the toolkit does not ask for a password itself. This file walks, while
it is compiled, through all code that the modules of trusted authentication can run, and lists what of it is a
widget, a view, a window's text editing or a secret. The list must be empty. The control walks from
`App/Login.lean`, which has a password field. -/

namespace Tests.Backend.AuthReach
open Lean Elab Term

private def moduleOf (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?).getD .anonymous

private def code? : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

/-- Everything that the code of these constants can run, in the modules of the toolkit. -/
private partial def reach (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n || !(`LeanGtk).isPrefixOf (moduleOf env n) then return
  modify (·.insert n)
  let some value := (env.find? n).bind code? | return
  for m in value.getUsedConstants do reach env m
  reach env (n ++ `_unsafe_rec)

/-- The modules where the user can type something, or see something. -/
private def forbidden (m : Name) : Bool :=
  [`LeanGtk.Widgets,`LeanGtk.View,`LeanGtk.Style,`LeanGtk.Driver.Wayland,`LeanGtk.App.Editor,`LeanGtk.App.Login].any (·.isPrefixOf m)

/-- `(constants, modules beyond the line)` of the walk from every constant of these modules. -/
elab "walk% " "[" from_:ident,* "]" : term => do
  let env ← getEnv
  let from_ := from_.getElems.map (·.getId)
  let mut seen : NameSet := {}
  for h : i in [0:env.header.moduleNames.size] do
    unless from_.contains env.header.moduleNames[i] do continue
    let some data := env.header.moduleData[i]? | continue
    for n in data.constNames do seen := ((reach env n).run seen).2
  let mut found : NameSet := {}
  for n in seen.toList do
    let m := moduleOf env n
    if forbidden m then found := found.insert m
  return toExpr (seen.toList.length,found.toList.map toString)

private def service : Nat × List String := walk% [LeanGtk.App.Authentication,LeanGtk.Backend.Authentication.Polkit,
  LeanGtk.Backend.Authentication.Compositor,LeanGtk.Backend.Authentication.Link,
  LeanGtk.Backend.Authentication.Desk,LeanGtk.Driver.Authentication]

private def login : Nat × List String := walk% [LeanGtk.App.Login]

/-- The walk from the service, and that from a program with a password field. -/
def suite : Suite where
  name := "backend.auth-reach"
  run := do
    let a ← expect s!"the code of the service reaches {service.1} constants and no widget ({service.2})"
      (service.1 > 500 && service.2.isEmpty)
    let b ← expect s!"the control finds the password field of the login window ({login.2.length})"
      (login.2.contains "LeanGtk.Widgets.SecureField")
    -- Whoever can put a socket at one of these places can answer for polkit. No other test of the gate uses them.
    let c ← expect "the buses of the system and of the user are where only root and this user can put a socket"
      (LeanGtk.Driver.Authentication.systemPath == "unix:path=/run/dbus/system_bus_socket" &&
        LeanGtk.Driver.Authentication.sessionPath 1000 == "unix:path=/run/user/1000/bus")
    return a+b+c

end Tests.Backend.AuthReach
