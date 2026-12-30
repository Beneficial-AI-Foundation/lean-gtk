import Lean

/-! # Functions that use stack for each round (Plan.md §4.1 S-4, §6.3, review/PLAN.md §7c)

A loop whose calls are all tail calls runs in constant stack. Whether a call is one depends on what the compiler
makes of the source: a loop written with a monad, a `foldr` of the library or a mutual definition can hide a
call that is not. `deepCalls` reads the compiled declarations, so nothing has to be listed by hand. -/

namespace Tests.Kit
open Lean Elab Term IR

-- The functions that a body calls, and whether the call is its last action.
private partial def calls (body : FnBody) (acc : Array (Name × Bool)) : Array (Name × Bool) :=
  match body with
  | .vdecl x _ e rest =>
    let acc := match e with
      | .fap f _ => acc.push (f,match rest with | .ret (.var y) => x == y | _ => false)
      | .pap f _ => acc.push (f,false)
      | _ => acc
    calls rest acc
  | .jdecl _ _ v rest => calls rest (calls v acc)
  | .case _ _ _ alts => alts.foldl (fun a c => calls c.body a) acc
  | .set _ _ _ r | .uset _ _ _ r | .sset _ _ _ _ _ r | .inc _ _ _ _ r | .dec _ _ _ _ r | .del _ r => calls r acc
  | _ => acc

private def Table := Std.HashMap Name (Array (Name × Bool))

private def Table.read (env : Environment) (wanted : Name → Bool) : Table := Id.run do
  let mut table : Std.HashMap Name (Array (Name × Bool)) := {}
  for name in env.header.moduleNames, i in [0:env.header.moduleNames.size] do
    if wanted name then
      for d in declMapExt.getModuleIREntries env i do
        if let .fdecl (f := f) (body := b) .. := d then table := table.insert f (calls b #[])
  return table

-- Whether `f` reaches itself other than by a call that is its last action.
private def Table.deep (table : Table) (f : Name) (cs : Array (Name × Bool)) : Bool := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := (cs.filter fun (g,tail) => !(tail && g == f)).toList.map (·.1)
  while !todo.isEmpty do
    let g := todo.head!
    todo := todo.tail!
    if g == f then return true
    if seen.contains g then continue
    seen := seen.insert g
    for (h,_) in Std.HashMap.getD table g #[] do
      if Std.HashMap.contains table h && !seen.contains h then todo := h :: todo
  return false

-- `f` for a function and its variants, and `f` for a library loop that was specialized for it.
private def source (n : Name) : String :=
  let parts := (toString n).splitOn "._at_."
  let own := parts.getLast!
  let own := (own.splitOn "._redArg").head!
  let own := (own.splitOn "._lam_").head!
  let own := (own.splitOn ".spec_").head!
  let own := match own.splitOn ".0." with
    | [_] => own
    | xs => xs.getLast!
  if own.startsWith "LeanGtk." then (own.drop 8).toString else own

/-- `deepCalls% [A, B]` are the functions of the modules `A`, `A.…`, `B`, `B.…` that call themselves, directly or
through other functions of these modules, where the call is not the last action. The first number counts all
functions that were read. A tail call to another function of a cycle counts as deep too. -/
elab "deepCalls% " "[" roots:ident,* "]" : term => do
  let roots := roots.getElems.map (·.getId)
  let table := Table.read (← getEnv) fun name => roots.any (·.isPrefixOf name)
  let mut found : Array String := #[]
  for (f,cs) in Std.HashMap.toArray table do
    if table.deep f cs && !found.contains (source f) then found := found.push (source f)
  return toExpr (Std.HashMap.size table,(found.qsort (· < ·)).toList)

/-- `libraryCalls% [A, B]` are the precompiled functions of Lean's library that use stack for each round and that the
modules `A`, `A.…`, `B`, `B.…` reach. `deepCalls%` does not see them, because the library was compiled before. A
library loop that takes a monad as an argument is listed too: how much stack it uses depends on the monad. -/
elab "libraryCalls% " "[" roots:ident,* "]" : term => do
  let env ← getEnv
  let roots := roots.getElems.map (·.getId)
  let library := Table.read env fun name => (`Init).isPrefixOf name || (`Std).isPrefixOf name
  let own := Table.read env fun name => roots.any (·.isPrefixOf name)
  let mut seen : Std.HashSet Name := {}
  let mut todo := (Std.HashMap.toList own).flatMap fun (_,cs) => cs.toList.map (·.1)
  let mut found : Array String := #[]
  while !todo.isEmpty do
    let f := todo.head!
    todo := todo.tail!
    -- The library functions under `Lean` belong to the syntax of notations.
    if seen.contains f || (`Lean).isPrefixOf f then continue
    seen := seen.insert f
    if let some cs := Std.HashMap.get? library f then
      todo := cs.toList.map (·.1) ++ todo
      if library.deep f cs && !found.contains (source f) then found := found.push (source f)
  return toExpr (found.qsort (· < ·)).toList

/-- `modulesRead% [A, B]` are the modules `A`, `A.…`, `B`, `B.…` that this file imports, directly or not. Only these
are read above. A suite compares them with the files, so that a new module cannot stay unread. -/
elab "modulesRead% " "[" roots:ident,* "]" : term => do
  let roots := roots.getElems.map (·.getId)
  let names := (← getEnv).header.moduleNames.filter fun name => roots.any (·.isPrefixOf name)
  return toExpr ((names.map toString).qsort (· < ·)).toList

/-- `tailLoops% [A, B]` are the functions of these modules whose compiled code calls itself directly and only as the
last action. The compiler makes a jump of such a call. So the function runs in constant stack for as many rounds as
there are, also for ever. A function that calls itself through a closure as well is in both lists: here because of
its loop, and in `deepCalls%` because of the other call. -/
elab "tailLoops% " "[" roots:ident,* "]" : term => do
  let roots := roots.getElems.map (·.getId)
  let table := Table.read (← getEnv) fun name => roots.any (·.isPrefixOf name)
  let mut found : Array String := #[]
  for (f,cs) in Std.HashMap.toArray table do
    let own := cs.filter (·.1 == f)
    if !own.isEmpty && own.all (·.2) && !found.contains (source f) then found := found.push (source f)
  return toExpr (found.qsort (· < ·)).toList

end Tests.Kit
