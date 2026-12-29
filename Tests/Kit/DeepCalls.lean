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
  let env ← getEnv
  let roots := roots.getElems.map (·.getId)
  let mut table : Std.HashMap Name (Array (Name × Bool)) := {}
  for name in env.header.moduleNames, i in [0:env.header.moduleNames.size] do
    if roots.any (·.isPrefixOf name) then
      for d in declMapExt.getModuleIREntries env i do
        if let .fdecl (f := f) (body := b) .. := d then table := table.insert f (calls b #[])
  let mut found : Array String := #[]
  for (f,cs) in table.toArray do
    let mut seen : Std.HashSet Name := {}
    let mut todo := (cs.filter fun (g,tail) => !(tail && g == f)).toList.map (·.1)
    let mut deep := false
    while !todo.isEmpty do
      let g := todo.head!
      todo := todo.tail!
      if g == f then
        deep := true
        break
      if seen.contains g then continue
      seen := seen.insert g
      for (h,_) in table.getD g #[] do
        if table.contains h && !seen.contains h then todo := h :: todo
    if deep && !found.contains (source f) then found := found.push (source f)
  return toExpr (table.size,(found.qsort (· < ·)).toList)

end Tests.Kit
