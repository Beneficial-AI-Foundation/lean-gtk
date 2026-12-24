import Lean
import LeanGtk
import LeanGtk.Driver.Mac
import LeanGtk.Driver.MacAudio
import LeanGtk.Driver.Wayland

/-! # Declarations for the API pages (Plan.md §5)

`scripts/gen-api-docs.py` runs this file and writes `docs/api/`. Elaboration loads the same
environment as an application. With `LGTK_API_DOCS=1` it prints one JSON object for each public
declaration of the toolkit that is neither a theorem nor an instance, with its signature,
docstring, fields and constructors. The script decides which of them get a page.
-/

open Lean Meta

private def oneLine (s : String) : String :=
  " ".intercalate ((s.split (·.isWhitespace)).toList.map (·.toString) |>.filter (!·.isEmpty))

private def render (f : Format) : String := oneLine (f.pretty 100000)

private def docOf (env : Environment) (n : Name) : CoreM Json := do
  return match ← findDocString? env n with
    | some d => .str d.trimAscii.toString
    | none => .null

private def signature (n : Name) : MetaM String := do
  return render (← PrettyPrinter.ppSignature n).fmt

/-- Types and default values of the fields, with the parameters and earlier fields in scope. -/
private def fields (env : Environment) (s : Name) : MetaM (Array Json) := do
  let some (.inductInfo ind) := env.find? s | return #[]
  forallBoundedTelescope ind.type ind.numParams fun params _ => do
    let self := mkAppN (.const s (ind.levelParams.map mkLevelParam)) params
    withLocalDeclD `self self fun x => do
      let mut out := #[]
      for f in getStructureFieldsFlattened env s false do
        let some proj := (← observing? (mkProjection x f)) | continue
        let type ← inferType proj
        let hidden := ((getProjFnForField? env s f).map (isPrivateName ·)).getD false
        let mut default : Json := .null
        if let some fn := getEffectiveDefaultFnForField? env s f then
          if let some value ← observing? (do
              let some (_,v) ← instantiateStructDefaultValueFn? (m := MetaM) fn
                  (some (ind.levelParams.map mkLevelParam)) params
                  (fun g => (some <$> mkProjection x g) <|> pure none)
                | throwError "no default"
              return v) then
            default := .str (render (← ppExpr value))
        let owner := (findField? env s f).getD s
        let doc ← match getFieldInfo? env owner f with
          | some i => docOf env i.projFn
          | none => pure .null
        out := out.push <| Json.mkObj [
          ("name",.str f.toString),("type",.str (render (← ppExpr type))),
          ("proof",.bool (← isProp type)),("private",.bool hidden),
          ("from",.str owner.toString),("default",default),("doc",doc)]
      return out

private def constructors (env : Environment) (ind : InductiveVal) : MetaM (Array Json) :=
  ind.ctors.toArray.mapM fun c => do
    let info ← getConstInfo c
    let text ← forallBoundedTelescope info.type ind.numParams fun _ body =>
      forallTelescope body fun xs _ => do
        let mut parts := #[]
        for x in xs do
          let d ← x.fvarId!.getDecl
          let ty := d.type
          let shown := match ty.getOptParamDefault? with
            | some v => (ty.appFn!.appArg!,some v)
            | none => (ty,none)
          let mut s := s!"{d.userName.eraseMacroScopes} : {render (← ppExpr shown.1)}"
          if let some v := shown.2 then s := s ++ s!" := {render (← ppExpr v)}"
          parts := parts.push (if d.binderInfo.isExplicit then s!"({s})" else s!"\{{s}}")
        return " ".intercalate parts.toList
    return Json.mkObj [("name",.str (c.replacePrefix ind.name .anonymous).toString),
      ("args",.str text),("doc",← docOf env c)]

private def describe (env : Environment) (module n : Name) : MetaM (Option Json) := do
  let some info := env.find? n | return none
  if isInstanceCore env n || isInstanceCore env n.getPrefix || (← isProp info.type) || env.isProjectionFn n then return none
  let base := fun (kind : String) => do
    return [("module",Json.str module.toString),("name",.str n.toString),("kind",.str kind),
      ("line",toJson (((← findDeclarationRanges? n).map (·.range.pos.line)).getD 0)),
      ("signature",.str (← signature n)),("doc",← docOf env n)]
  match info with
  | .inductInfo ind =>
    if isStructure env n then
      let kind := if isClass env n then "class" else "structure"
      return some (Json.mkObj ((← base kind) ++ [("fields",.arr (← fields env n))]))
    return some (Json.mkObj ((← base "inductive") ++ [("constructors",.arr (← constructors env ind))]))
  | .defnInfo d =>
    let syntaxDef := d.type.isConstOf ``ParserDescr || d.type.isConstOf ``TrailingParserDescr
    let reducible := (← getReducibilityStatus n) == .reducible
    let value ← if reducible && !syntaxDef then
        lambdaTelescope d.value fun _ b => return Json.str (render (← ppExpr b))
      else pure .null
    let proposition ← forallTelescope d.type fun _ b => return b.isProp
    let kind := if syntaxDef then "syntax" else if reducible then "abbrev" else "def"
    return some (Json.mkObj ((← base kind) ++ [("value",value),("proposition",.bool proposition)]))
  | .opaqueInfo _ => return some (Json.mkObj (← base "opaque"))
  | _ => return none

private def dump : MetaM Unit := do
  let env ← getEnv
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless (`LeanGtk).isPrefixOf m do continue
    if (`LeanGtk.Proofs).isPrefixOf m || (`LeanGtk.Spec).isPrefixOf m then continue
    let some md := env.header.moduleData[i]? | throwError "no module data for {m}"
    for n in md.constNames do
      if n.isInternalDetail || !allowCompletion env n then continue
      if (← findDeclarationRangesCore? n).isNone then continue
      if let some (.ctorInfo _) := env.find? n then continue
      if let some j ← describe env m n then IO.println j.compress
  for (a,targets) in (getAliasState env).toList do
    if (`LeanGtk).isPrefixOf a then
      for t in targets do
        IO.println (Json.mkObj [("alias",.str a.toString),("target",.str t.toString)]).compress

set_option pp.fieldNotation.generalized true in
set_option maxHeartbeats 0 in
run_meta do
  if (← IO.getEnv "LGTK_API_DOCS") == some "1" then
    withTheReader Core.Context (fun c => {c with
      currNamespace := `LeanGtk, openDecls := [.simple `LeanGtk []]}) dump
