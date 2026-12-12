import Lean
import LeanGtk.Core.Storable

/-!
# `deriving Storable`

Plan.md §5.3 ("the state type needs `Storable` (derivable)"), task 1.9. It lives in `Dev/`, outside
the verified tree, because registering a handler (`initialize`) and elaborating commands are
effects the environment scan forbids there; the verified tree never imports it, but every proof
it generates is still checked by the kernel. A deriving handler for
`LeanGtk.Storable`, for two shapes of type:

* **structures** without parameters: encoded as a `Value.record` with one field per structure
  field (in declaration order, named after the field); decoded by looking each field up by
  name (`Storable.decodeField`), so a stored record whose fields were reordered still decodes
  and extra fields are ignored. A structure that `extends` a parent stores the parent as a
  nested record under the field `toParent` (the parent needs `Storable` too);
* **enumerations** (inductive types without parameters or indices whose constructors all have
  no fields): constructor `c` is encoded as `Value.variant "c" Value.unit`.

For a type `T` the handler adds `T.storableEncode`, `T.storableDecode`, the theorem
`T.storableDecode_encode` (the round-trip law, proved by `cases` and `simp`/`rfl`, so every
derived instance carries a checked proof) and the instance. Every field type of a structure
needs a `Storable` instance. Types with parameters, indices or constructors with fields
(other than structures) are rejected with an error.

This file is elaborator code: it runs when a client module is compiled and adds nothing but
the definitions above to the client's environment. The handler is registered by an
`initialize` declaration, which Lean runs when a module importing this one is elaborated.
-/

namespace LeanGtk.StorableDerive

open Lean Elab Command Meta

/-- The `Value` tag of a constructor: its last name component. -/
def ctorTag (ctor : Name) : String :=
  match ctor with
  | .str _ s => s
  | _ => ctor.toString

/-- Commands deriving `Storable` for the structure `declName` with fields `fields`. -/
def mkStructCmds (declName : Name) (fields : Array Name) : CommandElabM (Array Syntax) := do
  let tyId := mkIdent declName
  let encId := mkIdent (`_root_ ++ declName ++ `storableEncode)
  let decId := mkIdent (`_root_ ++ declName ++ `storableDecode)
  let thmId := mkIdent (`_root_ ++ declName ++ `storableDecode_encode)
  let fieldIds := fields.map mkIdent
  let litNames := fields.map (fun f => Syntax.mkStrLit f.toString)
  let locals := (List.range fields.size).toArray.map (fun i => mkIdent (Name.mkSimple s!"f{i}"))
  -- Encoder: a record with one entry per field.
  let x := mkIdent `x
  let entries ← (fieldIds.zip litNames).mapM fun (f, n) =>
    `(term| ($n, LeanGtk.Storable.encode ($x).$f:ident))
  let encCmd ← `(command|
    /-- Encodes a value as a record (derived by `deriving Storable`). -/
    def $encId ($x : $tyId) : LeanGtk.Value := LeanGtk.Value.record [$entries,*])
  -- Decoder: look every field up by name, then build the structure.
  let fs := mkIdent `fs
  let mut body ← `(term| some { $[$fieldIds:ident := $locals:term],* })
  for (l, n) in (locals.zip litNames).reverse do
    body ← `(term| Option.bind (LeanGtk.Storable.decodeField $fs $n) (fun $l => $body))
  let v := mkIdent `v
  let decCmd ← `(command|
    /-- Decodes a record written by the derived encoder (derived by `deriving Storable`). -/
    def $decId ($v : LeanGtk.Value) : Option $tyId :=
      match $v:ident with
      | LeanGtk.Value.record $fs => $body
      | _ => none)
  let thmCmd ← `(command|
    /-- The derived decoder inverts the derived encoder. -/
    theorem $thmId ($x : $tyId) : $decId ($encId $x) = some $x := by
      cases $x:ident
      simp [$encId:ident, $decId:ident, LeanGtk.Storable.decodeField, LeanGtk.Value.field?,
        List.lookup])
  let instCmd ← `(command|
    instance : LeanGtk.Storable $tyId := ⟨$encId, $decId, $thmId⟩)
  return #[encCmd, decCmd, thmCmd, instCmd]

/-- Commands deriving `Storable` for the enumeration `declName` with constructors `ctors`. -/
def mkEnumCmds (declName : Name) (ctors : List Name) : CommandElabM (Array Syntax) := do
  let tyId := mkIdent declName
  let encId := mkIdent (`_root_ ++ declName ++ `storableEncode)
  let decId := mkIdent (`_root_ ++ declName ++ `storableDecode)
  let thmId := mkIdent (`_root_ ++ declName ++ `storableDecode_encode)
  let ctorsArr := ctors.toArray
  let encAlts ← ctorsArr.mapM fun c => do
    let lit := Syntax.mkStrLit (ctorTag c)
    `(Lean.Parser.Term.matchAltExpr| | $(mkIdent c):ident => LeanGtk.Value.variant $lit LeanGtk.Value.unit)
  let decAlts ← ctorsArr.mapM fun c => do
    let lit := Syntax.mkStrLit (ctorTag c)
    `(Lean.Parser.Term.matchAltExpr| | LeanGtk.Value.variant $lit LeanGtk.Value.unit => some $(mkIdent c):ident)
  let x := mkIdent `x
  let v := mkIdent `v
  let encCmd ← `(command|
    /-- Encodes a constructor as a variant with payload `unit` (derived by `deriving Storable`). -/
    def $encId ($x : $tyId) : LeanGtk.Value :=
      match $x:ident with
      $encAlts:matchAlt*)
  let decCmd ← `(command|
    /-- Decodes a variant written by the derived encoder (derived by `deriving Storable`). -/
    def $decId ($v : LeanGtk.Value) : Option $tyId :=
      match $v:ident with
      $decAlts:matchAlt*
      | _ => none)
  let thmCmd ← `(command|
    /-- The derived decoder inverts the derived encoder. -/
    theorem $thmId ($x : $tyId) : $decId ($encId $x) = some $x := by
      cases $x:ident <;> rfl)
  let instCmd ← `(command|
    instance : LeanGtk.Storable $tyId := ⟨$encId, $decId, $thmId⟩)
  return #[encCmd, decCmd, thmCmd, instCmd]

/-- Commands deriving `Storable` for `declName`, or an error naming the unsupported shape. -/
def mkCmds (declName : Name) : CommandElabM (Array Syntax) := do
  let env ← getEnv
  let some (.inductInfo ind) := env.find? declName
    | throwError "deriving Storable: `{declName}` is not an inductive type"
  if ind.numParams != 0 || ind.numIndices != 0 then
    throwError "deriving Storable: `{declName}` has parameters or indices (not supported)"
  if isStructure env declName then
    let fields := getStructureFields env declName
    mkStructCmds declName fields
  else
    let mut ok := true
    for c in ind.ctors do
      if let some (.ctorInfo ci) := env.find? c then
        if ci.numFields != 0 then ok := false
      else ok := false
    if ok && !ind.isRec then
      mkEnumCmds declName ind.ctors
    else
      throwError "deriving Storable: `{declName}` is neither a structure nor an enumeration"

/-- The deriving handler: derives `Storable` for every type in `declNames`. -/
def handler (declNames : Array Name) : CommandElabM Bool := do
  for declName in declNames do
    let cmds ← mkCmds declName
    for cmd in cmds do
      elabCommand cmd
  return true

initialize
  Lean.Elab.registerDerivingHandler ``LeanGtk.Storable handler

end LeanGtk.StorableDerive
