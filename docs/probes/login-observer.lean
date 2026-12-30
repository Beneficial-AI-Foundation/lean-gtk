import Lean
import LeanGtk.App.Embed
import LeanGtk.Driver.Run
import LeanGtk.Driver.Wayland
import LeanGtk.Driver.Win
import LeanGtk.Driver.Mac

/-! # Who reads the validated events and the messages of a turn (Plan.md §4.9 X-6, docs/login-observer.md)

`LoginObserver` leaves out the events of an output, and of the messages it keeps only their number. That is right
only if no driver looks at them. The drivers are IO code, so this is a check and not a theorem. It goes through
every definition of the library that is no statement and no proof, the bodies of `partial` and `opaque`
ones too, and lists those that read `events` or `processed` of an output. To copy the field into the same field of a new
output does not count.

The list must be exactly the one below, which gives a reason for each. A new reader fails the check, and so
does one that is gone. The controls at the end plant readers of all kinds and check that they are found.

**Not checked.** What the host of an embedded program does with an output, and code outside this library.
Check with `lake env lean docs/probes/login-observer.lean` after `lake build`. -/

open Lean Meta

namespace ObserverProbe

/-- One field of a structure. -/
structure Field where
  type : Name
  field : Name
  index : Nat
  params : Nat
  /-- The matchers that take the field out of the record. Several functions can share one, so it is the use
  that counts. -/
  matchers : NameSet := {}

/-- The record under a reading of the field. -/
def Field.record? (f : Field) (e : Expr) : Option Expr :=
  match e with
  | .proj t i x => if t == f.type && i == f.index then some x else none
  | _ => if e.isAppOf (f.type ++ f.field) then some (e.getAppArgs.getD f.params (.bvar 0)) else none

/-- Whether the expression reads the field. Taking the whole record apart is a reading. -/
partial def Field.reads (f : Field) (e : Expr) : StateM (Std.HashSet Expr) Bool := do
  if (← get).contains e then return false
  modify (·.insert e)
  if (f.record? e).isSome then return true
  if let .const n _ := e.getAppFn then
    if f.matchers.contains n then return true
    if [`casesOn,`rec,`recOn].any fun n => e.isAppOf (f.type ++ n) then return true
  if e.isAppOf (f.type ++ `mk) then
    for (x,i) in e.getAppArgs.zipIdx do
      let copied := if i == f.params + f.index then f.record? x else none
      if ← f.reads (copied.getD x) then return true
    return false
  match e with
  | .app g x => return (← f.reads g) || (← f.reads x)
  | .lam _ t b _ | .forallE _ t b _ => return (← f.reads t) || (← f.reads b)
  | .letE _ t v b _ => return (← f.reads t) || (← f.reads v) || (← f.reads b)
  | .mdata _ b | .proj _ _ b => f.reads b
  | _ => return false

def field (type name : Name) : MetaM Field := do
  let some info := getStructureInfo? (← getEnv) type | throwError "no structure {type}"
  let some index := info.fieldNames.idxOf? name | throwError "no field {type}.{name}"
  let some (.inductInfo i) := (← getEnv).find? type | throwError "no type {type}"
  return {type,field := name,index,params := i.numParams}

/-- The body of code. Proofs and definitions of propositions do not run. -/
def body? (c : ConstantInfo) : MetaM (Option Expr) := do
  let some value := (match c with
    | .defnInfo d => some d.value
    | .opaqueInfo d => some d.value
    | _ => none) | return none
  if ← forallTelescope c.type fun _ t => pure t.isProp then return none
  if ← isProp c.type then return none
  return some value

/-- What Lean makes for every type by itself. Code that uses one of these for an output is found by its own body. -/
def generated (n : Name) : Bool :=
  match n with
  | .str _ s => ["casesOn","recOn","noConfusion","noConfusionType","_sizeOf_1"].contains s
  | _ => false

/-- The library without statements and proofs. -/
def code (n : Name) : MetaM Bool := do
  let env ← getEnv
  let some i := env.getModuleIdxFor? n | return false
  let some m := env.header.moduleNames[i.toNat]? | return false
  return (`LeanGtk).isPrefixOf m && !(`LeanGtk.Spec).isPrefixOf m && !(`LeanGtk.Proofs).isPrefixOf m

/-- The allowed readers, by the name that the user wrote. -/
def allowed : List ((Name × Name) × List Name) :=
  -- The projections themselves are in each list.
  [((`LeanGtk.Windows.Output,`events),[
      `LeanGtk.Windows.Output.events,
      -- `Capability.windows` lists the classes of an output. It takes it apart and does not use this field.
      `LeanGtk.Capability.windows,
      -- Two functions that only statements use.
      `LeanGtk.Windows.Restricted.Scoped.budgetEvents,`LeanGtk.X11.Multi.ScopedTrail.told]),
    ((`LeanGtk.HostOutput,`events),[`LeanGtk.HostOutput.events,`LeanGtk.Capability.host]),
    ((`LeanGtk.Windows.Output,`processed),[
      `LeanGtk.Windows.Output.processed,`LeanGtk.Capability.windows,
      -- The X11 loop asks whether there was any message, to refresh the accessibility trees (`only_whether`).
      `LeanGtk.Driver.Loop.State.sent,`LeanGtk.Driver.Loop.Service.gather]),
    ((`LeanGtk.HostOutput,`processed),[
      `LeanGtk.HostOutput.processed,`LeanGtk.Capability.host,
      -- Wayland gives the messages to `Config.controls` of the host, if it has one. The second is its model.
      `LeanGtk.Wayland.Backend.settle,`LeanGtk.Wayland.Backend.History.beforeServe])]

/-- The definitions among these that read the field, matchers and generated ones aside. -/
def readers (f : Field) (constants : List (Name × ConstantInfo)) (ok : Name → MetaM Bool) : MetaM (List Name) := do
  let env ← getEnv
  let mut matchers : NameSet := {}
  for (n,c) in env.constants.map₁.toList ++ constants do
    if isMatcherCore env n then
      if let some value := c.value? then
        if (f.reads value).run' {} |>.run then matchers := matchers.insert n
  let f := {f with matchers}
  let mut found := []
  for (n,c) in constants do
    if generated n || isMatcherCore env n || !(← ok n) then continue
    let some value ← body? c | continue
    if (f.reads value).run' {} |>.run then found := privateToUserName n :: found
  return found

-- This goes through the whole library, so the usual limit would only measure how large it is.
set_option maxHeartbeats 0 in
run_meta do
  for ((type,name),expected) in allowed do
    let found ← readers (← field type name) (← getEnv).constants.map₁.toList code
    let new := found.filter (!expected.contains ·)
    let gone := expected.filter (!found.contains ·)
    unless new.isEmpty do throwError "{type}.{name} has readers that docs/login-observer.md does not know: {new}"
    unless gone.isEmpty do throwError "{type}.{name} is not read any more by {gone}"

/-! ## The X11 loop asks only whether there was a message -/

open LeanGtk in
/-- Other messages in equal number make no difference for the service state. -/
theorem only_whether {β σ μ ε : Type} (b : Driver.Loop.Service β σ μ ε) (out : X11.Multi.Output μ ε)
    (f : WindowRoster.Owner × μ → WindowRoster.Owner × μ) :
    b.gather {out with outputs := out.outputs.map fun o => {o with processed := o.processed.map f}} = b.gather out := by
  simp [Driver.Loop.Service.gather,List.flatMap_map]

/-! ## Controls: planted readers are found, and a copy is none -/

open LeanGtk Windows

def direct (o : Windows.Output Nat Empty) : Nat := o.events.length
def matched : Windows.Output Nat Empty → Nat
  | {events,..} => events.length
/-- It shares the matcher of the one before. -/
def again : Windows.Output Nat Empty → Nat
  | {events,..} => events.length
def inside (os : Array (Windows.Output Nat Empty)) : IO Unit := do
  for o in os do
    if let some x := o.events.head? then IO.println s!"{x.1 == x.1}"
partial def endless (o : Windows.Output Nat Empty) (n : Nat) : Nat :=
  if n == o.events.length then n else endless o (n+1)
/-- It hides the events in another field of the same type of record. -/
def moved (o : Windows.Output Nat Empty) : Windows.Output Nat Empty :=
  {o with processed := o.events.map fun x => (x.1,0)}
def copied (o : Windows.Output Nat Empty) : Windows.Output Nat Empty := {o with exit := none}
def other (o : Windows.Output Nat Empty) : Nat := o.added.length

run_meta do
  let found ← readers (← field `LeanGtk.Windows.Output `events) (← getEnv).constants.map₂.toList fun _ => pure true
  -- Also the code that Lean splits off from a function.
  let reads (n : Name) := found.any n.isPrefixOf
  for n in [``direct,``matched,``again,``inside,``endless,``moved] do
    unless reads n do throwError "the planted reader {n} is not found"
  for n in [``copied,``other] do
    if reads n then throwError "{n} is no reader"

end ObserverProbe
