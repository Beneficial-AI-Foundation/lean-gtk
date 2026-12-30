import Lean
open Lean

/-!
# Environment scan and capability scan (task 0.3; Plan.md §4.1 S-1, S-2, §4.11 C-0, §6.2)

Ported from safe-pdf `scripts/envscan.lean` (MIT, same organisation), commit
17ee5870c85d53182e8fcacd99195873e75b8221: the strict-module scan and the `--caps` capability
scan; the reach guard (`--reach`) is safe-pdf specific and was not ported. This file is outside
the library and is never imported. It reads the built `.olean`s and never builds: run
`lake build` (and `lake build tests`) first. `scripts/check-hygiene.sh` refuses stale `.olean`s
with `lake build --no-build` before calling it.

## Environment scan

    lake env lean --run scripts/envscan.lean [--proofs PREFIX] [--also MODULE]... MODULE...

`--args-from FILE` stands for the arguments in FILE, one on each line. The verified tree has more
modules than a Windows command line can hold (32,767 characters).

`MODULE...` are the verified-tree modules (`python3 -I scripts/hygiene.py modules`: everything
under `LeanGtk/` except `Driver/`, `Dev/` and the umbrella `LeanGtk`). The scan imports them
(and the `--also` modules) and inspects **every constant declared in each module** (the
module's `constNames`: definitions, theorems, inductives, constructors, recursors and every
auxiliary constant the elaborator or compiler added: `match_n`, `_proof_n`, `eq_def`,
`_unsafe_rec`, `ctorIdx._impl`, private names, instances). In the verified tree:

* **axioms** (S-1, S-2): the axioms a constant depends on lie within `propext`,
  `Classical.choice`, `Quot.sound`. This rejects `sorryAx` (also a `sorry` hidden in an
  auxiliary, e.g. `decreasing_by sorry`), `Lean.ofReduceBool`/`Lean.trustCompiler`
  (`native_decide`, `bv_decide`) and any user axiom. Theorems in modules under `--proofs`
  (default `LeanGtk.Proofs`) are counted and reported separately as the **axiom gate** (S-2);
  the rule is the same for every constant of the verified tree.
* no `axiom` declaration;
* no `@[extern]`;
* no `@[implemented_by]`, except `T.ctorIdx` implemented by the generated `T.ctorIdx._impl`;
* no `partial`: an opaque constant `f` with a twin `f._unsafe_rec`;
* no `unsafe` or partial-safety constant, except two compiler-generated kinds:
  - `T.ctorIdx._impl` (unsafe), when `T.ctorIdx` is implemented by it;
  - `f._unsafe_rec` (safety `partial`) when `f` is a **safe definition** (`defnInfo`, not
    opaque): this is how Lean 4.36 compiles a terminating well-founded definition (`f` itself
    is checked by the kernel; the twin is its code). A twin whose base is opaque is a `partial
    def` and reported at the base; a hand-written `unsafe def f._unsafe_rec` (safety `unsafe`)
    is reported as unsafe. Twin bodies are scanned like every other constant (axioms, IO).
* no `IO` (S-1): no constant whose type, or whose definition/opaque value, mentions `IO`,
  `BaseIO`, `EIO` or `IO.RealWorld`, or references `unsafeBaseIO`/`unsafeEIO`/`unsafeIO`.

* no use of a **private constructor** of another module in a definition. The compiler refuses the
  notations and the name, but it accepts the tactic `constructor` and a structure that `extends`
  the type (Lean 4.36), so the compiler alone does not keep a value like
  `X11.Native.DisplayConnect` in the module that decides about it.

Outside the verified tree (`--also` modules and every module of the environment named
`Tests*`, under `LeanGtk`, or one of the `--also` modules) only "no `sorryAx`" (CLAUDE.md: no
`sorry` everywhere) and the rule about private constructors are checked. The second does not apply
to `Tests*`, whose fixtures make states that the library cannot reach.

Output: counts, then one line `envscan: <constant> (<module>): <what>` per violation; exit 0
(`envscan: environment scan OK`), 1 (violations) or 2 (usage, missing `.olean`).
`ENVSCAN_LIB` (optional) names an extra directory searched for `.olean`s first (the fixtures).

## Capability scan (`--caps`, C-0)

    lake env lean --run scripts/envscan.lean --caps [--exe MODULE]... [--demo MODULE]... [--host MODULE]...
        [--project PREFIX]...
        [--driver PREFIX]... [--olean-dir DIR]

`--exe` names the root module of each executable (`apps/*.lean`). **Policy:**

* A root module whose name starts with `Tests` (today `TestsMain`, `lake exe tests`, and
  `TestsSoundClient`) is a test executable: tests may do IO, so it is listed and not scanned.
* For every other executable, the scan walks the constants reachable from `main`, from every
  `initialize`/`[init]` function of a project module, and from every project constant that
  references `unsafeBaseIO`/`unsafeEIO`/`unsafeIO`. Edges: the constants a definition's or
  opaque's value mentions, the `@[implemented_by]` target, the `_unsafe_rec` twin (the code of a
  `partial` or well-founded definition). Types and proofs are not followed (erased).
* Project modules: `LeanGtk.*` and the executable roots (`--project` replaces `LeanGtk`).
  Allowed to do IO: `LeanGtk.Driver.*` (`--driver` replaces it) and the executable's root
  module itself (its `main`).
* A **violation** is a reachable constant of a project module that is neither a driver module
  nor the root, and that (a) mentions `IO`, `BaseIO`, `EIO` or `IO.RealWorld` in its type or
  value, or (b) references a capability primitive or a tainted library constant.
  Primitives (from safe-pdf, Decisions 17.1 §7 there): effectful constants under `IO.FS`,
  `IO.Process`, the `System.FilePath` IO queries, `IO.getEnv`, stdio and `IO.print*`,
  `IO.getRandomBytes`, `IO.appPath`, `IO.currentDir`, `IO.sleep`, `IO.monoMsNow`,
  `IO.monoNanosNow`, `Std.Async`, `Std.Net`, `Std.Http`, `Std.Internal.UV`; effectful
  library `@[extern]`s except refs, tasks, promises, mutexes, channels, heartbeats; every
  project `@[extern]`; `unsafeBaseIO`/`unsafeEIO`/`unsafeIO`. A library constant that reaches a
  primitive through library code is tainted (so a pure-typed library helper doing IO counts).

For shipped programs use `--demo` instead of `--exe`. The root needs an
effectful `main` to enter the driver, but even that declaration is checked
for primitive calls. DemoPixels and NesShellDemo may print measurements. NesShellDemo also samples the driver clock
and says on standard error why it has no sound. DemoSound may print its counters and say the same.
`--host` scans all declarations in the specified driver modules, including
unreferenced entry points, against the reviewed driver capability list.
Both modes include reachable Tests code because demos may reuse pure scenes.

Exit 0 clean, 1 violation, 2 usage or a root's `.olean` missing.
-/

/-! ## Shared helpers -/

/-- The axioms a top-level theorem may depend on (CLAUDE.md "Integrity rules"). -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The axiom `sorry` elaborates to (spelled as a string: the source scan bans the identifier). -/
def sorryAxName : Name := .mkSimple "sorryAx"

/-- Types whose mention is an effect (S-1, C-0). -/
def ioNames : List Name := [``IO, ``BaseIO, ``EIO, ``IO.RealWorld]

/-- Constants that run IO from a pure-typed term. -/
def unsafeIOConsts : List Name := [``unsafeBaseIO, ``unsafeEIO, ``unsafeIO]

/-- `e` mentions an effect type or an unsafe IO runner. -/
def mentionsIO (e : Expr) : Bool :=
  (e.find? fun x => x.isConst &&
    (ioNames.contains x.constName! || unsafeIOConsts.contains x.constName!)).isSome

/-- The value of a definition or opaque constant. -/
def codeValue? : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

/-- `n` is `p` or lies below `p`, component-wise, for some `p` in `ps`. -/
def under (ps : List Name) (n : Name) : Bool := ps.any (·.isPrefixOf n)

/-- The module that declares `n` (`.anonymous` if none). -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]?.getD .anonymous
  | none => .anonymous

/-- Extra `.olean` directory from `ENVSCAN_LIB`. -/
def extraLib : IO (List System.FilePath) := do
  return match (← IO.getEnv "ENVSCAN_LIB") with
    | some d => if d.isEmpty then [] else [System.FilePath.mk d]
    | none => []

/-! ## Axioms (Tarjan's strongly connected components, so cycles are memoised exactly) -/

/-- Constants a declaration refers to, for axiom collection (as `Lean.collectAxioms`). -/
def axRefs (ci : ConstantInfo) : Array Name :=
  let ns := ci.type.getUsedConstants
  match ci with
  | .defnInfo v => ns ++ v.value.getUsedConstants
  | .thmInfo v => ns ++ v.value.getUsedConstants
  | .opaqueInfo v => ns ++ v.value.getUsedConstants
  | .inductInfo v => ns ++ v.ctors.toArray
  | .ctorInfo v => ns.push v.induct
  | .recInfo v => ns ++ v.all.toArray
  | _ => ns

/-- State of the axiom walk (Tarjan's algorithm). -/
structure AxState where
  /-- Axiom sets of constants whose component is finished. -/
  done : Std.HashMap Name NameSet := {}
  /-- DFS index of every visited constant. -/
  index : Std.HashMap Name Nat := {}
  /-- Low-link of every constant on the stack. -/
  low : Std.HashMap Name Nat := {}
  /-- The Tarjan stack. -/
  stack : Array Name := #[]
  /-- Members of the stack. -/
  onStack : NameSet := {}
  /-- Next DFS index. -/
  next : Nat := 0

/-- Tarjan visit: when `n`'s component closes, every member gets the union of the members'
own axioms and the finished components they refer to. -/
partial def visit (env : Environment) (n : Name) : StateM AxState Unit := do
  if (← get).index.contains n then return
  let i := (← get).next
  modify fun s => { s with index := s.index.insert n i }
  modify fun s => { s with low := s.low.insert n i }
  modify fun s => { s with stack := s.stack.push n }
  modify fun s => { s with onStack := s.onStack.insert n }
  modify fun s => { s with next := i + 1 }
  let refs := match env.find? n with | some ci => axRefs ci | none => #[]
  for r in refs do
    if r == n then continue
    if !(← get).index.contains r then
      visit env r
      let lr := (← get).low.getD r i
      modify fun s => { s with low := s.low.insert n (min (s.low.getD n i) lr) }
    else if (← get).onStack.contains r then
      let ir := (← get).index.getD r i
      modify fun s => { s with low := s.low.insert n (min (s.low.getD n i) ir) }
  let s ← get
  if s.low.getD n i == i then
    -- pop the component
    let mut members : Array Name := #[]
    let mut stack := s.stack
    let mut onStack := s.onStack
    repeat
      match stack.back? with
      | none => break
      | some m =>
        stack := stack.pop
        onStack := onStack.erase m
        members := members.push m
        if m == n then break
    let mut acc : NameSet := {}
    for m in members do
      let some ci := env.find? m | continue
      if let .axiomInfo _ := ci then acc := acc.insert m
      for r in axRefs ci do
        if let some a := s.done[r]? then acc := a.foldl (·.insert ·) acc
    let mut done := s.done
    for m in members do done := done.insert m acc
    set { s with stack, onStack, done }

/-- Axioms `n` depends on. -/
def axiomsFull (env : Environment) (n : Name) : StateM AxState NameSet := do
  visit env n
  return (← get).done.getD n {}

/-! ## Environment scan -/

/-- `r` is the private constructor of a public structure and not of module `m`. A type that is private
itself cannot be named in another module, but generated matchers mention its constructors. -/
def sealedConstructor (env : Environment) (m r : Name) : Bool :=
  isPrivateName r && moduleOf env r != m &&
    match env.find? r with
    | some (.ctorInfo c) => !isPrivateName c.induct &&
      (match env.find? c.induct with | some (.inductInfo t) => t.ctors.length == 1 | _ => false)
    | _ => false

/-- The constants of `e` that `p` selects, where a value is computed. Types and proofs are left out: a
matcher over a structure names its constructor there and builds nothing. -/
partial def built (p : Name → Bool) (e : Expr) : StateRefT NameSet MetaM Unit := do
  if ← Meta.isTypeFormer e <||> Meta.isProof e then return
  match e with
  | .const n _ => if p n then modify (·.insert n)
  | .lam .. => Meta.lambdaTelescope e fun _ b => built p b
  | .letE n t v b _ => built p v; Meta.withLetDecl n t v fun x => built p (b.instantiate1 x)
  | .mdata _ b | .proj _ _ b => built p b
  | .app .. => e.withApp fun f args => do built p f; args.forM (built p)
  | _ => return

/-- The private constructors with which the code of `ci`, a constant of module `m`, builds a public
structure of another module. -/
def forged (env : Environment) (m : Name) (ci : ConstantInfo) : IO (List Name) := do
  let some v := codeValue? ci | return []
  unless v.getUsedConstants.any (sealedConstructor env m) do return []
  let (((), names), _, _) ← ((built (sealedConstructor env m) v).run {}).toIO
    {fileName := "", fileMap := default, maxHeartbeats := 0} {env}
  return names.toList

/-- Options of the environment scan. -/
structure EnvOpts where
  /-- Verified-tree modules. -/
  verified : List Name := []
  /-- Extra modules (outside the verified tree: only the no-`sorry` rule). -/
  also : List Name := []
  /-- Prefix of the proof modules (axiom gate). -/
  proofs : Name := `LeanGtk.Proofs

/-- Parse the environment-scan arguments. -/
def parseEnv : List String → EnvOpts → Except String EnvOpts
  | [], o => .ok o
  | "--proofs" :: p :: r, o => parseEnv r { o with proofs := p.toName }
  | "--also" :: m :: r, o => parseEnv r { o with also := o.also ++ [m.toName] }
  | a :: r, o =>
    if a.startsWith "--" then .error s!"unknown argument {a}"
    else parseEnv r { o with verified := o.verified ++ [a.toName] }

/-- The environment scan (module doc, "Environment scan"). -/
def envMain (args : List String) : IO UInt32 := do
  let o ← match parseEnv args {} with
    | .ok o => pure o
    | .error e => do IO.eprintln s!"envscan: {e}"; return 2
  if o.verified.isEmpty && o.also.isEmpty then
    IO.println "envscan: no modules given; nothing to scan"
    IO.println "envscan: environment scan OK"
    return 0
  initSearchPath (← findSysroot) (← extraLib)
  let all := o.verified ++ o.also
  let env ← try importModules (all.toArray.map fun m => { module := m }) {} 0 (loadExts := false)
    catch e =>
      IO.eprintln s!"envscan: cannot import the modules ({e}); run `lake build` first"
      return 2
  let verified : NameSet := o.verified.foldl (·.insert ·) {}
  let loose (m : Name) : Bool := !verified.contains m &&
    (o.also.contains m || under [`LeanGtk] m || m.getRoot.toString.startsWith "Tests")
  let mut bad : Array String := #[]
  let mut counts : Std.HashMap String Nat := {}
  let bump (c : Std.HashMap String Nat) (k : String) := c.insert k (c.getD k 0 + 1)
  let mut st : AxState := {}
  let mut nVerified := 0
  let mut nLoose := 0
  for h : i in [0:env.header.moduleNames.size] do
    let mn := env.header.moduleNames[i]
    let isV := verified.contains mn
    unless isV || loose mn do continue
    if isV then nVerified := nVerified + 1 else nLoose := nLoose + 1
    let some md := env.header.moduleData[i]? | continue
    for nm in md.constNames do
      let some ci := env.find? nm | continue
      let at_ := s!"{(privateToUserName? nm).getD nm} ({mn})"
      let (axs, st') := (axiomsFull env nm).run st
      st := st'
      let extra := axs.toList.filter (!allowedAxioms.contains ·)
      -- A test may make a state that the library cannot reach.
      if !mn.getRoot.toString.startsWith "Tests" then for r in ← forged env mn ci do
        bad := bad.push s!"{at_}: uses the private constructor {(privateToUserName? r).getD r} of {moduleOf env r}"
      unless isV do
        counts := bump counts "outside the verified tree"
        if axs.contains sorryAxName then bad := bad.push s!"{at_}: depends on sorryAx"
        continue
      let isThm := match ci with | .thmInfo _ => true | _ => false
      if isThm && o.proofs.isPrefixOf mn then
        counts := bump counts "theorems under the proofs prefix (axiom gate)"
        unless extra.isEmpty do
          bad := bad.push s!"{at_}: axiom gate: depends on {", ".intercalate (extra.map toString)}"
      else
        counts := bump counts (match ci with
          | .thmInfo _ => "other theorems" | .defnInfo _ => "definitions"
          | _ => "other constants")
        unless extra.isEmpty do
          bad := bad.push s!"{at_}: depends on disallowed axiom(s) {", ".intercalate (extra.map toString)}"
      if let .axiomInfo _ := ci then bad := bad.push s!"{at_}: axiom declaration"
      if isExtern env nm then bad := bad.push s!"{at_}: @[extern]"
      let isOpaque := match ci with | .opaqueInfo _ => true | _ => false
      let isPartial := isOpaque && env.contains (nm ++ `_unsafe_rec)
      if isPartial then bad := bad.push s!"{at_}: partial"
      if let some tgt := Compiler.getImplementedBy? env nm then
        unless nm.getString! == "ctorIdx" && tgt == nm ++ `_impl do
          bad := bad.push s!"{at_}: @[implemented_by] {tgt}"
      if ci.isUnsafe || ci.isPartial then
        let base := nm.getPrefix
        let isIdx := nm.getString! == "_impl" && base.getString! == "ctorIdx" &&
          Compiler.getImplementedBy? env base == some nm
        let isTwin := nm.getString! == "_unsafe_rec" && ci.isPartial && !ci.isUnsafe &&
          env.contains base
        let baseIsDef := match env.find? base with | some (.defnInfo _) => true | _ => false
        if isIdx then counts := bump counts "ctorIdx._impl (generated)"
        else if isTwin && baseIsDef then
          counts := bump counts "_unsafe_rec twins of terminating definitions"
        else if isTwin then pure ()  -- the twin of a `partial`: reported at the opaque base
        else bad := bad.push s!"{at_}: {if ci.isUnsafe then "unsafe" else "partial"}"
      let inBody := (codeValue? ci).any mentionsIO
      if mentionsIO ci.type || inBody then
        bad := bad.push s!"{at_}: IO in the verified tree ({if mentionsIO ci.type then "type" else "value"})"
  IO.println s!"envscan: {nVerified} verified-tree modules, {nLoose} other project modules (no sorry, no private constructor of another module)"
  IO.println s!"envscan: axiom gate (S-2): {counts.getD "theorems under the proofs prefix (axiom gate)" 0} theorems under {o.proofs}"
  let keys := counts.toArray.qsort (·.1 < ·.1)
  for (k, v) in keys do IO.println s!"envscan:   {v} {k}"
  let sorted := bad.qsort (· < ·)
  for b in sorted do IO.println s!"envscan: {b}"
  if sorted.isEmpty then
    IO.println "envscan: environment scan OK"
    return 0
  IO.println s!"envscan: {sorted.size} violation(s)"
  return 1

/-! ## Capability scan -/

namespace Capscan

/-- Name prefixes of capability-bearing primitives; a constant under one is a primitive when
its type is effectful. -/
def capabilityPrefixes : List Name := [
  `IO.FS, `IO.Process,
  `System.FilePath.pathExists, `System.FilePath.isDir, `System.FilePath.readDir,
  `System.FilePath.metadata, `System.FilePath.walkDir,
  `IO.getEnv,
  `IO.getStdin, `IO.getStdout, `IO.getStderr, `IO.setStdin, `IO.setStdout, `IO.setStderr,
  `IO.print, `IO.println, `IO.eprint, `IO.eprintln,
  `IO.getRandomBytes, `IO.appPath, `IO.appDir, `IO.currentDir, `IO.sleep,
  `IO.monoMsNow, `IO.monoNanosNow,
  `Std.Async, `Std.Net, `Std.Http, `Std.Internal.UV]

/-- Effectful library externs that are not capabilities (refs, tasks, synchronisation). -/
def notCapabilities : List Name := [
  `ST.Prim, `IO.mkRef, `IO.Ref,
  `IO.asTask, `IO.mapTask, `IO.mapTasks, `IO.bindTask, `IO.bindTasks, `IO.wait, `IO.waitAny,
  `BaseIO.asTask, `BaseIO.mapTask, `BaseIO.mapTasks, `BaseIO.bindTask, `BaseIO.bindTasks,
  `EIO.asTask, `EIO.mapTask, `EIO.mapTasks, `EIO.bindTask, `EIO.bindTasks,
  `IO.cancel, `IO.checkCanceled, `IO.getTaskState, `IO.hasFinished, `IO.Promise,
  `IO.CancelToken, `IO.Mutex, `IO.BaseMutex, `IO.Condvar, `IO.Channel, `Std.Mutex,
  `Std.BaseMutex, `Std.Condvar, `Std.Channel, `Std.CloseableChannel,
  `IO.getNumHeartbeats, `IO.addHeartbeats]

/-- Scan parameters. -/
structure Config where
  /-- Project module prefixes (the roots are added per executable). -/
  project : List Name
  /-- Driver module prefixes (IO allowed). -/
  driver : List Name

/-- The type mentions an effect. -/
def effectfulType (ty : Expr) : Bool :=
  ty.getUsedConstants.any (ioNames.contains ·)

/-- One reachable constant. -/
structure Node where
  /-- Declaring module. -/
  module : Name
  /-- Value references, `implemented_by` target, `_unsafe_rec` twin. -/
  refs : Array Name
  /-- Why it is a primitive, if it is one. -/
  prim? : Option String
  /-- Its type or value mentions an effect type. -/
  io : Bool
  deriving Inhabited

/-- Why `n` is a capability primitive, if it is. -/
def primitive? (isProject : Name → Bool) (env : Environment) (n : Name) (ci : ConstantInfo) :
    Option String :=
  if unsafeIOConsts.contains n then some "runs IO from a pure term"
  else if (codeValue? ci).isNone || under notCapabilities n then none
  else
    let eff := effectfulType ci.type
    if isExtern env n && (isProject (moduleOf env n) || eff) then some "@[extern]"
    else if under capabilityPrefixes n && eff then some "capability primitive"
    else none

/-- The node of a constant. -/
def nodeOf (isProject : Name → Bool) (env : Environment) (n : Name) (ci : ConstantInfo) : Node :=
  let vals := (codeValue? ci).map (·.getUsedConstants) |>.getD #[]
  let refs := match Compiler.getImplementedBy? env n with
    | some impl => vals.push impl
    | none => vals
  let twin := n ++ `_unsafe_rec
  let refs := if env.contains twin then refs.push twin else refs
  { module := moduleOf env n, refs, prim? := primitive? isProject env n ci,
    io := effectfulType ci.type || (codeValue? ci).any effectfulType }

/-- The reachable graph from `roots`. -/
def graphOf (isProject : Name → Bool) (env : Environment) (roots : Array Name) :
    Std.HashMap Name Node := Id.run do
  let mut g : Std.HashMap Name Node := {}
  let mut todo := roots
  let mut seen : Std.HashSet Name := Std.HashSet.ofArray roots
  let mut i := 0
  while h : i < todo.size do
    let n := todo[i]
    i := i + 1
    let some ci := env.find? n | continue
    let nd := nodeOf isProject env n ci
    g := g.insert n nd
    for r in nd.refs do
      unless seen.contains r do
        seen := seen.insert r
        todo := todo.push r
  return g

/-- Tainted constants: primitives and library constants that reach one. -/
def taint (isProject : Name → Bool) (g : Std.HashMap Name Node) : Std.HashMap Name String :=
  Id.run do
  let mut rev : Std.HashMap Name (Array Name) := {}
  let mut out : Std.HashMap Name String := {}
  let mut todo : Array Name := #[]
  for (n, nd) in g do
    if let some w := nd.prim? then
      out := out.insert n w
      todo := todo.push n
    unless isProject nd.module do
      for r in nd.refs do rev := rev.insert r ((rev.getD r #[]).push n)
  let mut i := 0
  while h : i < todo.size do
    let n := todo[i]
    i := i + 1
    let why := match g[n]? with
      | some { prim? := some w, .. } => s!"reaches {n}, {w}"
      | _ => out.getD n ""
    for p in rev.getD n #[] do
      unless out.contains p do
        out := out.insert p why
        todo := todo.push p
  return out

/-- Startup roots: `[init]` functions of project modules and project constants that reference
an unsafe IO runner. -/
def startupRoots (isProject : Name → Bool) (env : Environment) : Array Name := Id.run do
  let mut out := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless isProject m do continue
    let some md := env.header.moduleData[i]? | continue
    for n in md.constNames do
      if let some f := getInitFnNameFor? env n then out := out.push f
      if isIOUnitInitFn env n then out := out.push n
      if let some ci := env.find? n then
        if ((codeValue? ci).map (·.getUsedConstants) |>.getD #[]).any (unsafeIOConsts.contains ·)
        then out := out.push n
  return out

/-- Foreign names confined to the local transport module. -/
def transport : List Name := [
  `LeanGtk.Driver.Posix.openFd, `LeanGtk.Driver.Posix.openDisplay, `LeanGtk.Driver.Posix.sealDisplay,
  `LeanGtk.Driver.Posix.openPair, `LeanGtk.Driver.Posix.closeFd,
  `LeanGtk.Driver.Posix.recv, `LeanGtk.Driver.Posix.send,
  `LeanGtk.Driver.Posix.waitFd, `LeanGtk.Driver.Posix.waitFine, `LeanGtk.Driver.Posix.waitFine3,
  `LeanGtk.Driver.Posix.now,
  `LeanGtk.Driver.Posix.effectiveUid]

/-- Restrict even trusted modules to their reviewed primitive entry points.
The exact arguments, FFI implementations and library internals need review. -/
def grant (m n : Name) : Bool :=
  match m with
  | `LeanGtk.Driver.Display => [`IO.getEnv, `IO.FS.withFile, `IO.FS.Handle.read,
      `Std.Async.System.getHostName].contains n
  -- Names only: that the file is opened with `.read` needs review. No name that writes is here.
  | `LeanGtk.Driver.Audio => [`IO.getEnv, `System.FilePath.metadata, `IO.FS.withFile,
      `IO.FS.Handle.read, `LeanGtk.Driver.Posix.now].contains n
  | `LeanGtk.Driver.Fonts => n == `LeanGtk.Driver.readFontDirectory
  | `LeanGtk.Driver.Run => n == `IO.getEnv || n == `LeanGtk.Driver.Posix.now || n == `IO.getRandomBytes
  | `LeanGtk.Driver.Mac => [`LeanGtk.Driver.Mac.now, `LeanGtk.Driver.Mac.transfer, `LeanGtk.Driver.Mac.openWindow,
      `LeanGtk.Driver.Mac.closeWindow, `LeanGtk.Driver.Mac.configure, `LeanGtk.Driver.Mac.next, `LeanGtk.Driver.Mac.wakeWindow,
      `LeanGtk.Driver.Mac.screenRoom, `LeanGtk.Driver.Mac.present, `LeanGtk.Driver.Mac.readback, `LeanGtk.Driver.Mac.service, `LeanGtk.Driver.Mac.publish,
      `LeanGtk.Driver.Mac.surfacesInUse, `LeanGtk.Driver.Mac.createSurface, `LeanGtk.Driver.Mac.writeSurface,
      `LeanGtk.Driver.Mac.showSurface, `LeanGtk.Driver.Mac.clearSurfaces, `LeanGtk.Driver.Mac.answerDrag, `LeanGtk.Driver.Mac.askFullScreen, `LeanGtk.Driver.Mac.tellEditor, `LeanGtk.Driver.Mac.setPointer].contains n
  | `LeanGtk.Driver.Win => [`LeanGtk.Driver.Win.now, `LeanGtk.Driver.Win.openWindow, `LeanGtk.Driver.Win.configure,
    `LeanGtk.Driver.Win.copy, `LeanGtk.Driver.Win.paste, `LeanGtk.Driver.Win.files, `LeanGtk.Driver.Win.dialog, `LeanGtk.Driver.Win.chosen, `LeanGtk.Driver.Win.appearance, `LeanGtk.Driver.Win.ime, `LeanGtk.Driver.Win.setPointer, `LeanGtk.Driver.Win.publish, `LeanGtk.Driver.Win.request,
      `LeanGtk.Driver.Win.screenRoom, `LeanGtk.Driver.Win.closeWindow, `LeanGtk.Driver.Win.next, `LeanGtk.Driver.Win.wakeWindow, `LeanGtk.Driver.Win.present,
      `LeanGtk.Driver.Win.readback].contains n
  | `LeanGtk.Driver.DeviceAudio => n == `LeanGtk.Driver.Posix.now
  | `LeanGtk.Driver.WinAudio => [`LeanGtk.Driver.WinAudio.openStream, `LeanGtk.Driver.WinAudio.write,
      `LeanGtk.Driver.WinAudio.status, `LeanGtk.Driver.WinAudio.hold, `LeanGtk.Driver.WinAudio.flush,
      `LeanGtk.Driver.WinAudio.closeStream, `LeanGtk.Driver.WinAudio.newBell, `LeanGtk.Driver.WinAudio.ring,
      `LeanGtk.Driver.WinAudio.wait].contains n
  | `LeanGtk.Driver.MacAudio => [`LeanGtk.Driver.MacAudio.openQueue,
      `LeanGtk.Driver.MacAudio.write, `LeanGtk.Driver.MacAudio.status, `LeanGtk.Driver.MacAudio.hold,
      `LeanGtk.Driver.MacAudio.flush, `LeanGtk.Driver.MacAudio.closeQueue].contains n
  | `LeanGtk.Driver.Wayland => [`IO.monoNanosNow, `LeanGtk.Driver.Wayland.connect,
      `LeanGtk.Driver.Wayland.close, `LeanGtk.Driver.Wayland.peer, `LeanGtk.Driver.Wayland.poll, `LeanGtk.Driver.Wayland.recv,
      `LeanGtk.Driver.Wayland.take, `LeanGtk.Driver.Wayland.alloc, `LeanGtk.Driver.Wayland.write,
      `LeanGtk.Driver.Wayland.dispose, `LeanGtk.Driver.Wayland.send, `LeanGtk.Driver.Wayland.pipe,
      `LeanGtk.Driver.Wayland.pipeRead, `LeanGtk.Driver.Wayland.pipeDrop, `LeanGtk.Driver.Wayland.sink,
      `LeanGtk.Driver.Wayland.sinkWrite, `LeanGtk.Driver.Wayland.sinkClose].contains n
  | `LeanGtk.Driver.Authentication => n == `IO.monoNanosNow || n == `IO.Process.getPID
  | `LeanGtk.Driver.Shm => [`LeanGtk.Driver.Shm.openSegment, `LeanGtk.Driver.Shm.copy,
      `LeanGtk.Driver.Shm.send].contains n
  | `LeanGtk.Driver.Posix => transport.contains n
  | `LeanGtk.Driver.Assets => n == `LeanGtk.Driver.FontAsset.linkedBytes
  | _ => false

/-- The programs for the sandbox of docs/restricted-linux.md. -/
def sealedRoots : List Name := [`SealedHello]

/-- Every other way to a socket or to shared memory. -/
def unsealed : List Name := [`LeanGtk.Driver.Posix.openFd, `LeanGtk.Driver.Posix.openDisplay,
  `LeanGtk.Driver.Posix.openPair, `LeanGtk.Driver.Shm.openSegment, `LeanGtk.Driver.Wayland.connect]

/-- A sealed program gets its display from the function that seals the process, and no code that it can reach
gets one in another way. The rule is about any program that reaches that function, and a sealed root must. -/
def sealing (exe : Name) (reached : List Name) : List String :=
  if reached.contains `LeanGtk.Driver.Posix.sealDisplay then
    (unsealed.filter reached.contains).map fun n => s!"{exe}: is sealed and also reaches {n}"
  else if sealedRoots.contains exe then [s!"{exe}: does not reach LeanGtk.Driver.Posix.sealDisplay"]
  else []

/-- Only the benchmark root can time these scene functions or print samples. -/
private def benchGrant (caller target : Name) : Bool :=
  match caller with
  | `Tests.Bench.Counter.run | `Tests.Bench.Layout.emit | `Tests.Bench.Motion.sample =>
    target == `IO.println
  | `Tests.Bench.Images.indexed | `Tests.Bench.Images.scrolling =>
    target == `IO.monoNanosNow || target == `IO.println
  | `Tests.Bench.Images.waitUntil => target == `IO.monoNanosNow || target == `IO.sleep
  | `Tests.Bench.Layout.cold | `Tests.Bench.Layout.resize | `Tests.Bench.Layout.scroll =>
    target == `IO.monoNanosNow
  | `Tests.Bench.Motion.animate | `Tests.Bench.Motion.typing => target == `LeanGtk.Driver.Posix.now
  | `Tests.Bench.Page.moving => target == `IO.monoNanosNow || target == `IO.println
  | `Tests.Bench.Audio.time => target == `IO.monoNanosNow
  | `Tests.Bench.Audio.run => target == `IO.println
  | _ => false

/-- Audit all code in the driver's module list or the reachable code of one
executable. Developer tools have separate root privileges. -/
def scan (cfg : Config) (modules : List Name) (exe : Option Name) (strict : Bool) :
    IO (Nat × Array String) := do
  let env ← importModules (modules.toArray.map fun m => {module := m}) {} 0 (loadExts := false)
  let project := modules ++ cfg.project ++ (if strict then [`Tests] else [])
  let isProject (m : Name) := under project m
  let mut roots := startupRoots isProject env
  if let some e := exe then
    unless moduleOf env `main == e do return (0,#[s!"{e}: no local main"])
    roots := roots.push `main
  else
    for h : i in [0:env.header.moduleNames.size] do
      let m := env.header.moduleNames[i]
      unless modules.contains m do continue
      if let some md := env.header.moduleData[i]? then roots := roots ++ md.constNames
  let g := graphOf isProject env roots
  let bad := taint isProject g
  let mut vs : Array String := #[]
  if let some e := exe then
    vs := vs ++ sealing e (g.toList.map fun (n, _) => (privateToUserName? n).getD n)
  for (n, nd) in g do
    unless isProject nd.module do continue
    let driver := under cfg.driver nd.module
    let entry := exe == some nd.module
    if !strict && (driver || entry) then continue
    let c := (privateToUserName? n).getD n
    let main := entry && n == `main
    let bench := exe == some `Bench && [`Tests.Bench.Audio, `Tests.Bench.Counter, `Tests.Bench.Images,
      `Tests.Bench.Layout, `Tests.Bench.Motion, `Tests.Bench.Page].contains nd.module
    if nd.io && !driver && !main && !bench then
      vs := vs.push s!"{c} ({nd.module}): mentions IO outside the driver"
    if strict && isExtern env n && !(driver && grant nd.module c) then
      vs := vs.push s!"{c} ({nd.module}): unapproved extern"
    for r in nd.refs do
      if let some why := bad[r]? then
        let target := (privateToUserName? r).getD r
        if driver && grant nd.module target then continue
        if bench && benchGrant c r then continue
        if main && nd.module == `DemoPixels && r == `IO.println then continue
        if main && nd.module == `NesShellDemo && (r == `IO.println || r == `IO.eprintln || r == `LeanGtk.Driver.Posix.now) then continue
        if main && nd.module == `DemoSound && (r == `IO.println || r == `IO.eprintln) then continue
        let location := if driver then "outside approved driver capabilities" else "outside the driver"
        vs := vs.push s!"{c} ({nd.module}): calls {target} ({why}) {location}"
  return (g.size, vs.qsort (· < ·))

/-- Options. -/
structure Opts where
  /-- Executable root modules. -/
  exes : List Name := []
  /-- Shipped executable modules without blanket IO permission. -/
  demos : List Name := []
  /-- Driver modules to inspect in full. -/
  hosts : List Name := []
  /-- Project prefixes. -/
  project : List Name := []
  /-- Driver prefixes. -/
  driver : List Name := []
  /-- Where the roots' `.olean`s are. -/
  oleanDir : System.FilePath := ".lake/build/lib/lean"

/-- Parse the `--caps` arguments. -/
def parseArgs : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--demo" :: m :: r, o => parseArgs r { o with demos := o.demos ++ [m.toName] }
  | "--host" :: m :: r, o => parseArgs r { o with hosts := o.hosts ++ [m.toName] }
  | "--exe" :: m :: r, o => parseArgs r { o with exes := o.exes ++ [m.toName] }
  | "--project" :: p :: r, o => parseArgs r { o with project := o.project ++ [p.toName] }
  | "--driver" :: p :: r, o => parseArgs r { o with driver := o.driver ++ [p.toName] }
  | "--olean-dir" :: d :: r, o => parseArgs r { o with oleanDir := d }
  | a :: _, _ => .error s!"unknown argument {a}"

/-- A test executable (IO allowed, not scanned): its root module's name starts with `Tests`. -/
def isTestRoot (m : Name) : Bool := m.getRoot.toString.startsWith "Tests"

/-- The `.olean` of `m` under `dir`. -/
def oleanPath (dir : System.FilePath) (m : Name) : System.FilePath :=
  (m.components.foldl (fun p c => p / c.toString) dir).addExtension "olean"

/-- Entry point of `--caps`. -/
def run (args : List String) : IO UInt32 := do
  let o ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => do IO.eprintln s!"capscan: {e}"; return 2
  let cfg : Config := {
    project := if o.project.isEmpty then [`LeanGtk] else o.project
    driver := if o.driver.isEmpty then [`LeanGtk.Driver] else o.driver }
  initSearchPath (← findSysroot) (← extraLib)
  let mut scanned := 0
  let mut total := 0
  unless o.hosts.isEmpty do
    let (n, vs) ← scan cfg o.hosts none true
    total := total + vs.size
    IO.println s!"capscan driver: {o.hosts.length} modules, {n} constants, {vs.size} violation(s)"
    for v in vs do IO.println s!"capscan:   {v}"
  for e in o.exes ++ o.demos do
    let strict := o.demos.contains e
    if !strict && isTestRoot e then
      IO.println s!"capscan {e}: test executable, IO allowed, not scanned"
      continue
    let p := oleanPath o.oleanDir e
    unless ← p.pathExists do
      IO.eprintln s!"capscan {e}: {p} not built; run `lake build` first"
      return 2
    let (n, vs) ← scan cfg [e] (some e) strict
    scanned := scanned + 1
    total := total + vs.size
    IO.println s!"capscan {e}: {n} reachable constants, {vs.size} violation(s){if strict then " (strict)" else ""}"
    for v in vs do IO.println s!"capscan:   {v}"
  if total == 0 then
    IO.println s!"capscan: OK ({scanned} executable(s) scanned)"
    return 0
  IO.println s!"capscan: FAILED ({total} violation(s))"
  return 1

end Capscan

/-- Replace every `--args-from FILE` by the lines of the file. -/
def expandArgs : List String → IO (List String)
  | "--args-from" :: f :: r => do
    let lines := ((← IO.FS.readFile f).splitOn "\n").map (·.trimAscii.toString)
    return lines.filter (!·.isEmpty) ++ (← expandArgs r)
  | a :: r => return a :: (← expandArgs r)
  | [] => return []

/-- `--caps`: the capability scan; otherwise the environment scan. -/
def main (args : List String) : IO UInt32 := do
  match ← expandArgs args with
  | "--caps" :: rest => Capscan.run rest
  | all => envMain all
