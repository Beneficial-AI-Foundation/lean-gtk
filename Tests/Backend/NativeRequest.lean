import LeanGtk.App.Hello
import LeanGtk.Driver.Run
import Tests.Kit.Suite

/-! # What an X11 launch may open (Plan.md §4.11 C-0, C-5, review/PLAN.md §9b)

The decision about the display socket and the authority file, the host that carries it out, and the two driver
functions behind it. Every refused launch stands beside an accepted one that differs in one thing.

No part of the suite needs a display. `live` needs one, and `scripts/x11-native-request.sh` runs it on a
private Xvfb. That code outside the module cannot make a request at all is checked by
`scripts/test-hygiene.sh` (the cases `native-*` and `caps-*display*`). -/

namespace Tests.Backend.NativeRequest
open LeanGtk LeanGtk.X11 LeanGtk.X11.Native LeanGtk.Driver

-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def most : Nat := 0xffffffff
@[noinline] private def tooMany : Nat := 0x100000000

/-! ## The decision -/

/-- What a launch asks for: the address, the setting for the file, `XAUTHORITY` and `HOME`. -/
private structure Launch where
  address : String := ":7"
  file : Option String := some "/run/auth"
  xauth : Option String := none
  home : Option String := none

/-- Number, screen, and the file with whether it is required. -/
private abbrev Opened := Nat × Nat × Option (String × Bool)

private def Launch.decide (x : Launch) (g : Native.Grant) : Except Refusal Opened :=
  match request g x.address x.file {authority := x.xauth,home := x.home} with
  | .error e => .error e
  | .ok r => .ok (r.plan.connect.number.toNat,r.plan.screen,r.plan.authority.map fun a => (a.path,a.required))

private def same : Except Refusal Opened → Except Refusal Opened → Bool
  | .ok a,.ok b => a == b
  | .error a,.error b => a == b
  | _,_ => false

private def pinned : Native.Grant := ⟨.only 7,.only "/run/auth"⟩

private def address : Refusal := .address (.invalidArgument "expected a local DISPLAY such as :0 or :1.0")

private def Refusal.name : Refusal → String
  | .address _ => "address"
  | .display => "display"
  | .authority => "authority"

private def told : Except Refusal Opened → String
  | .ok a => toString a
  | .error e => s!"refused: {Refusal.name e}"

/-- Name, grant, launch and answer. -/
private def cases : List (String × Native.Grant × Launch × Except Refusal Opened) := [
  ("both pinned",pinned,{},.ok (7,0,some ("/run/auth",true))),
  ("another display",pinned,{address := ":8"},.error .display),
  ("a display whose digits begin alike",pinned,{address := ":70"},.error .display),
  ("another screen",pinned,{address := "unix:7.1"},.ok (7,1,some ("/run/auth",true))),
  ("a remote host",pinned,{address := "host:7"},.error address),
  ("a remote host for the ordinary grant",.ordinary,{address := "host:7"},.error address),
  ("a path as the address",.ordinary,{address := "/tmp/.X11-unix/X7"},.error address),
  ("no address",.ordinary,{address := ""},.error address),
  ("the largest number",⟨.only most,.any⟩,{address := ":4294967295"},.ok (most,0,some ("/run/auth",true))),
  -- 2^32 would be display 0 after a conversion to 32 bits.
  ("one more, with display 0 granted",⟨.only 0,.any⟩,{address := ":4294967296"},.error address),
  ("display 0 itself",⟨.only 0,.any⟩,{address := ":0"},.ok (0,0,some ("/run/auth",true))),
  ("another file",pinned,{file := some "/run/other"},.error .authority),
  ("the same file under another path",pinned,{file := some "/run/../run/auth"},.error .authority),
  ("the file from XAUTHORITY",pinned,{file := none,xauth := some "/run/auth"},
    .ok (7,0,some ("/run/auth",true))),
  ("another file from XAUTHORITY",pinned,{file := none,xauth := some "/run/other"},.error .authority),
  ("the file from HOME",⟨.only 7,.only "/home/a/.Xauthority"⟩,{file := none,home := some "/home/a"},
    .ok (7,0,some ("/home/a/.Xauthority",false))),
  ("another file from HOME",pinned,{file := none,home := some "/home/a"},.error .authority),
  ("the setting beats the environment",pinned,{xauth := some "/run/other",home := some "/home/a"},
    .ok (7,0,some ("/run/auth",true))),
  ("a refused setting does not fall back",pinned,{file := some "/run/other",xauth := some "/run/auth"},
    .error .authority),
  ("XAUTHORITY beats HOME",⟨.only 7,.only "/home/a/.Xauthority"⟩,
    {file := none,xauth := some "/run/other",home := some "/home/a"},.error .authority),
  ("an empty setting is no file",pinned,{file := some "",xauth := some "/run/other"},.ok (7,0,none)),
  ("an empty setting without a granted file",⟨.only 7,.none⟩,{file := some ""},.ok (7,0,none)),
  ("a file without a granted one",⟨.only 7,.none⟩,{},.error .authority),
  -- As in Xlib: an empty variable names a file that cannot be opened.
  ("an empty XAUTHORITY",.ordinary,{file := none,xauth := some "",home := some "/home/a"},
    .ok (7,0,some ("",true))),
  ("an empty XAUTHORITY, pinned",pinned,{file := none,xauth := some "",home := some "/home/a"},
    .error .authority),
  ("nothing in the environment",pinned,{file := none},.ok (7,0,none)),
  ("no display granted",⟨.none,.any⟩,{},.error .display),
  ("the display is refused before the file",{},{file := some "/run/other"},.error .display)]

/-- The rule written again, over the parts and not over the text. -/
private def expected (g : Native.Grant) (number : Nat) (x : Launch) : Except Refusal Opened :=
  let file := match x with
    | {file := some "",..} => none
    | {file := some p,..} | {xauth := some p,..} => some (p,true)
    | {home := some h,..} => some (h ++ "/.Xauthority",false)
    | _ => none
  let display := match g.displays with | .none => false | .only n => n == number | .any => true
  let read := file.all fun (p,_) => match g.authority with | .none => false | .only q => p == q | .any => true
  if !display then .error .display else if !read then .error .authority else .ok (number,0,file)

/-- Every combination of a few grants, displays, settings and environments. -/
private def sweep (texts : List String) : Nat := Id.run do
  let options := none :: texts.map some
  let mut wrong := 0
  for displays in [Displays.none,.only 0,.only 7,.any] do
    for authority in Authorities.none :: .any :: texts.map .only ++ [.only "/run/auth/.Xauthority"] do
      for number in [0,7,70] do
        for file in options do
          for xauth in options do
            for home in options do
              let x : Launch := {address := s!":{number}",file,xauth,home}
              unless same (x.decide ⟨displays,authority⟩) (expected ⟨displays,authority⟩ number x) do
                wrong := wrong + 1
  return wrong

private def decision : IO Nat := do
  let mut bad := 0
  for (name,grant,launch,answer) in cases do
    let got := launch.decide grant
    bad := bad + (← expect s!"decision: {name} ({told got})" (same got answer))
  let wrong := sweep ["","/run/auth","/run/other"]
  bad := bad + (← expect s!"decision: {wrong} combinations differ from the rule" (wrong == 0))
  -- A caller with a number skips the parser, so the size is checked again.
  let number := fun n => match select ⟨.any,.any⟩ n 0 none with
    | .ok r => some r.plan.connect.number.toNat
    | .error _ => none
  return bad + (← expect "decision: a number that fits" (number most == some most)) +
    (← expect "decision: a number that does not fit" (number tooMany == none))

/-! ## The host -/

private inductive Call where
  | address | environment | read (path : String) (most : Nat) | fonts | connect (number : UInt32)
  | clock | loop | write
  deriving BEq

private def Call.name : Call → String
  | .address => "address" | .environment => "environment" | .read p n => s!"read {p} up to {n}"
  | .fonts => "fonts" | .connect n => s!"connect {n}" | .clock => "clock" | .loop => "loop" | .write => "write"

private structure World where
  calls : Array Call := #[]
  sent : ByteArray := .empty

private abbrev X := ExceptT Error (StateM World)

private def note (c : Call) : X Unit := modify fun w => {w with calls := w.calls.push c}
private def unused : Error := .protocol "test" "unexpected operation"
private def stopped : Error := .protocol "test" "stopped at the first write"

/-- A host that writes down what it is asked. The environment names display 7 and `/env/auth`. The first
write to the display ends the run. -/
private def host (fonts : LayoutFonts .default) : XHost.Ops X Unit (Update Bool) Empty Unit Nat where
  checked r := match r with | .ok a => pure a | .error e => throw e
  attempt act := do try return .ok (← act) catch e => return .error e
  defaultDisplay := do note .address; return ":7"
  authorityEnvironment := some do
    note .environment
    return {authority := some "/env/auth",home := some "/home/a"}
  credentials r := do note (.read r.path r.most); return ("NAME-OF-METHOD".toUTF8,"0123456789abcdef".toUTF8)
  startupFonts _ := do note .fonts; return fonts
  display c use := do note (.connect c.number); use ()
  clock := do note .clock; return 40
  entropy := throw unused
  read _ _ := throw unused
  write _ b off := do
    note .write
    modify fun w => {w with sent := w.sent ++ b.extract off b.size}
    throw stopped
  checkedWrite _ _ _ _ := throw unused
  poll _ _ _ := throw unused
  pair _ _ _ _ _ := throw unused
  close _ := throw unused
  peer _ _ := throw unused
  jobs := {effect := fun e => (nomatch e),launch := fun _ => throw unused,check := fun _ => throw unused
           cancel := fun _ => throw unused}
  get := throw unused
  save _ := throw unused
  drive initial step := do
    note .loop
    match ← step initial with
    | .inl stats => return stats
    | .inr _ => throw unused

/-- The start of the restricted Hello, the same start by class, and the ordinary one. -/
private inductive Start where
  | restricted | byClass | ordinary
  deriving BEq

private def Start.name : Start → String
  | .restricted => "restricted" | .byClass => "restricted by class" | .ordinary => "ordinary"

private def Start.run (s : Start) (fonts : LayoutFonts .default) (cfg : Driver.Config) (g : Native.Grant) :
    Except Error Stats × World :=
  let act : X Stats := match s with
    | .restricted => XHost.connectRestricted (host fonts) Hello.profile Hello.program cfg (native := g)
    | .byClass => XHost.connectRestricted (host fonts) Hello.profile Hello.program cfg .classOnly g
    | .ordinary => XHost.connect (host fonts) Hello.program cfg .ordinary .display
  StateT.run (ExceptT.run act) {}

private def contains (b part : ByteArray) : Bool :=
  (List.range (b.size + 1 - part.size)).any fun i => b.extract i (i + part.size) == part

private def hosted (fonts : LayoutFonts .default) : IO Nat := do
  let mut bad := 0
  let limit := Limits.default.displayReply
  let named : Driver.Config := {size := ⟨96,64⟩,sharedMemory := false,display := some ":7",authority := some "/run/auth"}
  let begin := fun (file : Option String) => (file.map fun p => [Call.read p limit]).getD [] ++
    [.fonts,.connect 7,.clock,.loop,.write]
  for s in [Start.restricted,.byClass,.ordinary] do
    let test := fun (name : String) (cfg : Driver.Config) (g : Native.Grant) (calls : List Call) (error : Error) => do
      let (result,w) := s.run fonts cfg g
      let failed := match result with | .error e => e == error | .ok _ => false
      expect s!"host: {name} ({s.name}): {w.calls.map Call.name}, {match result with | .error e => e.toMessage | .ok _ => "ok"}"
        (failed && w.calls.toList == calls)
    bad := bad + (← test "both named" named pinned (begin "/run/auth") stopped)
    bad := bad + (← test "the environment names the file" {named with authority := none}
      ⟨.only 7,.only "/env/auth"⟩ (.environment :: begin "/env/auth") stopped)
    bad := bad + (← test "the environment names the display" {named with display := none} pinned
      (.address :: begin "/run/auth") stopped)
    bad := bad + (← test "the environment names both" {named with display := none,authority := none}
      ⟨.only 7,.only "/env/auth"⟩ (.address :: .environment :: begin "/env/auth") stopped)
    bad := bad + (← test "no file" {named with authority := some ""} ⟨.only 7,.none⟩ (begin none) stopped)
    bad := bad + (← test "a remote host" {named with display := some "host:7"} pinned []
      (.invalidArgument "expected a local DISPLAY such as :0 or :1.0"))
    -- The password reaches the display that was named for it, and the name comes before it.
    let w := (s.run fonts named pinned).2
    bad := bad + (← expect s!"host: name and password in the setup ({s.name})"
      (w.sent.extract 6 10 == ⟨#[14,0,16,0]⟩ && contains w.sent "NAME-OF-METHOD\x00\x000123456789abcdef".toUTF8))
    if s == .ordinary then continue
    for (what,g,error) in [("another display",(⟨.only 8,.any⟩ : Native.Grant),Refusal.display.error),
        ("no display",⟨.none,.any⟩,Refusal.display.error),("no file",⟨.any,.none⟩,Refusal.authority.error),
        ("another file",⟨.any,.only "/run/other"⟩,Refusal.authority.error),("nothing",{},Refusal.display.error)] do
      bad := bad + (← test s!"{what} granted" named g [] error)
      bad := bad + (← test s!"{what} granted, all from the environment"
        {named with display := none,authority := none} g [.address,.environment] error)
    -- These are refused before the environment is read.
    bad := bad + (← test "shared memory" {named with display := none,authority := none,sharedMemory := true}
      .ordinary [] (.unsupported "restricted X11 needs bundled fonts and socket uploads"))
  return bad

/-! ## The authority file -/

private def field (b : ByteArray) : ByteArray :=
  ((Bytes.Writer.empty 2).u16be b.size.toUInt16).bytes ++ b

/-- A record for any host. -/
private def record (number : String) (method token : ByteArray) : ByteArray :=
  ⟨#[255,255]⟩ ++ field .empty ++ field number.toUTF8 ++ field method ++ field token

private def method : ByteArray := "MIT-MAGIC-COOKIE-1".toUTF8

/-- The record for display 7, and records of another kind before it up to this size. -/
private def filled (size : Nat) : ByteArray := Id.run do
  let last := record "7" method "0123456789abcdef".toUTF8
  let mut out := ByteArray.emptyWithCapacity size
  let mut left := size - last.size
  -- A record of `n` bytes has ten bytes of header.
  for _ in [:size] do
    if left == 0 then break
    let n := if left ≤ 65000 then left else min 65000 (left - 10)
    out := out ++ record "" .empty ⟨Array.replicate (n - 10) 0⟩
    left := left - n
  return out ++ last

/-- Bytes that this process has read so far. Only Linux says it. -/
private def consumed : IO (Option Nat) := do
  let some text ← try some <$> IO.FS.readFile "/proc/self/io" catch _ => pure none | return none
  return (text.splitOn "\n").findSome? fun l => (l.dropPrefix? "rchar: ").bind (·.toString.toNat?)

private def files (dir : System.FilePath) : IO Nat := do
  let read := fun (number : Nat) (file : Option String) (home : Option String) => do
    match request .ordinary s!":{number}" file {home} with
    | .error _ => return Except.error "no request"
    | .ok r => match r.plan.authority with
      | none => return .error "no file"
      | some a => (Except.mapError toString) <$> (readAuthority a).toBaseIO
  let write := fun (name : String) (b : ByteArray) => do
    IO.FS.writeBinFile (dir / name) b
    return (dir / name).toString
  let gives := fun (token : String) (r : Except String (ByteArray × ByteArray)) => match r with
    | .ok (n,t) => n == method && t == token.toUTF8
    | .error _ => false
  let two ← write "two" (record "8" method "fedcba9876543210".toUTF8 ++ record "7" method "0123456789abcdef".toUTF8)
  let mut bad := 0
  bad := bad + (← expect "file: the password of display 7" (gives "0123456789abcdef" (← read 7 (some two) none)))
  bad := bad + (← expect "file: the password of display 8" (gives "fedcba9876543210" (← read 8 (some two) none)))
  bad := bad + (← expect "file: no password for display 9" !(← read 9 (some two) none).isOk)
  -- Only the default file may be missing.
  let gone := (dir / "gone").toString
  bad := bad + (← expect "file: a named file is missing" !(← read 7 (some gone) none).isOk)
  bad := bad + (← expect "file: the default file is missing"
    ((← read 7 none (some gone)) matches .ok (⟨#[]⟩,⟨#[]⟩)))
  let _ ← write ".Xauthority" (record "7" method "0123456789abcdef".toUTF8)
  bad := bad + (← expect "file: the default file" (gives "0123456789abcdef" (← read 7 none (some dir.toString))))
  -- The limit is exact, and a longer file is not read to its end.
  let limit := Limits.default.displayReply
  let full := filled limit
  bad := bad + (← expect "file: the largest file" (full.size == limit &&
    gives "0123456789abcdef" (← read 7 (some (← write "full" full)) none)))
  let over := filled (limit + 1)
  let refused := fun (r : Except String (ByteArray × ByteArray)) => match r with
    | .ok _ => false
    | .error e => e == toString (IO.userError (toString (Error.limitExceeded .displayReply (limit + 1) limit)))
  let r ← read 7 (some (← write "over" over)) none
  bad := bad + (← expect s!"file: one byte more ({(r.toOption.map fun _ => "accepted").getD "refused"})"
    (over.size == limit + 1 && refused r))
  let long := (dir / "long").toString
  IO.FS.withFile long .write fun h => do
    for _ in [:3] do h.write full
  let before ← consumed
  let r ← read 7 (some long) none
  let after ← consumed
  bad := bad + (← expect "file: three times the limit" (refused r))
  if let (some a,some b) := (before,after) then
    bad := bad + (← expect s!"file: {b-a} bytes read of a long one" (limit < b-a && b-a ≤ limit + 1000000))
  return bad

/-! ## The real start -/

private def start (cfg : Driver.Config) (g : Native.Grant) : IO (Except String Stats) := do
  let act := runRestricted Hello.profile Hello.program
    {cfg with size := ⟨96,64⟩,sharedMemory := false,stopAfter := some 20000000} (native := g)
  return (← act.toBaseIO).mapError toString

private def refusedBy (why : Refusal) : Except String Stats → Bool
  | .ok _ => false
  | .error e => e == toString (IO.userError (toString why.error))

/-- Without a server. The display does not exist and neither does the file, so a refusal that names the grant
was made before either was tried. The twin has the grant and gets the error of the system. -/
private def offline (dir : System.FilePath) : IO Nat := do
  unless target == .linuxX11 do return 0
  let gone := (dir / "missing").toString
  let cfg : Driver.Config := {display := some ":4294967295",authority := some gone}
  let kept := (dir / "kept").toString
  IO.FS.writeBinFile kept (record "4294967295" method "0123456789abcdef".toUTF8)
  let system := fun (r : Except String Stats) => match r with
    | .ok _ => false
    | .error e => !refusedBy .display (.error e) && !refusedBy .authority (.error e)
  let a ← expect "start: the display is not granted" (refusedBy .display (← start cfg ⟨.only 7,.any⟩))
  let b ← expect "start: the file is not granted" (refusedBy .authority (← start cfg ⟨.any,.only kept⟩))
  let c ← expect "start: a granted file is missing" (system (← start cfg ⟨.only most,.only gone⟩))
  let d ← expect "start: a granted display does not answer"
    (system (← start {cfg with authority := some kept} ⟨.only most,.only kept⟩))
  return a + b + c + d

/-! ## The sealed start (docs/restricted-linux.md) -/

/-- What the launcher may give to a sealed program, and other forms of the same. -/
private def arguments : List (List String × Option (Nat × String)) := [
  (["7","/run/auth"],some (7,"/run/auth")),
  (["0","/run/auth"],some (0,"/run/auth")),
  (["07","/run/auth"],none),(["+7","/run/auth"],none),(["7_0","/run/auth"],none),(["","/run/auth"],none),
  ([":7","/run/auth"],none),(["7","run/auth"],none),(["7",""],none),
  (["7"],none),(["7","/run/auth","x"],none),([],none)]

/-- This process has no launcher, so also the start with the right names ends, and it ends in the seal. The other
two differ from it in one name, and end before. -/
private def unsealed (dir : System.FilePath) : IO Nat := do
  let mut bad := 0
  for (args,want) in arguments do
    bad := bad + (← expect s!"sealed: arguments {args}" ((sealedArguments args).toOption == want))
  unless target == .linuxX11 do return bad
  let kept := (dir / "sealed").toString
  IO.FS.writeBinFile kept (record "4294967295" method "0123456789abcdef".toUTF8)
  let start := fun (number : Nat) (file : String) => do
    let cfg : Driver.Config := {display := some ":4294967295",authority := some kept}
    let act := runSealed Hello.profile Hello.program
      {cfg with size := ⟨96,64⟩,sharedMemory := false,stopAfter := some 20000000} number file
    return (← act.toBaseIO).mapError toString
  let r ← start most kept
  bad := bad + (← expect "sealed: no launcher" (match r with
    | .ok _ => false
    | .error e => (e.splitOn "sealed display").length > 1))
  bad := bad + (← expect "sealed: another display" (refusedBy .display (← start 7 kept)))
  bad := bad + (← expect "sealed: another file" (refusedBy .authority (← start most (kept ++ "x"))))
  return bad

/-- On a private server, with `LGTK_TEST_DISPLAY` and `LGTK_TEST_AUTH` equal to `DISPLAY` and `XAUTHORITY`.
Each refused start is one change away from the start that draws a frame. -/
def live : IO UInt32 := do
  let some display ← IO.getEnv "LGTK_TEST_DISPLAY" | throw (.userError "missing LGTK_TEST_DISPLAY")
  let some file ← IO.getEnv "LGTK_TEST_AUTH" | throw (.userError "missing LGTK_TEST_AUTH")
  unless (← IO.getEnv "DISPLAY") == some display && (← IO.getEnv "XAUTHORITY") == some file do
    throw (.userError "the environment names another display")
  let .ok (number,_) := Startup.display display | throw (.userError "not a local display")
  let pinned : Native.Grant := ⟨.only number,.only file⟩
  let named : Driver.Config := {display := some display,authority := some file}
  let runs := fun (name : String) (cfg : Driver.Config) => do
    let r ← start cfg pinned
    expect s!"live: {name} ({(r.map fun s => s!"{s.frames} frames").toOption.getD "failed"})"
      (r matches .ok {code := 0,frames := _+1,..})
  let refuses := fun (name : String) (why : Refusal) (cfg : Driver.Config) (g : Native.Grant) => do
    expect s!"live: {name}" (refusedBy why (← start cfg g))
  let mut bad := 0
  bad := bad + (← runs "named by the settings" named)
  bad := bad + (← runs "named by the environment" {})
  bad := bad + (← refuses "another display granted" .display named {pinned with displays := .only (number+1)})
  bad := bad + (← refuses "another display granted, environment" .display {} {pinned with displays := .only (number+1)})
  bad := bad + (← refuses "another file granted" .authority named {pinned with authority := .only (file ++ "x")})
  bad := bad + (← refuses "another file granted, environment" .authority {}
    {pinned with authority := .only (file ++ "x")})
  -- A copy with the right password is another file.
  bad := bad + (← IO.FS.withTempDir fun dir => do
    let copy := (dir / "copy").toString
    IO.FS.writeBinFile copy (← IO.FS.readBinFile file)
    let a ← refuses "a copy of the file" .authority {named with authority := some copy} pinned
    let r ← start {named with authority := some copy} {pinned with authority := .only copy}
    return a + (← expect "live: the copy, granted" (r matches .ok {code := 0,..})))
  bad := bad + (← refuses "nothing granted" .display named {})
  bad := bad + (← runs "again after the refusals" named)
  IO.println s!"native request, live: {if bad == 0 then "ok" else s!"{bad} failure(s)"}"
  return if bad == 0 then 0 else 1

/-- Requests for the display and its authority file. -/
def suite : Suite where
  name := "backend.native-request"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "native request font" false
    let a ← decision
    let b ← hosted (.single face)
    let (c,d,e) ← IO.FS.withTempDir fun dir => return (← files dir,← offline dir,← unsealed dir)
    return a + b + c + d + e

end Tests.Backend.NativeRequest
