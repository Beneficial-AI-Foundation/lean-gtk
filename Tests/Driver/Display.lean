import LeanGtk.App.Hello
import LeanGtk.Driver.App
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Local display configuration and optional live driver checks (Plan.md §3.4, §4.10–11)

No ordinary test opens a display. Run with the two private test grants
described in Tests.Driver.Posix to exercise the native event loop.
-/

namespace Tests.Driver.Display
open LeanGtk LeanGtk.X11

private def addresses : Bool := Id.run do
  let .ok (0,0) := Startup.display ":0" | return false
  let .ok (101,1) := Startup.display "unix:101.1" | return false
  return [":1_0",":1_0.0",":0.1_0","",":",".0","0","::0","other:0","tcp:12.1","/tmp/X0",":-5",": 2",":1.",":1.2.3",
          ":1.256",":4294967296",":1/2",":00000000000000000000000000000"].all fun s =>
    !(Startup.display s).isOk

private def record (family : UInt16) (host number token : String) : ByteArray :=
  let start := ((Bytes.Writer.empty 2).u16be family).bytes
  [host,number,"MIT-MAGIC-COOKIE-1",token].foldl (fun b text =>
    b ++ ((Bytes.Writer.empty 2).u16be text.utf8ByteSize.toUInt16).bytes ++ text.toUTF8) start

private def cookies : Bool := Id.run do
  let token := "0123456789abcdef"
  let localRecord := record 256 "unit" "11" token
  let wild := record 65535 "" "11" "FEDCBA9876543210"
  let select := Startup.authority .default 11 "unit"
  for bytes in [wild ++ localRecord,localRecord ++ wild] do
    let .ok (method,data) := select bytes | return false
    if method != "MIT-MAGIC-COOKIE-1".toUTF8 || data != token.toUTF8 then return false
  -- GNOME's compositor writes both records with an empty number, which stands for any display.
  let anyLocal := record 256 "unit" "" token
  let anyWild := record 65535 "" "" "FEDCBA9876543210"
  for bytes in [anyLocal,anyLocal ++ anyWild,anyWild ++ anyLocal] do
    let .ok (_,data) := select bytes | return false
    if data != token.toUTF8 then return false
  let tiny := {Limits.default with displayReply := localRecord.size - 1}
  return (select wild).isOk && (select anyWild).isOk && !(Startup.authority tiny 11 "unit" localRecord).isOk &&
    [record 256 "unit" "12" token, record 256 "other" "11" token, record 0 "unit" "11" token,
     record 256 "other" "" token, record 0 "unit" "" token,
     record 256 "unit" "11" "short",localRecord.push 0].all fun b => !(select b).isOk

/-- What each grant accepts. `HOME` is the fourth argument's second part. Each refusal stands beside a launch
that differs in one thing and is accepted. -/
private def grants : Bool :=
  let run := fun (g : Native.Grant) address file (env : Native.Environment) =>
    match Native.request g address file env with
    | .error e => .error e
    | .ok r => .ok (r.plan.connect.number.toNat,r.plan.screen,r.plan.authority.map fun a => (a.path,a.required))
  let pinned : Native.Grant := ⟨.only 7,.only "/run/auth"⟩
  let file := some "/run/auth"
  let is := fun (a b : Except Native.Refusal (Nat × Nat × Option (String × Bool))) => match a,b with
    | .ok a,.ok b => a == b
    | .error a,.error b => a == b
    | _,_ => false
  is (run pinned ":7.1" file {}) (.ok (7,1,some ("/run/auth",true))) &&
  is (run pinned ":8" file {}) (.error .display) &&
  is (run pinned ":7" (some "/run/other") {}) (.error .authority) &&
  is (run pinned ":7" none {authority := file}) (.ok (7,0,some ("/run/auth",true))) &&
  is (run pinned ":7" none {home := some "/home/a"}) (.error .authority) &&
  is (run pinned ":7" (some "") {}) (.ok (7,0,none)) &&
  is (run {displays := .any} ":7" (some "") {}) (.ok (7,0,none)) &&
  is (run {displays := .any} ":7" file {}) (.error .authority) &&
  is (run {authority := .any} ":7" file {}) (.error .display) &&
  is (run .ordinary ":4294967295" none {home := some "/home/a"})
    (.ok (0xffffffff,0,some ("/home/a/.Xauthority",false))) &&
  is (run .ordinary ":1" none {authority := some "",home := some "/home/a"}) (.ok (1,0,some ("",true))) &&
  is (run .ordinary ":1" none {}) (.ok (1,0,none)) && !(run .ordinary "host:1" file {}).isOk &&
  (Native.select .ordinary 4294967296 0 none matches .error (.address _))

/-- The same names as in `Tests/Backend/ShimPaths.c`, which looks at the address that the C shim makes. -/
private def paths : Bool :=
  [(0,"0"),(10,"10"),(99,"99"),(0x7fffffff,"2147483647"),(0x80000000,"2147483648"),(0xffffffff,"4294967295")].all
    fun (n,digits) => LeanGtk.Driver.Posix.displayName n == some (("/tmp/.X11-unix/X" ++ digits).toUTF8.push 0)

private def chain : Program Nat Nat Nat Nat where
  init := (0,[.task ⟨fun _ => 1⟩])
  update msg _ := match msg with
    | 1 => (1,[.app 2])
    | 3 => (3,[.after 3000000 4])
    | 4 => (4,[.app 5,.quit])
    | _ => (0,[])
  onEffect _ reply := some reply
  scene n := Window "Chain" (Text (toString n))

private def live (address file : String) : IO Nat := do
  let cfg : LeanGtk.Driver.Config := {
    size := ⟨96,64⟩, display := some address, authority := some file, stopAfter := some 2000000000 }
  let effects ← IO.mkRef #[]
  let stats ← LeanGtk.Driver.run chain cfg fun e => do
    effects.modify (·.push e)
    return some (e+1)
  let a ← expect "task, app, effectDone, timer, quit" (stats.code == 0 && (← effects.get) == #[2,5])
  let program := App.simple () (fun _ => Text "Timed") "Timed"
  let code ← App.run program {cfg with stopAfter := some 20000000}
  let b ← expect "idle window stops on deadline" (code == 0 && stats.frames > 0)
  -- A restricted start with both resources pinned, and the same start with one of them pinned elsewhere.
  let .ok (number,_) := Startup.display address | return ← expect "test address" false
  let start := fun (native : Native.Grant) (cfg : LeanGtk.Driver.Config) => do
    try
      let stats ← LeanGtk.Driver.runRestricted Hello.profile Hello.program
        {cfg with sharedMemory := false,stopAfter := some 20000000} (native := native)
      return (stats.code == 0 && stats.frames > 0,"")
    catch e => return (false,toString e)
  let refusal := fun (r : Native.Refusal) => (false,toString (IO.userError (toString r.error)))
  let named := {cfg with display := some address,authority := some file}
  let pinned : Native.Grant := ⟨.only number,.only file⟩
  let c ← expect "restricted start, pinned" ((← start pinned named) == (true,""))
  let d ← expect "restricted start, another display"
    ((← start {pinned with displays := .only (number+1)} named) == refusal .display)
  let e ← expect "restricted start, another file"
    ((← start {pinned with authority := .only (file ++ "x")} named) == refusal .authority)
  let f ← expect "restricted start without a native grant" ((← start {} named) == refusal .display)
  return a + b + c + d + e + f

/-- Local-only selection and an opt-in private native server. -/
def suite : Suite where
  name := "driver.display"
  run := do
    let a ← expect "local display address" addresses
    let b ← expect "authority scope, preference and limits" cookies
    let c ← expect "native grants of a launch" grants
    let d ← expect "names of display sockets" paths
    let a := a + c + d
    let some display ← IO.getEnv "LGTK_TEST_DISPLAY" | return a + b
    let some file ← IO.getEnv "LGTK_TEST_AUTH" | return a + b + 1
    return a + b + (← live display file)

end Tests.Driver.Display
