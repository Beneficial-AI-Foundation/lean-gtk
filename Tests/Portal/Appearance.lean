import LeanGtk.Backend.X11.Loop
import LeanGtk.Driver.Assets
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Live settings through authenticated D-Bus frames (Plan.md §4.9, §4.10) -/

namespace Tests.Portal.Appearance
open LeanGtk LeanGtk.DBus LeanGtk.DBus.Wire

private def lim := {Limits.default with displayReply := 2048,eventQueue := 3}
private def cfg := LeanGtk.Portal.Appearance.config lim ⟨.path "/tmp/bus".toUTF8,none⟩
  {dark := some true,textScale := some (5/4)}
private abbrev S := Pump.State LeanGtk.Portal.Appearance.State X11.XSettings.Preferences Appearance lim
private def str (k : UInt8) (v : String) := Message.field k "s" (.atom (.string v))
private def subject := "org.freedesktop.portal.Desktop"

private def reply (n : UInt32) (sender := Client.bus) (sig := "") (body : List Wire.Value := []) :
    Result ByteArray := do
  let fields := [Message.field 5 "u" (.atom (.uint32 n)),str 7 sender,str 6 ":1.4"]
  Message.encode lim ⟨.little,2,1,n+10,Export.withSignature sig fields,body⟩

private def signal (sender path iface member sig : String) (body : List Wire.Value) : Result ByteArray :=
  let fields := [Message.field 1 "o" (.atom (.objectPath path)),str 2 iface,str 3 member,str 7 sender]
  Message.encode lim ⟨.big,4,1,30,Export.withSignature sig fields,body⟩

private def change (old newName : String) (sender := Client.bus) :=
  signal sender "/org/freedesktop/DBus" Client.bus "NameOwnerChanged" "sss"
    [.atom (.string subject),.atom (.string old),.atom (.string newName)]

private def setting (owner : String) (n : UInt32) :=
  signal owner "/org/freedesktop/portal/desktop" "org.freedesktop.portal.Settings"
    "SettingChanged" "ssv" [.atom (.string "org.freedesktop.appearance"),
      .atom (.string "color-scheme"),.variant "u" (.atom (.uint32 n))]

private def snapshot (n : UInt32) (owner : String) :=
  reply n owner "a{sa{sv}}" [.dict [(.string "org.freedesktop.appearance",.dict [
    (.string "color-scheme",.variant "u" (.atom (.uint32 1))),
    (.string "contrast",.variant "u" (.atom (.uint32 1)))])]]

private def bad := Error.invalidArgument "unexpected settings transcript"

private def flush (s : S) (member := "") (peer := Client.bus) : Result S := do
  let some (bytes,0) := s.write? | throw bad
  if !member.isEmpty then
    let m ← Message.decode lim bytes
    if Export.text m 3 != some member || Export.text m 6 != some peer then throw bad
  return (← Pump.step s (.written bytes.size)).state

private def feed (s : S) (bytes : Result ByteArray) (expected : Array Appearance := #[]) :
    Result S := do
  let out ← Pump.step s (.read (← bytes))
  if out.messages != expected then throw bad
  return out.state

private def ready : Result S := do
  let s ← flush (← Pump.start lim cfg 1000)
  let s ← flush (← feed s (.ok "OK 0123456789abcdef0123456789abcdef\r\n".toUTF8))
  let s ← flush (← feed s (reply 1 Client.bus "s" [.atom (.string ":1.4")])) "AddMatch"
  let s ← flush (← feed s (reply 2)) "GetNameOwner"
  let s ← feed s (change ":1.6" ":1.7")
  let s ← flush (← feed s (reply 3 Client.bus "s" [.atom (.string ":1.6")])) "AddMatch"
  flush (← feed s (reply 4)) "ReadAll" ":1.7"

private def live : Result Bool := do
  let s ← ready
  let s ← feed s (setting ":1.7" 2)
  let light : Appearance := {highContrast := true,textScale := 5/4}
  let s ← feed s (snapshot 5 ":1.7") #[light]
  let s ← feed s (change ":1.7" ":1.8" ":1.9")
  let s ← feed s (setting ":1.8" 1)
  let s ← feed s (setting ":1.7" 2)
  let s ← feed s (setting ":1.7" 1) #[{light with dark := true}]
  let out ← Pump.step s (.application {textScale := some 2})
  if out.messages != #[{light with dark := true,textScale := 2}] then return false
  let closed ← Pump.step (← Pump.step out.state .eof).state .pump
  return closed.state.closed && closed.messages == #[{textScale := 2}]

private def replacement : Result Bool := do
  let s ← ready
  let s ← flush (← feed s (change ":1.7" ":1.8")) "RemoveMatch"
  let s ← feed s (snapshot 5 ":1.7")
  let s ← feed s (change ":1.8" ":1.9")
  let s ← flush (← feed s (reply 6)) "AddMatch"
  let s ← flush (← feed s (reply 7)) "ReadAll" ":1.9"
  let s ← feed s (snapshot 8 ":1.9") #[{dark := true,highContrast := true,textScale := 5/4}]
  let s ← flush (← feed s (change ":1.9" "") #[cfg.initial.current]) "RemoveMatch"
  let s ← feed s (reply 9)
  return s.canSubmit && s.model.current == cfg.initial.current

namespace Native

private def grant : Driver.Bus Nat Unit := Driver.settings cfg.address
private abbrev Bus := Driver.Loop.State grant.Model Nat Unit Empty Unit
private abbrev X := X11.Multi.State Nat Unit Empty Unit .default

private def app : Program Nat Unit Empty Unit where
  init := (0,[])
  update _ n := (n+1,[])
  subscriptions _ := [.appearance fun _ => ()]
  scene _ := Window "Settings" (Button "Hi" ())

private def write (s : Bus) (bytes : Result ByteArray) (member := "") : Option Bus := do
  let s := s.serviceStep (.read (← bytes.toOption)) 0
  let (b,0) ← (← s.service).pump.write? | none
  unless member.isEmpty do
    guard (Export.text (← (Message.decode .default b).toOption) 3 == some member)
  return s.serviceStep (.written b.size) 0

private def connected : Option Bus := do
  let b ← (Driver.Loop.start (Driver.Loop.snapshots grant.config) 1000 0).toOption
  let (auth,0) ← b.pump.write? | none
  let s : Bus := {service := some b}
  let s ← write (s.serviceStep (.written auth.size) 0) (.ok "OK 0123456789abcdef0123456789abcdef\r\n".toUTF8)
  let s ← write s (reply 1 Client.bus "s" [.atom (.string ":1.4")]) "AddMatch"
  let s ← write s (reply 2) "GetNameOwner"
  let s ← write s (reply 3 Client.bus "s" [.atom (.string ":1.7")]) "AddMatch"
  let s ← write s (reply 4) "ReadAll"
  let bytes ← (reply 5 ":1.7" "a{sa{sv}}" [.dict [(.string "org.freedesktop.appearance",.dict [
    (.string "color-scheme",.variant "u" (.atom (.uint32 2)))])]]).toOption
  return s.serviceStep (.read bytes) 0

private def frame (xs : Array UInt8) : ByteArray := ⟨xs ++ Array.replicate (32-xs.size) 0⟩

-- Xft/DPI is in 1024ths. Both theme names occupy twelve padded bytes.
private def property (n atom : UInt8) (dark : Bool) : ByteArray :=
  let serial : UInt8 := if dark then 2 else 1
  let dpi : UInt8 := if dark then 144 else 120
  let theme := if dark then "Adwaita-dark" else "Winter-light"
  let data := (⟨#[0,0,0,0,serial,0,0,0,2,0,0,0,1,0,13,0]⟩ : ByteArray) ++
    "Net/ThemeName".toUTF8 ++ ⟨#[0,0,0,serial,0,0,0,12,0,0,0]⟩ ++ theme.toUTF8 ++
    ⟨#[0,0,7,0]⟩ ++ "Xft/DPI".toUTF8 ++ ⟨#[0,serial,0,0,0,0,dpi*4,dpi/64,0]⟩
  frame #[1,8,n,0,(data.size/4).toUInt8,0,0,0,atom,0,0,0,0,0,0,0,data.size.toUInt8] ++ data

-- Answer only issued requests, including the discovery and grab barriers.
private def drive (x : X) (input : X11.Multi.Input Unit Unit) (dark := false) : Option X := do
  let mut x := x
  let mut event := input
  for _ in [:100] do
    let (next,out) ← (X11.Multi.step x event).toOption
    guard (out.exit.isNone && out.outputs.all (·.errors.isEmpty))
    x := next
    event := .pump
    if out.more then continue
    let c := (← x.session).client
    let some (op,i) := c.seq.pending.zipIdx.find? (·.1.reply.isSome) | return x
    let n := (c.seq.acknowledged+i+1).toUInt8
    let data ← match op.opcode with
      | 16 => some (frame #[1,0,n,0,0,0,0,0,100+n])
      | 98 | 119 | 43 => some (frame #[1,0,n])
      | 101 => some (frame #[1,2,n,0,4] ++ (X11.Wire.Values.ofList 0 [97,65,98,66]).words)
      | 3 => some (frame #[1,0,n,0,3,0,0,0,53,0,0,0,1] ++ ⟨Array.replicate 12 0⟩)
      | 23 => some (frame #[1,0,n,0,0,0,0,0,90])
      | 20 => do
        if !c.settings.any (·.owner.isSome) then pure (frame #[1,0,n])
        else pure (property n (← c.atoms.lookup "_XSETTINGS_SETTINGS".toUTF8).toUInt8 dark)
      | _ => none
    event := .display data
  none

private def start (face : Face .default) : Option X := do
  let screen : X11.Wire.Setup.Screen :=
    ⟨42,44,0xffffff,0,0,320,240,100,80,1,1,53,0,false,24,
      #[⟨24,#[⟨53,4,8,256,0xff0000,0xff00,0xff⟩]⟩]⟩
  let c ← (X11.Client.start .default
    ⟨1,256,15,0,{},65535,false,false,32,32,8,9,#[⟨24,32,32⟩],#[screen]⟩).toOption
  let config : X11.Startup.Config := {title := "",size := ⟨80,40⟩,xsettings := true}
  let (x,_) ← (X11.Multi.start app {startup := config,fonts := .single face}).toOption
  let session ← (X11.MultiSession.start config c).toOption
  drive {x with session := some session} .pump

private def deliver (s : Bus) (x : X) : Option (Bus × X) := do
  let (s,.clock t) := s.next x {} 0 | none
  let x ← drive x (.clock t)
  let (s,.settings prefs) := s.next x {} 0 | none
  return (s,← drive x (.settings prefs))

private def check (x : X) (dark : Bool) (scale : Rat) (count : Nat) : Option ByteArray := do
  let state := (← x.runtime).state
  guard (state.model == count && state.appearance == {dark,textScale := scale})
  return (← (← state.lookup .main).front).surface.bytes

private def scenario (face : Face .default) : Option Unit := do
  let x ← start face
  let light ← check x false (5/4) 1
  let c := (← x.session).client
  let atom := (← c.atoms.lookup "_XSETTINGS_SETTINGS".toUTF8).toUInt8
  let update := X11.Multi.Input.display (frame #[28,0,(c.seq.next-1).toUInt8,0,90,0,0,0,atom])
  let baseline ← check (← drive x update true) true (3/2) 2
  -- Explicit light initially equals the default. It must still mask the
  -- next XSETTINGS theme without suppressing that update's text scale.
  let (s,x) ← deliver (← connected) x
  guard ((← check x false (5/4) 1) == light)
  let x ← drive x update true
  let scaled ← check x false (3/2) 2
  guard (scaled != light && scaled != baseline)
  let (s,x) ← deliver (s.serviceStep (.read (← (setting ":1.7" 1).toOption)) 0) x
  guard ((← check x true (3/2) 3) == baseline)
  let (s,x) ← deliver (s.serviceStep (.read (← (setting ":1.7" 2).toOption)) 0) x
  guard ((← check x false (3/2) 4) == scaled)
  let lost := s.serviceStep (.read (← (change ":1.7" "").toOption)) 0
  let eof := (s.serviceStep .eof 0).serviceStep .pump 0
  let failed := s.failed (.protocol "D-Bus" "lost")
  guard (lost.service.isSome && eof.service.isNone && failed.stats.busError.isSome)
  for endState in [lost,eof,failed] do
    let (done,y) ← deliver endState x
    guard (done.notices.isEmpty && (← check y true (3/2) 5) == baseline)

end Native

/-- Exercise owner discovery, races, updates and per-source fallback. -/
def suite : Suite where
  name := "portal.appearance"
  run := do
    let a ← expect "watch before ReadAll, live changes, disconnect" (live.toOption == some true)
    let b ← expect "replace pending owner, ignore stale replies and fall back" (replacement.toOption == some true)
    let .ok face := Face.parse .default Driver.FontAsset.interRegular.bytes
      | return a+b+(← expect "appearance font" false)
    let c ← expect "native portal masks and restores live XSETTINGS" (Native.scenario face).isSome
    return a+b+c

end Tests.Portal.Appearance
