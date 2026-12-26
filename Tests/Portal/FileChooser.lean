import LeanGtk.Backend.Portal.FileChooser
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # The file dialog of the desktop portal (Plan.md §4.10 B-1 and B-2, §4.11 C-3)

Every call and answer passes through the bytes of the bus. The answers have the form that the portal's
documentation gives, with the keys `choices` and `current_filter` that real portals add. -/

namespace Tests.Portal.FileChooser
open LeanGtk LeanGtk.DBus LeanGtk.DBus.Wire Tests.Kit
open LeanGtk.Portal.FileChooser

private def lim := Limits.default
private def owner := ":1.7"
private def caller := ":1.4"
private def desktop := "/org/freedesktop/portal/desktop"
private def handle := desktop ++ "/request/1_4/token_2"
private def str (s : String) : Wire.Value := .atom (.string s)
private def header (k : UInt8) (s : String) := Message.field k "s" (str s)

private def images : DialogRequest := {id := 3,mode := .openFile,title := "Öffnen…",types := ["png","JPG","mp3"]}
private def anyFile : DialogRequest := {id := 4,mode := .openFile}
private def save : DialogRequest := {id := 5,mode := .saveFile,title := "Save",types := ["nes"]}
private def folder : DialogRequest := {id := 6,mode := .directory,title := "Folder",types := ["png"]}

private def wire (call : Client.Call) : Result Message := do
  let hello ← Client.hello lim
  let fields := [Message.field 5 "u" (.atom (.uint32 1)),header 6 caller,header 7 Client.bus]
  let bytes ← Message.encode lim ⟨.little,2,1,8,Export.withSignature "s" fields,[str caller]⟩
  let .done client _ _ ← hello.state.receive bytes | throw (.invalidArgument "Hello")
  Message.decode lim (← client.call call).bytes

private def reply (tag : String) (body : List Wire.Value) (sender := owner) : Result Session.Event := do
  let fields := [Message.field 5 "u" (.atom (.uint32 2)),header 6 caller,header 7 sender]
  let bytes ← Message.encode lim ⟨.big,2,1,12,Export.withSignature tag fields,body⟩
  return .returned 2 (← Message.decode lim bytes)

private def signal (code : UInt32) (results : List (Atom × Wire.Value)) (at_ := handle) (sender := owner)
    (member := "Response") : Result Session.Event := do
  let headers := [Message.field 1 "o" (.atom (.objectPath at_)),header 7 sender,header 6 caller,
    header 2 "org.freedesktop.portal.Request",header 3 member]
  let bytes ← Message.encode lim ⟨.little,4,1,20,Export.withSignature "ua{sv}" headers,
    [.atom (.uint32 code),.dict results]⟩
  return .signal sender (← Message.decode lim bytes)

private def request (d : DialogRequest) : Result Request :=
  prepare lim owner caller "token_2" d "x11:2a0001f" 4

private def pending (d : DialogRequest) : Result Pending := do
  (← request d).confirm 2 (← reply "o" [.atom (.objectPath handle)])

/-- What a portal really sends besides the URIs. -/
private def extras : List (Atom × Wire.Value) :=
  [(.string "choices",.variant "a(ss)" (.array [])),
   (.string "current_filter",.variant "(sa(us))"
     (.record [str "PNG",.array [.record [.atom (.uint32 0),str "*.png"]]])),
   (.string "writable",.variant "b" (.atom (.boolean true)))]

private def list (uris : List String) : List (Atom × Wire.Value) :=
  [(.string "uris",.variant "as" (.array (uris.map str)))]

/-- The answer to a dialog, or `none` where the message does not get through the codec or is not for it. -/
private def answer (d : DialogRequest) (event : Result Session.Event) : Option Completion := do
  (← (pending d).toOption).answer lim (← event.toOption)

private def chose (d : DialogRequest) (uris : List String) (path : String) : Bool :=
  answer d (signal 0 (extras ++ list uris)) == some (.selected ⟨path,d⟩)

private def fails (d : DialogRequest) (results : List (Atom × Wire.Value)) (code : UInt32 := 0) : Bool :=
  answer d (signal code results) matches some (.failed ..) &&
    (answer d (signal code results)).any (·.dialog == d)

private def options (d : DialogRequest) (member : String) (rest : List (Atom × Wire.Value)) : Bool := Id.run do
  let .ok r := request d | return false
  let .ok m := wire r.call | return false
  return m.kind == 1 && Export.text m 1 == some desktop && Export.text m 6 == some owner &&
    Export.text m 2 == some "org.freedesktop.portal.FileChooser" && Export.text m 3 == some member &&
    Export.text m 8 == some "ssa{sv}" && r.handle == handle && r.dialog == d &&
    Value.sameList m.body [str "x11:2a0001f",str d.title,
      .dict ((.string "handle_token",.variant "s" (str "token_2")) :: rest)]

private def calls : Bool :=
  let entry := fun (g : String) => Wire.Value.record [.atom (.uint32 0),str g]
  let filters := fun name globs => [(Atom.string "filters",Wire.Value.variant "a(sa(us))"
    (.array [.record [str name,.array (globs.map entry)]]))]
  options images "OpenFile"
    (filters "*.png *.JPG *.mp3" ["*.[pP][nN][gG]","*.[jJ][pP][gG]","*.[mM][pP]3"]) &&
  options anyFile "OpenFile" [] &&
  options save "SaveFile" (filters "*.nes" ["*.[nN][eE][sS]"]) &&
  options folder "OpenFile" [(.string "directory",.variant "b" (.atom (.boolean true)))]

/-- The filter for `png`, written by hand from the marshalling rules. -/
private def filterBytes : Bool :=
  let expected : ByteArray := ⟨#[39,0,0,0, 0,0,0,0, 5,0,0,0]⟩ ++ "*.png".toUTF8 ++ ⟨#[0, 0,0, 23,0,0,0,
    0,0,0,0, 14,0,0,0]⟩ ++ "*.[pP][nN][gG]".toUTF8 ++ ⟨#[0]⟩
  match Signature.ofString "a(sa(us))" with
  | .ok sig => (Value.encode lim .little sig [.array [filter ["png"]]]).toOption == some expected
  | .error _ => false

private def refusals : Bool :=
  let bad := fun (r : Result Request) => !r.isOk
  let long := String.ofList (List.replicate 4097 'a')
  bad (request {anyFile with title := "a\x00b"}) && bad (request {anyFile with title := long}) &&
  (request {anyFile with title := (long.drop 1).toString}).isOk &&
  bad (request {anyFile with types := ["*"]}) && bad (request {anyFile with types := [""]}) &&
  bad (request {anyFile with types := List.replicate 17 "a"}) &&
  bad (prepare lim owner caller "t" folder) && bad (prepare lim owner caller "t" folder "" 2) &&
  (prepare lim owner caller "t" folder "" 3).isOk && (prepare lim owner caller "t" anyFile).isOk &&
  bad (prepare lim "org.example.A" caller "t" anyFile) && bad (prepare lim owner "x" "t" anyFile) &&
  ["","a/b","a.b"].all (fun t => bad (prepare lim owner caller t anyFile)) &&
  ["x11:","x11:0","x11:0x1f","x11:123456789","wayland:1","x11:1g"].all (fun p =>
    bad (prepare lim owner caller "t" anyFile p)) &&
  bad (prepare {lim with paragraphBytes := 3} owner caller "t" save) &&
  parentWindow 0 == "" && parentWindow 0x2a0001f == "x11:2a0001f" &&
  (prepare lim owner caller "t" anyFile (parentWindow 0xffffffff)).isOk

private def versions : Bool := Id.run do
  let .ok call := askVersion owner | return false
  let .ok m := wire call | return false
  if Export.text m 2 != some "org.freedesktop.DBus.Properties" || Export.text m 3 != some "Get" ||
      !Value.sameList m.body [str "org.freedesktop.portal.FileChooser",str "version"] then return false
  let read := fun serial (e : Result Session.Event) => (e.bind (readVersion owner serial)).toOption
  let number := Wire.Value.variant "u" (.atom (.uint32 4))
  return read 2 (reply "v" [number]) == some 4 && read 3 (reply "v" [number]) == none &&
    read 2 (reply "v" [number] ":1.8") == none && read 2 (reply "v" [.variant "s" (str "4")]) == none &&
    read 2 (reply "u" [.atom (.uint32 4)]) == none && !(askVersion "org.example.A").isOk

private def confirming : Bool := Id.run do
  let .ok r := request images | return false
  let ok := fun serial (e : Result Session.Event) => (e.bind (r.confirm serial)).isOk
  let good := reply "o" [.atom (.objectPath handle)]
  return ok 2 good && !ok 1 good && !ok 0 good && !ok 2 (reply "o" [.atom (.objectPath "/other")]) &&
    !ok 2 (reply "o" [.atom (.objectPath handle)] ":1.8") && !ok 2 (reply "s" [str handle]) &&
    !ok 2 (signal 0 [])

private def choices : Bool :=
  chose images ["file:///home/u/a.png"] "/home/u/a.png" &&
  chose images ["file:///home/u/A.PnG"] "/home/u/A.PnG" &&
  chose images ["file:///home/u/%C3%9Cbung%201%25.jpg"] "/home/u/Übung 1%.jpg" &&
  chose images ["file://localhost/tmp/x.mp3"] "/tmp/x.mp3" &&
  chose images ["file:///run/user/1000/doc/3f2a/a.png"] "/run/user/1000/doc/3f2a/a.png" &&
  chose anyFile ["file:///etc/passwd"] "/etc/passwd" &&
  chose save ["file:///home/u/new.nes"] "/home/u/new.nes" &&
  chose folder ["file:///home/u/Bilder"] "/home/u/Bilder" && chose folder ["file:///"] "/"

private def refused : Bool :=
  -- Not a file of this machine, or a name that the toolkit does not take.
  ["file://server/share/a.png","https://example.org/a.png","sftp://h/a.png","/home/u/a.png","",
    "file:///a%0Ab.png","file:///a%00.png","file:///a%2Fb.png","file:///a%FF.png","file:///a%.png",
    "file:///a/../b.png","file:///a.png?x","file:///a.png#x","file:///Übung.png",
    "file:///a.gif","file:///png","file:///a.png/",
    -- One text that a list of URIs would read as one file or two.
    "#x\nfile:///a.png","file:///a.png\r\n","file:///a.png\nfile:///b.png"].all
      (fun uri => fails images (list [uri])) &&
  fails anyFile (list ["file:///home/"]) && fails anyFile (list ["file:///"]) &&
  fails save (list ["file:///home/u/new"]) &&
  -- None, or more than one.
  fails images (list []) && fails images [] && fails images extras &&
  fails images (list ["file:///a.png","file:///b.png"]) && fails images (list ["file:///a.png",""]) &&
  -- Another type than the documentation says.
  [.variant "s" (str "file:///a.png"),.variant "ao" (.array [.atom (.objectPath "/a")]),
    .variant "v" (.variant "as" (.array [str "file:///a.png"])),.variant "aas" (.array [.array [str "x"]]),
    .variant "u" (.atom (.uint32 0))].all (fun v => fails images [(.string "uris",v)])

private def endings : Bool :=
  let good := list ["file:///a.png"]
  answer images (signal 1 good) == some (.cancelled images) &&
  answer images (signal 1 []) == some (.cancelled images) &&
  [2,3,256,0xffffffff].all (fun code => fails images good code) &&
  -- Signals for somebody else leave the dialog open.
  answer images (signal 0 good (handle ++ "3")) == none &&
  answer images (signal 0 good handle ":1.8") == none &&
  answer images (signal 0 good handle owner "Request") == none &&
  answer images (reply "ua{sv}" [.atom (.uint32 0),.dict good]) == none

private def hostile : Bool := Id.run do
  let key := Atom.string "uris"
  let one := Wire.Value.variant "as" (.array [str "file:///a.png"])
  -- The codec does not let a double key through, and neither does the reader behind it.
  if (signal 0 [(key,one),(key,one)]).isOk || (chosen lim images [(key,one),(key,one)]).isOk then return false
  if !(chosen lim images [(key,one)]).isOk then return false
  if outcome lim images [] matches .failed .. then pure () else return false
  -- Many files are refused without reading them, and a long name by the limit.
  if !fails images (list (List.replicate 100000 "file:///a.png")) then return false
  let name := "file:///" ++ String.ofList (List.replicate 100000 'a') ++ ".png"
  if !chose images [name] (name.drop 7).toString then return false
  return !(chosen {lim with clipboard := 1000} images (list [name])).isOk

/-- A reader of the patterns that are sent: `*` at the start, sets in brackets, and plain letters. -/
private def matchesGlob (pattern name : List Char) : Bool :=
  let rec here : List Char → List Char → Bool
    | [],[] => true
    | '[' :: a :: b :: ']' :: p,c :: s => (c == a || c == b) && here p s
    | a :: p,c :: s => a == c && here p s
    | _,_ => false
  match pattern with
  | '*' :: p => (List.range (name.length + 1)).any fun n => here p (name.drop n)
  | p => here p name

private def text (alphabet : String) (most : Nat) : Gen String := do
  let cs := alphabet.toList
  return String.ofList ((← Gen.listOf most (Gen.nat (cs.length - 1))).map fun i => cs.getD i 'a')

private def genName : Gen (List String × String) := do
  let types ← Gen.listOf 3 (text "aAbB1" 2)
  return (types.filter (· != ""),(← text "aAbB1.é" 5) ++ "." ++ (← text "aAbB1." 2))

/-- The filter offers exactly the files that a grant can name. -/
private def globsAgree : List String × String → Bool := fun (types,name) =>
  let d : DialogRequest := {id := 1,mode := .openFile,types}
  types.isEmpty || d.types.any (fun t => matchesGlob (glob t).toList name.toList) == d.allows name

private def percent (s : String) : String :=
  let digit := fun (n : Nat) => "0123456789ABCDEF".toList.getD n '0'
  String.ofList (s.toUTF8.toList.flatMap fun b =>
    let c := Char.ofNat b.toNat
    if b < 128 && (c.isAlphanum || c == '/' || c == '.') then [c]
    else ['%',digit (b.toNat / 16),digit (b.toNat % 16)])

private def genPath : Gen (Nat × String) := do
  let ending ← Gen.nat 3
  return (← Gen.nat 2,"/" ++ (← text "aZ/. %#ü日\n\\" 12) ++ [".png",".PNG",".gif",""].getD ending "")

/-- Any path, escaped by an encoder of this file, comes back unchanged if it may, and else fails. -/
private def pathsReturn : Nat × String → Bool := fun (mode,path) =>
  let d := [images,save,folder].getD mode images
  let d := {d with types := ["png"]}
  let good := FileDrop.validPath path &&
    (d.mode == .directory || (path.toLower.endsWith ".png" && !path.endsWith "/"))
  if good then chose d ["file://" ++ percent path] path else fails d (list ["file://" ++ percent path])

/-- Calls, answers and their refusals, without a bus. -/
def suite : Suite where
  name := "portal.filechooser"
  run := do
    let checks := [("open, save and folder calls",calls),("bytes of a filter",filterBytes),
      ("refused requests and parents",refusals),("version of the portal",versions),
      ("handle of the request",confirming),("one local file",choices),("unusable answers",refused),
      ("cancel, other codes and foreign signals",endings),("double keys and large answers",hostile)]
    let mut failures := 0
    for (name,ok) in checks do failures := failures + (← expect name ok)
    let seed ← envSeed
    failures := failures + (← checkWith s!"patterns agree with the check of a grant (seed {seed})" genName
      (fun _ => []) globsAgree 2000 seed)
    failures := failures + (← checkWith s!"paths return from their URI (seed {seed})" genPath (fun _ => [])
      pathsReturn 2000 seed)
    return failures

end Tests.Portal.FileChooser
