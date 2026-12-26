import LeanGtk.A11y.Actions
import LeanGtk.App.Fs
import LeanGtk.Driver.Assets
import Tests.Kit.Suite

/-! # Virtual folders and file chooser controls (Plan.md §4.11 C-3) -/

namespace Tests.Widgets.FileChooser
open LeanGtk LeanGtk.FileChooser

private def rows : Array Entry := #[⟨"Logs",.directory⟩,⟨"Tea",.file⟩]

private def fresh (mode : DialogMode) (lim : Limits := .default) : Option State := do
  let .ok (.active s (some (.list t))) := start {id := 42,mode} "/Café/" lim | none
  guard (s.ticket == t && t.generation == 0 && t.directory == "/Café/")
  return s

private def ready (mode : DialogMode) : Option State := do
  let s ← fresh mode
  let .active next none := step s (.reply s.ticket (some rows)) | none
  guard (next.listing == .ready rows)
  return next

private def act (s : State) (a : Action) := step s (.user s.ticket a)

private def navigate : Bool := Id.run do
  let some s := ready .openFile | return false
  let .active top none := act s .parent | return false
  if top.ticket != s.ticket then return false
  let .active sub (some (.list t)) := act s (.select "Logs") | return false
  if t.directory != "/Café/Logs" || t.generation != 1 || sub.candidate.isSome then return false
  let .active back (some (.list u)) := act sub .parent | return false
  if u.directory != "/Café/" || u.generation != 2 then return false
  let .active delayed none := step back (.reply s.ticket (some rows)) | return false
  if delayed.listing != .loading then return false
  let .active current none := step delayed (.reply u (some rows)) | return false
  let .active stale none := step current (.user s.ticket (.select "Tea")) | return false
  let .active repeatReply none := step stale (.reply u none) | return false
  if repeatReply.candidate.isSome || repeatReply.listing != .ready rows then return false
  let .active _ none := act current (.select "Missing") | return false
  let .finished none := act current .cancel | return false
  return true

private def saves : Bool := Id.run do
  let some s := ready .saveFile | return false
  for name in ["",".","..","../escape","a/b","a\\b","a\nb",String.singleton (Char.ofNat 0),"Logs"] do
    let .active next none := act s (.edit name) | return false
    let .active _ none := act next (.confirm name) | return false
    if next.candidate.isSome then return false
  for name in ["Tea","New.txt"] do
    let .active next none := act s (.edit name) | return false
    let .active _ none := act next (.confirm "old") | return false
    let .finished (some g) := act next (.confirm name) | return false
    if g != ⟨"/Café/" ++ name,{id := 42,mode := .saveFile}⟩ then return false
  let some d := ready .directory | return false
  let .active here none := act d (.select "Tea") | return false
  let .finished (some g) := act here (.confirm "") | return false
  return g == ⟨"/Café/",{id := 42,mode := .directory}⟩

private def failures : Bool := Id.run do
  let some s := fresh .openFile | return false
  for bad in [none,some #[⟨"..",.directory⟩],some #[⟨"a/b",.file⟩],some (rows.push ⟨"Tea",.directory⟩)] do
    let .active denied none := step s (.reply s.ticket bad) | return false
    let .failed _ := denied.listing | return false
    let .active retrying (some (.list t)) := act denied .retry | return false
    if t.generation != 1 || retrying.listing != .loading then return false
  let some small := fresh .openFile {Limits.default with children := 1} | return false
  let .active large none := step small (.reply small.ticket (some rows)) | return false
  let .failed (.limitExceeded .children 2 1) := large.listing | return false
  return (fresh .openFile {Limits.default with paragraphBytes := 6}).isNone

private def perform (fonts : LayoutFonts .default) (s : State) (name : String)
    (a : A11y.Action := .activate) : Option Input := do
  let t ← ((build (s.view id).one).toLayout fonts).toOption
  let root := (← (t.place .unbounded).toOption).root
  let n ← (A11y.nodes root).find? fun n => (A11y.describe none {} n).name == name
  let .ok (.message i) := A11y.perform root n.id a | none
  return i

private def controls (fonts : LayoutFonts .default) : Bool := Id.run do
  let some s := ready .openFile | return false
  if (perform fonts s "Open").isSome then return false
  let some i := perform fonts s "Tea" | return false
  let .active chosen none := step s i | return false
  let some confirm := perform fonts chosen "Open" | return false
  let .finished (some g) := step chosen confirm | return false
  if g != ⟨"/Café/Tea",{id := 42,mode := .openFile}⟩ then return false
  let some save := ready .saveFile | return false
  return perform fonts save "File name" (.setValue "New") == some (.user save.ticket (.edit "New")) &&
    perform fonts save "Cancel" == some (.user save.ticket .cancel)

private def typed (mode : DialogMode) (types : List String) : Option State := do
  let .ok (.active s _) := start {id := 7,mode,types} "/Café" | none
  let files := #[⟨"Logs.nes",.directory⟩,⟨"Old",.directory⟩,⟨"a.nes",.file⟩,⟨"B.NES",.file⟩,⟨"c.txt",.file⟩,⟨"nes",.file⟩]
  let .active next none := step s (.reply s.ticket (some files)) | none
  return next

private def types (fonts : LayoutFonts .default) : Bool := Id.run do
  let some s := typed .openFile ["nes"] | return false
  let .ready shown := s.shown | return false
  if shown.map (·.name) != #["Logs.nes","Old","a.nes","B.NES"] then return false
  if (perform fonts s "c.txt").isSome || (perform fonts s "Folder Old").isNone then return false
  -- A message for a row that is not shown changes nothing.
  for name in ["c.txt","nes"] do
    let .active same none := act s (.select name) | return false
    if same.name != "" || {s with name}.candidate.isSome then return false
  let .active chosen none := act s (.select "B.NES") | return false
  let .finished (some g) := act chosen (.confirm "B.NES") | return false
  if g != ⟨"/Café/B.NES",s.ticket.dialog⟩ then return false
  let some save := typed .saveFile ["nes","sav"] | return false
  if (perform fonts save "Save").isSome then return false
  for (name,good) in [("new",false),("new.txt",false),("c.txt",false),("Logs.nes",false),("a.nes",true),("new.Sav",true)] do
    let .active next none := act save (.edit name) | return false
    if next.candidate != if good then some ("/Café/" ++ name) else none then return false
  let some folder := typed .directory ["nes"] | return false
  let some every := typed .openFile [] | return false
  return folder.candidate == some "/Café" && folder.shown == folder.listing && every.shown == every.listing &&
    (typed .openFile ["tar.gz"]).isNone && (typed .directory [""]).isNone

/-- All paths are data in a simulated namespace. -/
def suite : Suite where
  name := "widgets.file-chooser"
  run := do
    let .ok face := Face.parse .default Driver.FontAsset.interRegular.bytes
      | return ← expect "file chooser font" false
    let a ← expect "navigation, stale responses and stale input" navigate
    let b ← expect "basename validation, save and folder grants" saves
    let c ← expect "host denial, retry, malformed listings and limits" failures
    let d ← expect "real row, field, cancellation and confirmation controls" (controls (.single face))
    let e ← expect "file types: rows, stale rows, typed names and folders" (types (.single face))
    return a+b+c+d+e

end Tests.Widgets.FileChooser
