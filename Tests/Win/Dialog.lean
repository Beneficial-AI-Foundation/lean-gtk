import LeanGtk.Backend.Win.Loop
import LeanGtk.View.Primitives
import Tests.Win.Event

/-! # File dialogs of the Win32 loop (Plan.md §4.11 C-1, C-3; docs/windows.md)

The stand-in answers at once. Real dialogs are in `Tests/Backend/WinDialog.c` and
`scripts/win-smoke.py`.
-/

namespace Tests.Win.Dialog
open LeanGtk LeanGtk.Win LeanGtk.Win.Loop

private def lim := { Limits.default with paragraphBytes := 64 }
-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def epoch : Nat := 5000000000

private def raw (us : List UInt16) : ByteArray :=
  ⟨(us.flatMap fun (u : UInt16) => [u.toUInt8, (u >>> 8).toUInt8]).toArray⟩

/-- UTF-16 without characters beyond the first plane. -/
private def path (s : String) : ByteArray := raw (s.toList.map fun c => c.toNat.toUInt16)

private def request (mode : DialogMode := .openFile) : DialogRequest := { id := 7, mode, title := "Pick é" }

private def picked (mode : DialogMode) (b : ByteArray) : Option String :=
  match Dialog.selection lim (request mode) b with
  | .ok g => if g.dialog == request mode then some g.path else none
  | .error _ => none

private def paths : Bool :=
  [DialogMode.openFile, .saveFile, .directory].all (fun m =>
    picked m (path "C:\\a b\\東%#.txt") == some "C:/a b/東%#.txt" && picked m (path "z:\\a") == some "z:/a" &&
    -- Other computers, devices, relative names, streams, other separators, dots, controls, nothing.
    ["\\\\server\\share\\a", "\\\\?\\C:\\a", "a.txt", "C:a", "C:", "\\a", "", "C:\\a:s", "C:\\a/b", "C:\\..\\a",
      "C:\\a\\.", "C:\\a\\\\b", "C:\\a\\", "C:\\a\nb", "C:\\a\u202eb", "C:\\a\x00", "1:\\a"].all
        (fun s => picked m (path s) == none) &&
    picked m (raw [0x43, 0x3A, 0x5C, 0xD83C]) == none && picked m (raw [0x43, 0x3A, 0x5C, 0xDF0D, 0x61]) == none &&
    picked m (path ("C:\\" ++ String.ofList (List.replicate 61 'a'))) == some ("C:/" ++ String.ofList (List.replicate 61 'a')) &&
    picked m (path ("C:\\" ++ String.ofList (List.replicate 62 'a'))) == none) &&
  -- A whole drive is a folder and not a file.
  picked .directory (path "C:\\") == some "C:/" && picked .openFile (path "C:\\") == none &&
  picked .saveFile (path "C:\\") == none

private def typed (types : List String) (mode : DialogMode := .openFile) : DialogRequest :=
  { request mode with types }

/-- What the shim is told. -/
private def filters : Bool :=
  let all := (List.range 16).map fun i => String.ofList (List.replicate 15 'x' ++ [Char.ofNat (97 + i)])
  [DialogMode.openFile, .saveFile].all (fun m =>
    Dialog.pattern (typed ["png", "JPG", "7z"] m) == "*.png;*.JPG;*.7z" &&
    Dialog.pattern (typed ["png"] m) == "*.png" && Dialog.pattern (typed [] m) == "" &&
    (Dialog.pattern (typed all m)).length == 303 && (typed all m).validTypes) &&
  Dialog.extension (typed ["png", "jpg"] .saveFile) == "png" &&
  Dialog.extension (typed ["png", "jpg"]) == "" && Dialog.extension (typed [] .saveFile) == "" &&
  Dialog.pattern (typed ["png"] .directory) == "" && Dialog.extension (typed ["png"] .directory) == ""

/-- The user can type any name, so the answer is compared with the types. -/
private def kinds : Bool :=
  let ok (types : List String) (mode : DialogMode) (name : String) :=
    match Dialog.selection lim (typed types mode) (path name) with
    | .ok g => g.dialog == typed types mode && some g.path == picked mode (path name)
    | .error _ => false
  [DialogMode.openFile, .saveFile].all (fun m =>
    ["C:\\a.png", "C:\\a.PNG", "C:\\a.b.jPg", "C:\\d.txt\\東.png"].all (ok ["png", "JPG"] m) &&
    ["C:\\a.txt", "C:\\a", "C:\\apng", "C:\\a.png.txt", "C:\\a.xpng", "C:\\a.jpeg", "C:\\d.png\\a"].all
      (fun s => !ok ["png", "JPG"] m s) &&
    ok [] m "C:\\a") &&
  ok ["png"] .directory "C:\\a"

private def records : Bool :=
  let ok := Event.record 17 9 (x := 1)
  (Dialog.notice? ok).toOption == some (some (9, .chosen)) &&
  (Dialog.notice? (Event.record 17 9 (x := 2))).toOption == some (some (9, .cancelled)) &&
  (Dialog.notice? (Event.record 17 9 (x := 3))).toOption == some (some (9, .failed)) &&
  (Dialog.notice? (Event.record 16 1)).toOption == some none &&
  [Event.record 17 (x := 1), Event.record 17 9, Event.record 17 9 (x := 4), Event.record 17 9 (x := -1),
    Event.record 17 9 (x := 1) (y := 1), Event.record 17 9 (x := 1) (flags := 1), ok.push 0,
    ok.extract 0 127].all (fun b => !(Dialog.notice? b).isOk) &&
  Dialog.following 0 == 1 && Dialog.following 0xffffffff == 1

private inductive Msg where
  | press (act : UserActivation)
  | ended (result : Mac.Panels.Completion)
  | quit

/-- What a run does: how each dialog ends and what is fetched. -/
private structure Script where
  outcomes : List (UInt32 → Int32 × UInt32) := []
  path : Option ByteArray := none
  /-- How many dialogs the key asks for. -/
  times : Nat := 1
  title : String := "Pick é"
  handled : Bool := true
  types : List String := []

private structure Shim where
  now : Nat := epoch
  input : List ByteArray := []
  log : List String := []
  script : Script

private def ops : Ops (StateM Shim) Msg Nat Nat Nat where
  now := return (← get).now
  openWindow _ _ _ := pure ()
  configure _ := pure ()
  closeWindow := pure ()
  next ns := do
    let s ← get
    match s.input with
    | b :: rest => set { s with input := rest }; return some b
    | [] => set { s with now := s.now + min ns.toNat 1000000000 }; return none
  present _ _ _ _ := pure ()
  readback _ _ := pure .empty
  copy _ _ := pure false
  paste _ := pure none
  files _ := pure none
  dialog serial d deadline := modify fun s =>
    let s := { s with log := s.log ++ [s!"dialog {serial} {d.title} {decide (s.now ≤ deadline.toNat)}" ++ Dialog.pattern d] }
    match s.script.outcomes with
    | [] => s
    | f :: rest =>
      let (x, code) := f serial
      { s with input := s.input ++ [Event.record 17 code (x := x)], script.outcomes := rest }
  chosen := do
    modify fun s => { s with log := s.log ++ ["chosen"] }
    return (← get).script.path
  appearance := pure .empty
  ime _ := pure ()
  publish _ _ := pure ()
  request := pure none
  jobs := { effect := fun _ => pure none, launch := fun _ => pure 0, check := fun _ => pure none
            cancel := fun _ => pure () }

/-- The statistics, the calls, and the answers that the program got. -/
private def run (fonts : LayoutFonts lim) (script : Script) :
    Option (Stats × List String × List Mac.Panels.Completion) := Id.run do
  let p : Program (List Mac.Panels.Completion) Msg Nat Nat := {
    init := ([], [.after (20 * lim.activationWindow) .quit])
    scene := fun m => Window "Client" (Text (toString m.length))
    subscriptions := fun _ => [.activated fun _ act => .press act]
    update := fun
      | .press act, m => (m, List.replicate script.times (.openDialog act { request with title := script.title, types := script.types }))
      | .ended r, m => (m ++ [r], [])
      | .quit, m => (m, [.quit]) }
  let cfg : Config Msg lim :=
    { backend := { fonts, controlMotion := false }, size := ⟨32, 32⟩
      dialog := if script.handled then some .ended else none }
  let .ok first := (start p cfg : Result (State (List Mac.Panels.Completion) Msg Nat Nat Nat lim)) | return none
  let mut s := first
  let mut shim : Shim := { script, input := [Event.record 1 (x := 32) (y := 32) (dpi := 96),
    Event.record 14 0x1E (virtual := 0x41) (text := [0x61])] }
  for _ in [:400] do
    let (turn, next) := (perform ops s).run shim
    shim := next
    match turn with
    | .error _ => return none
    | .ok (.inl stats) => return some (stats, shim.log, ((s.backend?).map (·.runtime.model)).getD [])
    | .ok (.inr t) => s := t
  return none

private def answers (fonts : LayoutFonts lim) : Bool :=
  let one (script : Script) (refused : Nat) (log : List String) (answers : List Mac.Panels.Completion) :=
    match run fonts script with
    | some (stats, calls, got) => stats.refused == refused && stats.refusal.isSome == (refused != 0) &&
        stats.code == 0 && calls == log && got == answers
    | none => false
  let shown := "dialog 1 Pick é true"
  one { outcomes := [(1, ·)], path := some (path "C:\\a") } 0 [shown, "chosen"] [.selected ⟨"C:/a", request⟩] &&
  one { outcomes := [(2, ·)] } 0 [shown] [.cancelled request] &&
  one { outcomes := [(3, ·)] } 0 [shown] [.failed request] &&
  -- The program ends while a dialog is shown.
  one {} 0 [shown] [] &&
  -- A bad path, and no path.
  one { outcomes := [(1, ·)], path := some (path "a") } 1 [shown, "chosen"] [.failed request] &&
  one { outcomes := [(1, ·)] } 1 [shown, "chosen"] [.failed request] &&
  -- A file of one of the types, one of another type, and a list that cannot be used.
  one { outcomes := [(1, ·)], path := some (path "C:\\a.PNG"), types := ["jpg", "png"] } 0
    [shown ++ "*.jpg;*.png", "chosen"] [.selected ⟨"C:/a.PNG", typed ["jpg", "png"]⟩] &&
  one { outcomes := [(1, ·)], path := some (path "C:\\a.txt"), types := ["jpg", "png"] } 1
    [shown ++ "*.jpg;*.png", "chosen"] [.failed (typed ["jpg", "png"])] &&
  one { types := ["*"] } 1 [] [] &&
  -- Two at once: only the first is shown.
  one { outcomes := [(2, ·)], times := 2 } 1 [shown] [.failed request, .cancelled request] &&
  one { handled := false } 1 [] [] &&
  one { title := "a\x00b" } 1 [] [.failed { request with title := "a\x00b" }] &&
  one { title := String.ofList (List.replicate 65 'a') } 1 []
    [.failed { request with title := String.ofList (List.replicate 65 'a') }]

/-- The end of another dialog ends the run. -/
private def foreign (fonts : LayoutFonts lim) : Bool :=
  (run fonts { outcomes := [fun serial => (2, serial + 1)] }).isNone

def suite : Suite where
  name := "win.dialog"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "font" false
    let a ← expect "paths that a dialog may give" paths
    let b ← expect "dialog records" records
    let c ← expect "every end of a dialog reaches the program once" (answers (.single face))
    let d ← expect "the end of a dialog that is not shown" (foreign (.single face))
    let e ← expect "the filter of a dialog" filters
    let f ← expect "a name of another type" kinds
    return a + b + c + d + e + f

end Tests.Win.Dialog
