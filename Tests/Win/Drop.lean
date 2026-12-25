import LeanGtk.Backend.Win.Loop
import LeanGtk.View.DragDrop
import LeanGtk.View.Primitives
import Tests.Win.Event

/-! # File drops of the Win32 loop (Plan.md §4.11 C-4; docs/windows.md)

The names are given as Windows gives them. Real messages are in `Tests/Backend/Win.c` and
`scripts/win-clipboard.py`.
-/

namespace Tests.Win.Drop
open LeanGtk LeanGtk.Win LeanGtk.Win.Loop

private def lim := { Limits.default with clipboard := 80, children := 3 } -- The limit is for the file URIs.

-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def epoch : Nat := 5000000000

private def raw (us : List UInt16) : ByteArray :=
  ⟨(us.flatMap fun (u : UInt16) => [u.toUInt8, (u >>> 8).toUInt8]).toArray⟩

/-- UTF-16 with a zero after each name. ASCII and the characters of the tests only. -/
private def named (names : List String) : ByteArray :=
  raw (names.flatMap fun n => (n.toList.flatMap fun c =>
    if c.toNat < 65536 then [c.toNat.toUInt16]
    else [(0xD800 + (c.toNat - 65536) / 1024).toUInt16, (0xDC00 + (c.toNat - 65536) % 1024).toUInt16])
    ++ [0])

private def paths (b : ByteArray) : Option (List (String × String)) :=
  match Drop.files lim b with
  | .ok p => some (p.files.toList.map fun g => (g.path, g.nameOn true))
  | .error _ => none

private def names : Bool :=
  paths (named ["C:\\a b.txt", "d:\\東\\100%#+🌍.txt"]) ==
    some [("/C:/a b.txt", "C:/a b.txt"), ("/d:/東/100%#+🌍.txt", "d:/東/100%#+🌍.txt")] &&
  paths (named ["C:\\"]) == some [("/C:/", "C:/")] &&
  paths (named ["C:\\%41.txt"]) == some [("/C:/%41.txt", "C:/%41.txt")] &&
  -- Other computers, devices, relative names, streams, other separators, dots, controls.
  ["\\\\server\\share\\a", "\\\\?\\C:\\a", "\\\\.\\pipe\\a", "a.txt", "C:a", "\\a", "", "C:\\a:s",
    "C:\\a/b", "C:\\..\\a", "C:\\a\\.", "C:\\a\\\\b", "C:\\a\nb", "C:\\a\u202eb", "1:\\a"].all
      (fun n => paths (named [n]) == none && paths (named ["C:\\a", n]) == none) &&
  -- Nothing, no zero at the end, halves of characters, too many, too long.
  [.empty, raw [0x43, 0x3A, 0x5C], raw [0x43, 0x3A, 0x5C, 0xD83C, 0], raw [0x43, 0x3A, 0x5C, 0xDF0D, 0],
    named ["C:\\a", "C:\\b", "C:\\c", "C:\\d"],
    named ["C:\\" ++ String.ofList (List.replicate 75 'a')]].all (paths · == none)

private def grants : Bool :=
  match Drop.files lim (named ["C:\\a"]), FileDrop.decode lim "file:///1:/a\nfile:///tmp/a".toUTF8 with
  | .ok p, .ok q => p.files.toList.map (·.nameOn false) == ["/C:/a"] &&
      q.files.toList.map (·.nameOn true) == ["/1:/a", "/tmp/a"]
  | _, _ => false

private def records : Bool :=
  let ok := Event.record 16 9 (x := -3) (y := 4)
  (Drop.notice? ok).toOption == some (some ⟨-3, 4, 9⟩) &&
  (Drop.notice? (Event.record 15 1)).toOption == some none &&
  (Drop.notice? (Event.record 17)).toOption == some none &&
  [Event.record 16, Event.record 16 1 (flags := 1), Event.record 16 1 (dpi := 96),
    Event.record 16 1 (text := [0x61]), ok.push 0, ok.extract 0 127].all fun b => !(Drop.notice? b).isOk

private inductive Msg where
  | got (d : DroppedFiles)
  | quit

/-- One drop on a program at 144 dots per inch. The loop must fetch the names once. -/
private def drop (takes : Bool) (x : Int32) (reply : Option ByteArray) (cfg : Config Msg lim) :
    Option (Stats × List UInt32 × List DroppedFiles) := Id.run do
  let surface : View Msg := Spacer
  let p : Program (List DroppedFiles) Msg Nat Nat :=
    { init := ([], [.after 100000000 .quit])
      scene := fun _ => Window "Client" (if takes then surface.onFileDrop .got else surface)
      update := fun
        | .got d, m => (m ++ [d], [])
        | .quit, m => (m, [.quit]) }
  let ops : Ops (StateM (Nat × List ByteArray × List UInt32)) Msg Nat Nat Nat := {
    now := return (← get).1
    openWindow := fun _ _ _ => pure ()
    configure := fun _ => pure ()
    closeWindow := pure ()
    next := fun ns => do
      let (t, input, asked) ← get
      match input with
      | b :: rest => set (t, rest, asked); return some b
      | [] => set (t + min ns.toNat 1000000000, input, asked); return none
    present := fun _ _ _ _ => pure ()
    readback := fun _ _ => pure .empty
    copy := fun _ _ => pure false
    paste := fun _ => pure none
    files := fun n => do modify fun (t, i, asked) => (t, i, asked ++ [n]); return reply
    dialog := fun _ _ _ => pure ()
    chosen := pure none
    appearance := pure .empty
    ime _ := pure ()
    publish _ _ := pure ()
    request := pure none
    jobs := { effect := fun _ => pure none, launch := fun _ => pure 0, check := fun _ => pure none
              cancel := fun _ => pure () } }
  let .ok first := (start p cfg : Result (State (List DroppedFiles) Msg Nat Nat Nat lim)) | return none
  let mut s := first
  let mut world := (epoch, [Event.record 1 (x := 48) (y := 48) (dpi := 144),
    Event.record 16 9 (x := x) (y := 15)], [])
  for _ in [:300] do
    let (turn, next) := (perform ops s).run world
    world := next
    match turn with
    | .error _ => return none
    | .ok (.inl stats) =>
      return some (stats, world.2.2, ((s.backend?).map (·.runtime.model)).getD [])
    | .ok (.inr t) => s := t
  return none

private def delivered (cfg : Config Msg lim) : Bool :=
  match drop true 30 (some (named ["C:\\a", "C:\\b"])) cfg with
  | some (stats, [9], [d]) => stats.refused == 0 && d.position == ⟨.ofPx 20, .ofPx 10⟩ &&
      d.files.toList.map (·.path) == ["/C:/a", "/C:/b"]
  | _ => false

/-- No message, and the run goes on. Only a bad drop counts as refused. -/
private def silent (cfg : Config Msg lim) : Bool :=
  let good := some (named ["C:\\a"])
  [(false, 30, good, 0), (true, 60, good, 0), (true, -1, good, 0), (true, 30, none, 1),
    (true, 30, some (named ["C:\\a", "\\\\server\\share\\a"]), 1)].all fun (takes, x, reply, refused) =>
      match drop takes x reply cfg with
      | some (stats, [9], []) => stats.refused == refused && stats.refusal.isSome == (refused == 1)
      | _ => false

def suite : Suite where
  name := "win.drop"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "font" false
    let cfg : Config Msg lim :=
      { backend := { fonts := .single face, controlMotion := false }, size := ⟨32, 32⟩ }
    let a ← expect "names that Windows gives" names
    let b ← expect "the name to open" grants
    let c ← expect "drop records" records
    let d ← expect "a drop reaches the view at its place" (delivered cfg)
    let e ← expect "no view, no names, bad names" (silent cfg)
    return a + b + c + d + e

end Tests.Win.Drop
