import LeanGtk.Backend.Win.Loop
import LeanGtk.View.Primitives
import Tests.Win.Event

/-! # Copy and paste of the Win32 loop (Plan.md §4.10 B-7, §4.11 C-1, C-5; docs/windows.md)

The stand-in has a clipboard in memory. The real one is tested by `Tests/Backend/WinClipboard.c` and
`scripts/win-clipboard.py`, in a window station of its own.
-/

namespace Tests.Win.Clipboard
open LeanGtk LeanGtk.Win LeanGtk.Win.Loop

private def lim := { Limits.default with clipboard := 64 }
-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def epoch : Nat := 5000000000
@[noinline] private def patience : Nat := 20 * lim.activationWindow
@[noinline] private def tooSlow : Nat := lim.activationWindow + 1

/-- Bytes of units, written without the code under test. -/
private def raw (us : List Nat) : ByteArray :=
  ⟨(us.flatMap fun u => [(u % 256).toUInt8, (u / 256).toUInt8]).toArray⟩

private def texts : Bool :=
  Clipboard.bytes "a\nb" == raw [0x61, 13, 10, 0x62] &&
  Clipboard.bytes "a\r\nb\n\n" == raw [0x61, 13, 10, 0x62, 13, 10, 13, 10] &&
  Clipboard.bytes "🌍é" == raw [0xD83C, 0xDF0D, 0xE9] && Clipboard.bytes "" == .empty &&
  Clipboard.text (raw [0x61, 13, 10, 0x62, 13, 0x63, 13, 13, 10, 10, 13]) == "a\nb\rc\r\n\n\r" &&
  -- Halves alone, in the wrong order and at the end, and an odd last byte.
  Clipboard.text (raw [0xD83C, 0x61, 0xDF0D, 0xD83C, 0xDF0D, 0xD83C]) == "a🌍" &&
  Clipboard.text ((raw [0x61]).push 0x62) == "a" &&
  (Clipboard.paste lim (raw (List.replicate 128 0x61))).isOk == false &&
  (Clipboard.paste lim (raw (List.replicate 64 0x61))).isOk &&
  (Clipboard.paste lim (raw ((List.replicate 64 [13, 10]).flatten))).isOk &&
  (Clipboard.paste lim (raw (List.replicate 22 0x20AC))).isOk == false

private inductive Msg where
  | press (act : UserActivation)
  | got (text : String)

/-- What the loop asked for, with the clipboard that answers it. -/
private structure Shim where
  now : Nat := epoch
  held : Option ByteArray := none
  input : List ByteArray := []
  log : List String := []
  /-- How long showing a frame takes. -/
  slow : Nat := 0
  busy : Bool := false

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
  present _ _ _ _ := modify fun s => { s with now := s.now + s.slow }
  readback _ _ := pure .empty
  copy units deadline := do
    let s ← get
    let fine := !s.busy && s.now ≤ deadline.toNat
    set { s with log := s.log ++ ["copy"], held := if fine then some units else s.held }
    return fine
  paste most := do
    let s ← get
    set { s with log := s.log ++ [s!"paste {most}"] }
    return s.held.map (·.extract 0 (most + 2))
  files _ := pure none
  dialog _ _ _ := pure ()
  chosen := pure none
  appearance := pure .empty
  ime _ := pure ()
  publish _ _ := pure ()
  request := pure none
  jobs := {
    effect := fun n => do
      modify fun s => { s with log := s.log ++ [s!"effect {n}"] }
      return none
    launch := fun _ => pure 0, check := fun _ => pure none, cancel := fun _ => pure () }

/-- The key runs these commands. The second paste ends the program. -/
private def program (commands : UserActivation → List (Cmd Msg Nat)) (pastes : Nat) :
    Program (List String) Msg Nat Nat where
  init := ([], [.after 100000000 (.got "timer")])
  scene m := Window "Client" (Text (toString m.length))
  subscriptions _ := [.activated fun _ act => .press act]
  update
    | .press act, m => (m, commands act)
    | .got "timer", m => (m, [.quit])
    | .got t, m => (m ++ [t], if m.length + 1 == pastes then [.app m.length] else [])

private def run (cfg : Config Msg lim) (p : Program (List String) Msg Nat Nat) (shim : Shim) :
    Option (Stats × Shim × List String) := Id.run do
  let .ok first := (start p cfg : Result (State (List String) Msg Nat Nat Nat lim)) | return none
  let mut s := first
  let mut shim := { shim with
    input := [Event.record 1 (x := 32) (y := 32) (dpi := 96),
      Event.record 14 0x1E (virtual := 0x41) (text := [0x61])] }
  for _ in [:300] do
    let (turn, next) := (perform ops s).run shim
    shim := next
    match turn with
    | .error _ => return none
    | .ok (.inl stats) => return some (stats, shim, ((s.backend?).map (·.runtime.model)).getD [])
    | .ok (.inr t) => s := t
  return none

private def most : String := s!"paste {LeanGtk.Win.Clipboard.most lim}"

/-- Order of commands, exact text, and the message of every paste. -/
private def roundTrip (cfg : Config Msg lim) : Bool :=
  let p := program (fun act => [.clipboardWrite act "é\n🌍", .clipboardRead .got, .app 7,
    .clipboardWrite act "two", .clipboardRead .got]) 2
  match run cfg p {} with
  | some (stats, shim, pasted) => stats.refused == 0 && stats.code == 0 &&
      shim.log == ["copy", most, "effect 7", "copy", most, "effect 1"] &&
      shim.held == some (raw [0x74, 0x77, 0x6F]) && pasted == ["é\n🌍", "two"]
  | none => false

/-- Nothing that goes wrong ends the run, changes the clipboard or reaches the program. -/
private def refused (cfg : Config Msg lim) : Bool :=
  let old := raw [0x6F]
  let one (commands : UserActivation → List (Cmd Msg Nat)) (shim : Shim) (log : List String) :=
    match run cfg (program commands 9) { shim with held := some (shim.held.getD old) } with
    | some (stats, after, pasted) => stats.refused == 1 && stats.refusal.isSome && stats.code == 0 &&
        after.log == log && after.held == some (shim.held.getD old) && pasted == []
    | none => false
  one (fun act => [.clipboardWrite act "x"]) { busy := true } ["copy"] &&
  one (fun act => [.clipboardWrite act "a\x00b"]) {} [] &&
  one (fun act => [.clipboardWrite act (String.ofList (List.replicate 65 'a'))]) {} [] &&
  one (fun _ => [.clipboardRead .got]) { held := some (raw (List.replicate 300 0x61)) } [most]

/-- A clipboard without text gives no message. -/
private def nothing (cfg : Config Msg lim) : Bool :=
  match run cfg (program (fun _ => [.clipboardRead .got]) 9) {} with
  | some (stats, shim, pasted) => stats.refused == 0 && shim.log == [most] && pasted == []
  | none => false

/-- The key was pressed, and then a frame took longer than a user input counts. The runtime had
accepted the command. The copy is not even tried. -/
private def late (cfg : Config Msg lim) : Bool :=
  let p := { program (fun act => [.clipboardWrite act "x"]) 9 with
    -- The slow frames must not make the timer end the program first.
    init := ([], [.after patience (.got "timer")])
    update := fun
      | .press act, m => (m ++ ["pressed"], [.clipboardWrite act "x"])
      | .got _, m => (m, [.quit]) }
  match run cfg p { slow := tooSlow }, run cfg p {} with
  | some (stats, shim, _), some (_, fast, _) =>
    stats.refused == 1 && shim.log == [] && fast.log == ["copy"]
  | _, _ => false

def suite : Suite where
  name := "win.clipboard"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "font" false
    let cfg : Config Msg lim :=
      { backend := { fonts := .single face, controlMotion := false }, size := ⟨32, 32⟩ }
    let a ← expect "line ends, halves of characters, bounds" texts
    let b ← expect "copy and paste in the order of the commands" (roundTrip cfg)
    let c ← expect "refusals are counted and harmless" (refused cfg)
    let d ← expect "no text, no message" (nothing cfg)
    let e ← expect "a copy long after the key" (late cfg)
    return a + b + c + d + e

end Tests.Win.Clipboard
