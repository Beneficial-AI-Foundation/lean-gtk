import LeanGtk.Backend.Win.Loop
import LeanGtk.View.Primitives
import Tests.Win.Event

/-! # The user's settings in the Win32 loop (Plan.md §4.9 X-7, §4.10 B-9; docs/windows.md)

Records and a whole run with a stand-in for the shim. The real settings are in
`Tests/Backend/WinAppearance.c` and `scripts/win-smoke.py`.
-/

namespace Tests.Win.Appearance
open LeanGtk LeanGtk.Win LeanGtk.Win.Loop

private def lim := Limits.default
-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def epoch : Nat := 5000000000

private def look (code lines : UInt32) : ByteArray := Event.record 18 code (lines := lines)

private def records : Bool :=
  let is (code lines : UInt32) (a : LeanGtk.Appearance) :=
    (Win.Appearance.notice? (look code lines)).toOption == some (some a)
  is 0 0 {} && is 1 100 { dark := true } && is 4 0 { reduceMotion := true } &&
  is 0 150 { textScale := 3 / 2 } && is 0 225 { textScale := 9 / 4 } &&
  is 0 226 { textScale := 9 / 4 } && is 0 0xffffffff { textScale := 9 / 4 } && is 0 99 {} &&
  -- In a contrast theme its own colours count, otherwise the choice for programs.
  is 2 0 { highContrast := true } && is 3 0 { highContrast := true } &&
  is 10 0 { highContrast := true, dark := true } && is 8 0 {} &&
  is 15 125 { dark := true, highContrast := true, reduceMotion := true, textScale := 5 / 4 } &&
  (Win.Appearance.notice? (Event.record 17 1)).toOption == some none &&
  [look 16 0, Event.record 18 (x := 1), Event.record 18 (flags := 1), Event.record 18 (dpi := 96),
    Event.record 18 (text := [0x61]), (look 0 0).push 0, (look 0 0).extract 0 127].all
      (fun b => !(Win.Appearance.notice? b).isOk)

private inductive Msg where
  | look (a : LeanGtk.Appearance)
  | quit

private structure Shim where
  now : Nat := epoch
  input : List ByteArray := []
  log : List String := []
  shown : List ByteArray := []
  answer : ByteArray

private def ops : Ops (StateM Shim) Msg Nat Nat Nat where
  now := return (← get).now
  openWindow _ _ _ := modify fun s => { s with log := s.log ++ ["open"] }
  configure _ := pure ()
  closeWindow := pure ()
  next ns := do
    let s ← get
    match s.input with
    | b :: rest => set { s with input := rest, log := s.log ++ ["record"] }; return some b
    | [] => set { s with now := s.now + min ns.toNat 1000000000 }; return none
  present _ _ _ rows := modify fun s => { s with log := s.log ++ ["frame"], shown := s.shown ++ [rows] }
  readback _ _ := pure .empty
  copy _ _ := pure false
  paste _ := pure none
  files _ := pure none
  dialog _ _ _ := pure ()
  chosen := pure none
  appearance := do modify fun s => { s with log := s.log ++ ["ask"] }; return (← get).answer
  ime _ := pure ()
  publish _ _ := pure ()
  request := pure none
  jobs := { effect := fun _ => pure none, launch := fun _ => pure 0, check := fun _ => pure none
            cancel := fun _ => pure () }

private def run (fonts : LayoutFonts lim) (follow : Bool) (answer : ByteArray)
    (changes : List ByteArray := []) (env : Env := {}) :
    Option (List String × List ByteArray × List LeanGtk.Appearance) := Id.run do
  let p : Program (List LeanGtk.Appearance) Msg Nat Nat := {
    init := ([], [.after 2000000000 .quit])
    scene := fun _ => Window "Client" (Text "Look")
    subscriptions := fun _ => [.appearance .look]
    update := fun
      | .look a, m => (m ++ [a], [])
      | .quit, m => (m, [.quit]) }
  let cfg : Config Msg lim :=
    { backend := { fonts, env, controlMotion := false }, size := ⟨64, 32⟩, appearance := follow }
  let .ok first := (start p cfg : Result (State (List LeanGtk.Appearance) Msg Nat Nat Nat lim)) | return none
  let mut s := first
  let mut shim : Shim := { answer, input := Event.record 1 (x := 64) (y := 32) (dpi := 96) :: changes }
  for _ in [:200] do
    let (turn, next) := (perform ops s).run shim
    shim := next
    match turn with
    | .error _ => return none
    | .ok (.inl _) => return some (shim.log, shim.shown, ((s.backend?).map (·.runtime.model)).getD [])
    | .ok (.inr t) => s := t
  return none

private def runs (fonts : LayoutFonts lim) : Bool :=
  let dark : LeanGtk.Appearance := { dark := true, textScale := 3 / 2 }
  match run fonts true (look 1 150) [look 0 0], run fonts false .empty, run fonts true (look 0 0),
      run fonts false .empty [] (dark.install {}) with
  | some (log, shown, got), some (still, usual, none'), some (_, light, one), some (_, wanted, _) =>
    -- The question comes before the first record, and the first frame has the answer.
    log.take 4 == ["open", "ask", "record", "frame"] && shown.head? == wanted.head? &&
    wanted.head? != usual.head? && light.head? == usual.head? &&
    -- The program is told of the first settings and of the change, in order.
    got == [dark, {}] && one == [{}] &&
    -- Who does not follow is not asked for and not told.
    !still.contains "ask" && none' == []
  | _, _, _, _ => false

private def refused (fonts : LayoutFonts lim) : Bool :=
  -- An answer of another kind, a bad one, and settings that nobody asked for.
  (run fonts true (Event.record 2)).isNone && (run fonts true .empty).isNone &&
  (run fonts true (look 16 0)).isNone && (run fonts false .empty [look 0 0]).isNone &&
  (run fonts true (look 0 0) [look 16 0]).isNone

def suite : Suite where
  name := "win.appearance"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "font" false
    let a ← expect "what the settings mean" records
    let b ← expect "the first frame, the message and a change" (runs (.single face))
    let c ← expect "records that end the run" (refused (.single face))
    return a + b + c

end Tests.Win.Appearance
