import LeanGtk.Driver.Mac
import LeanGtk.Driver.Assets
import LeanGtk.View.Primitives

/-! # Native AppKit frame readback (Plan.md §3.4, §4.10 B-9)

Change the rendered text on a timer. The worker verifies each submitted
layer image before issuing that turn's effects, including the acknowledgement
that triggers shutdown. Native exposure and focus events may add frames.
Then count in colour, so that a wrong channel order cannot pass, first
through reused surfaces and then through the image path alone.
-/
open LeanGtk

private def app : Program Bool Bool Unit Unit where
  init := (false,[.after 50000000 true])
  update change _ := if change then (true,[.app ()]) else (true,[.quit])
  onEffect _ _ := some false
  scene changed := Window "LeanGtk smoke" (Text (if changed then "Updated" else "Initial"))

/-- One number every 40 ms, then quit. Only the rows of the digits change. -/
private def count : Program Nat Nat Unit Unit where
  init := (0,[.after 40000000 1])
  update n _ := (n,if n < 15 then [.after 40000000 (n+1)] else [.quit])
  scene n := Window "LeanGtk surfaces" (Text (toString n))

private inductive GameMsg where
  | new | about | tick

/-- The program of issue #33. The window has the application menu and the menu Game. -/
private def game : Program Nat GameMsg Unit Unit where
  init := (0,[.after 200000000 .tick])
  update m n := match m with
    | .tick => (n,[.quit])
    | .new | .about => (n+1,[])
  scene n := Window "LeanGtk game" (Text (toString n))

/-- Full screen from the start, and none as soon as the program hears that it has it. The machine may refuse
the change, so the program ends after 12 s in any case. -/
private def screen : Program Nat (Option Bool) Bool Unit where
  init := (0,[.after 12000000000 none])
  update msg n := match msg with
    | some on => (n+1,if on && n == 0 then [.app on] else [.app on,.quit])
    | none => (n,[.quit])
  subscriptions _ := [.fullScreen some]
  scene n := {Window "LeanGtk full screen" (Text (toString n)) with
    options := {fullScreen := n == 0,maximum := some ⟨400,300⟩}}

/-- Require a real update and byte-for-byte layer readback on every publication. -/
def main : IO UInt32 := do
  let face ← Driver.checked (Face.parse .default Driver.FontAsset.interRegular.bytes)
  let cfg : Mac.Loop.Config Bool .default := {
    backend := {fonts := .single face},size := ⟨240,112⟩,checkFrames := true}
  let updated ← IO.mkRef false
  let stats ← Driver.Mac.run app cfg (services := {
    appearance := true
    accessibility := true
    menu := some fun n => MenuCommands.build n [
      {group := "File",key := "run",title := "Run λ",message := n},
      {group := "File",key := "stop",title := "Stop",message := n,enabled := fun _ => false}]}) fun _ => do
    updated.set true
    return some ()
  unless (← updated.get) && stats.code == 0 && stats.frames ≥ 2 && stats.checked == stats.frames do
    throw (.userError s!"incomplete AppKit smoke test {repr stats}")
  IO.println s!"macos-smoke: verified {stats.checked} AppKit layer images, {repr stats}"
  let cfg : Mac.Loop.Config Nat .default := {
    backend := {fonts := .single face,background := .ofRgb 200 120 40},size := ⟨240,112⟩,checkFrames := true}
  let surfaces ← Driver.Mac.run count cfg
  IO.println s!"macos-smoke: surfaces {repr surfaces}"
  let images ← Driver.Mac.run count {cfg with layerSurfaces := false}
  IO.println s!"macos-smoke: images {repr images}"
  for stats in [surfaces,images] do
    unless stats.code == 0 && stats.frames ≥ 15 && stats.checked == stats.frames do
      throw (.userError "a frame is missing or was not checked")
  unless surfaces.reused > 0 do throw (.userError "no surface was reused")
  unless images.surfaces == 0 do throw (.userError "the image path was not used")
  let cfg : Mac.Loop.Config GameMsg .default := {backend := {fonts := .single face},size := ⟨240,112⟩}
  let stats ← Driver.Mac.run game cfg (services := {
    about := some .about
    menu := some fun _ => MenuCommands.build () [
      { group := "Game", key := "new", title := "New Game", message := .new }] })
  unless stats.code == 0 && stats.refused == 0 do
    throw (.userError s!"the program with an application menu {repr stats}")
  let heard ← IO.mkRef #[]
  let stats ← Driver.Mac.run screen {backend := {fonts := .single face},size := ⟨240,112⟩,checkFrames := true}
    fun on => do heard.modify (·.push on); return none
  let heard ← heard.get
  unless stats.code == 0 && stats.checked == stats.frames do
    throw (.userError s!"the program in full screen {repr stats}")
  if heard == #[true,false] then
    unless stats.refused == 0 do throw (.userError s!"the program in full screen {repr stats}")
    IO.println s!"macos-smoke: full screen and back, {repr stats}"
  else
    IO.println s!"macos-smoke: full screen: not possible here, heard {heard}, {repr stats}"
  return 0
