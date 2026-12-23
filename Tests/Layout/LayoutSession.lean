import LeanGtk.Tree.Fast.LayoutSession
import LeanGtk.A11y.Tree
import LeanGtk.View.Builder
import LeanGtk.Widgets.Form
import LeanGtk.Widgets.Slider
import LeanGtk.Widgets.Toggle
import Tests.Kit.Suite

/-! # Retained placement on the settings form (Plan.md §4.5, §8.4 S7) -/

namespace Tests.Layout.LayoutSession
open LeanGtk LeanGtk.LayoutSession

private def settings : View Nat :=
    (Form do
      Section "Appearance" do
        Toggle "Dark mode" ⟨false,fun b => if b then 1 else 0⟩
        Checkbox "Reduce motion" ⟨false,fun b => if b then 2 else 0⟩
        Slider "Text size" ⟨100,fun v => v.floor.toNat⟩ 75 200 5 240
      Section "Sync" do
        Toggle "Save drafts" ⟨true,fun _ => 3⟩
        Button.prominent "Apply" 4)
    |>.frame (some 384) (some 360) |>.clipped

private def small : Request := { constraints := .tight ⟨1280,800⟩ }
private def large : Request := { constraints := .tight ⟨1920,1080⟩ }
private def shifted : Request := { small with origin := ⟨25,40⟩ }
private def cropped : Request := { shifted with clip := some ⟨10,20,180,260⟩ }

private abbrev Tree := MeasuredTree Nat .default

private def agrees {t : Tree} {cap} (s : Session t cap) (q : Request) : Bool := Id.run do
  let .ok expected := reference t q | return false
  let .ok actual := s.current.result | return false
  return s.current.request == q && actual.constraints == q.constraints &&
    actual.root.matchesTree t.source && actual.root.frame == expected.root.frame &&
    actual.root.clip == expected.root.clip && A11y.derive actual.root == A11y.derive expected.root &&
    actual.pass.calls == expected.pass.calls && actual.pass.calls > 1 &&
    actual.pass.intrinsicQueries == expected.pass.intrinsicQueries &&
    actual.pass.diagnostics == expected.pass.diagnostics

private def paired (t : Tree) : Bool := Id.run do
  let mut s := start t 2 small
  if !agrees s small then return false
  for q in [large,small,large,large,small,large] do
    let first := s.previous.isNone
    s := s.resize q
    if !agrees s q || s.childHits.isSome != first then return false
  return true

private def attachment (t : Tree) (capacity : Nat) : Bool := Id.run do
  let mut s := start t capacity small
  if t.children.isEmpty then return false
  for q in [shifted,cropped,small] do
    s := s.resize q
    let some flags := s.childHits | return false
    if flags.size != t.children.size || !flags.all (· == (capacity != 0)) ||
        !agrees s q then return false
  return true

private def invalid (t : Tree) : Bool := Id.run do
  let bad := { t with children := #[] }
  let s := ((start bad 2 small).resize large).resize small
  let .error (.invalidArgument msg) := reference bad small | return false
  let .error (.invalidArgument cached) := s.current.result | return false
  return s.childHits.isNone && msg == "layout changed child count" && cached == msg

/-- Compare attached settings trees with fresh placement and check work on hits and misses. -/
def suite : Suite where
  name := "layout.session"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "settings font" false
    let .ok t := (build settings.one).toLayout (.single face)
      | return ← expect "measure settings" false
    let mut fails := 0
    fails := fails + (← expect "S7 alternating and repeated placement" (paired t))
    fails := fails + (← expect "reattach and evict with retained child passes" (attachment t 2))
    fails := fails + (← expect "no child retention at capacity zero" (attachment t 0))
    fails := fails + (← expect "placement error retained" (invalid t))
    return fails

end Tests.Layout.LayoutSession
