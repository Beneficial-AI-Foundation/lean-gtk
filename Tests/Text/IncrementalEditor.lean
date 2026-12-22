import LeanGtk.App.Runtime
import LeanGtk.Text.Fast.Editor
import LeanGtk.Widgets.TextEditor
import Tests.Kit.Suite

/-! # Editor cache integration and S5 frame comparison (Plan.md §4.12 P-3, §8.3) -/

namespace Tests.Text.IncrementalEditor
open LeanGtk

private abbrev Fonts := Fallback .default
private abbrev Model (fonts : Fonts) := LeanGtk.IncrementalEditor.Model fonts
private abbrev App (σ : Type) := Program σ String Empty Unit
private abbrev State (σ : Type) := Runtime.State σ String .default
private def viewport : Size := ⟨160,64⟩

private def reference (fonts : Fonts) : App String where
  init := ("",[])
  update value _ := (value,[])
  scene value := Window "Typing" <| Id.run do
    let .ok b := TextBuffer.ofString .default value | return Text "Invalid buffer"
    let .ok e := EditorLayout.make fonts b viewport 12 16 | return Text "Invalid layout"
    return TextEditor.editable "Document" e id

private def prepare {fonts : Fonts} (cache : LeanGtk.IncrementalEditor.Cache fonts)
    (text : String) : Model fonts :=
  LeanGtk.IncrementalEditor.ofString cache text viewport 12 16

-- Thread the cache through update, since the scene cannot mutate the model.
private def candidate (fonts : Fonts) : App (Model fonts) where
  init := (prepare ({} : LeanGtk.IncrementalEditor.Cache fonts) "",[])
  update value prior := (prepare prior.cache value,[])
  scene m := Window "Typing" <| Id.run do
    if let .error (.limitExceeded .paragraphBytes _ _) := m.result then return Text "Invalid buffer"
    let .ok e := m.result | return Text "Invalid layout"
    return TextEditor.editable "Document" e.layout id

private def same {fonts : Fonts} (a : State String) (b : State (Model fonts))
    (ao bo : HostOutput String Empty) : Bool := Id.run do
  let some first := a.front | return false
  let some second := b.front | return false
  return ao.errors.isEmpty && bo.errors.isEmpty && ao.published == bo.published &&
    a.model == b.model.text && b.model.result.isOk && first.surface.bytes == second.surface.bytes

private def typing (fonts : Fonts) : Bool := Id.run do
  let plain := reference fonts
  let cached := candidate fonts
  let cfg : Runtime.Config String .default :=
    {context := {fonts := .single fonts.primary, constraints := .tight viewport}
     target := {w := 160, h := 64}}
  let text := String.intercalate "\n" (List.replicate 10000 "a")
  let initial := prepare ({} : LeanGtk.IncrementalEditor.Cache fonts) text
  let (a,ao) := Runtime.startOwned plain cfg text
  let (b,bo) := Runtime.startOwned cached cfg initial
  unless same a b ao bo && ao.published do return false
  let tab : KeyEvent := {physical := 23, logical := .tab, down := true}
  let key : KeyEvent := {physical := 53, logical := .character 'x', down := true}
  let y : KeyEvent := {physical := 29, logical := .character 'y', down := true}
  let trace : List (HostInput String Unit) :=
    [.native (.key tab), .native (.key {tab with down := false}),
     .native (.key key), .native (.text (.commit "x")), .native (.key {key with down := false}),
     .native (.key y), .native (.text (.commit "y")), .native (.key {y with down := false})]
  let mut orig := a
  let mut fast := b
  for input in trace do
    let (a,ao) := Runtime.step plain orig input
    let (b,bo) := Runtime.step cached fast input
    unless same a b ao bo do return false
    if b.model.text != fast.model.text then
      let some shaped := b.model.cache.shaping | return false
      let some wrapped := b.model.cache.wrapping | return false
      unless shaped.reused && wrapped.reused && shaped.count == 19997 && wrapped.lineCount == 9999 do
        return false
      let some before := fast.front | return false
      let some after := b.front | return false
      unless bo.published && !bo.present.isEmpty && before.surface.bytes != after.surface.bytes do
        return false
    orig := a
    fast := b
  return fast.model.text == text ++ "xy" && (Route.activeEditor fast.host.route).isSome

private def selection (fonts : Fonts) : Bool := Id.run do
  let .ok b := TextBuffer.ofString .default "ab cd\ne\nf\n" | return false
  let c : LeanGtk.IncrementalEditor.Cache fonts := {}
  let (.ok first,c) := LeanGtk.IncrementalEditor.make c b ⟨36,40⟩ 20 40 | return false
  let prior := first.layout.scroll
  for i in [:b.length+1] do
    for side in [Affinity.downstream,.upstream] do
      let selected := first.select prior ⟨b.length,i,side,none⟩
      let .ok ref := EditorLayout.make fonts (b.select b.length i) ⟨36,40⟩ 20 40 prior side
        | return false
      unless selected.caret == ref.caret && selected.affinity == ref.affinity &&
          selected.scroll == ref.scroll && selected.selection == ref.selection do return false
  let (.ok tiny,c) := LeanGtk.IncrementalEditor.make c b ⟨-1,-2⟩ 20 40 | return false
  return tiny.layout.viewport == ⟨0,0⟩ && c.shaping.any (·.reused) && !c.wrapping.any (·.reused)

private def failures (bytes : ByteArray) : Bool := Id.run do
  let lim := {Limits.default with paragraphBytes := 3}
  let .ok font := Face.parse lim bytes | return false
  let c : LeanGtk.IncrementalEditor.Cache {primary := font} := {}
  let ok := LeanGtk.IncrementalEditor.ofString c "a\nb" viewport
  let bad := LeanGtk.IncrementalEditor.ofString ok.cache "a\né" viewport 0
  let .error (.limitExceeded .paragraphBytes 4 3) := bad.result | return false
  let zero := LeanGtk.IncrementalEditor.ofString bad.cache "a" viewport 0
  let .error (.invalidArgument _) := zero.result | return false
  let retry := LeanGtk.IncrementalEditor.ofString zero.cache "a\nc" viewport
  return ok.result.isOk && bad.text == "a\né" && retry.result.isOk &&
    retry.cache.shaping.any (·.reused) && retry.cache.wrapping.any (·.reused)

/-- Compare cached and fresh runtime frames, selection geometry and error precedence. -/
def suite : Suite where
  name := "text.incrementalEditor"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok font := Face.parse .default bytes | return ← expect "parse mono" false
    let fonts : Fonts := {primary := font}
    let mut n ← expect "10k-line S5 focus and typed frame bytes" (typing fonts)
    n := n + (← expect "selection, affinity, scroll and viewport changes" (selection fonts))
    n := n + (← expect "buffer and layout errors preserve the cache" (failures bytes))
    return n

end Tests.Text.IncrementalEditor
