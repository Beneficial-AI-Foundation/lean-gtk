import LeanGtk.Tree.Fast.Reflow
import Tests.Kit.Suite

/-! # Visual reflow branches and S5 geometry (Plan.md §4.12 P-1, P-3) -/

namespace Tests.Tree.EditorReflow
open LeanGtk

private abbrev Layout := EditorLayout .default

-- Compile the reference before enabling the candidate for the second caller.
@[noinline] private def reference (v : Option EditorVisual) (e : Layout) (s : Size) :=
  EditorVisual.reflow v e s

section
attribute [local csimp] EditorVisual.reflow_eq_fast

@[noinline] private def candidate (v : Option EditorVisual) (e : Layout) (s : Size) :=
  EditorVisual.reflow v e s
end

private def snapshot (e : Layout) :=
  (e.buffer.text,e.buffer.anchor,e.buffer.caret,e.viewport,e.caret,e.affinity,e.scroll,
   e.paragraph.size,e.paragraph.lines.map fun l => (l.start,l.baseline,l.x,l.advance))

private def casesMatch (fonts : Fallback .default) : Bool := Id.run do
  let viewport : Size := ⟨24,48⟩
  let text := "ab cd\r\nxy\n"
  let m := IncrementalEditor.ofString ({} : IncrementalEditor.Cache fonts) text viewport 12 16
  let .ok e := m.result | return false
  -- A caller can supply a stale paragraph with a plausible viewport.
  let stale := {e.layout with paragraph := {e.layout.paragraph with lines := []}}
  let v : EditorVisual := ⟨text,100,6,.upstream,⟨8,40⟩,some ("ä",0)⟩
  let visuals := [none, some v, some {v with text := "stale"},
    some {v with caret := 2}, some {v with anchor := 0,caret := 999,affinity := .downstream}]
  for s in [viewport,⟨24,10⟩,⟨160,64⟩,⟨-4,-1⟩] do
    for visual in visuals do
      let expected := snapshot (reference visual e.layout s)
      unless snapshot (candidate visual e.layout s) == expected &&
          snapshot (EditorVisual.reflowPrepared visual e s) == expected &&
          snapshot (candidate visual stale s) == snapshot (reference visual stale s) do
        return false
  return true

private def typing (fonts : Fallback .default) : Bool := Id.run do
  let size : Size := ⟨160,64⟩
  let text := String.intercalate "\n" (List.replicate 10000 "a")
  let m := IncrementalEditor.ofString ({} : IncrementalEditor.Cache fonts) text size 12 16
  let next := IncrementalEditor.ofString m.cache (text.push 'x') size 12 16
  let .ok e := next.result | return false
  let i := e.layout.buffer.caret
  let v : EditorVisual := ⟨next.text,i,i,.downstream,⟨0,159936⟩,none⟩
  let fast := EditorVisual.reflowPrepared (some v) e size
  return fast.paragraph.lines.length == 10000 &&
    snapshot fast == snapshot (reference (some v) e.layout size)

/-- Compare the local compiler substitution and direct prepared path with fresh reflow. -/
def suite : Suite where
  name := "tree.editorReflow"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok font := Face.parse .default bytes | return ← expect "parse mono" false
    let fonts : Fallback .default := {primary := font}
    let n ← expect "stale, absent, selected and resized" (casesMatch fonts)
    return n + (← expect "10000-line end caret" (typing fonts))

end Tests.Tree.EditorReflow
