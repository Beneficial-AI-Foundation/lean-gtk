import LeanGtk.Layout.DebugPaint
import LeanGtk.Graphics.Denote
import Tests.Kit.Suite

/-! # Debug frames at device pixels (Plan.md §4.5, §5.4) -/

namespace Tests.Layout.DebugPaint

open LeanGtk

private def pixels : Bool := Id.run do
  let b : Box := { size := ⟨20,14⟩, baseline := some 10, overflow := true }
  let .ok d := debugPaint .default b | return false
  let atPx := fun p => d.denote p .transparent
  return atPx (1,1) == .ofRgb 255 255 255 &&
    atPx (2,2) == .ofRgb 192 35 47 && atPx (19,8) == .ofRgb 192 35 47 &&
    atPx (7,10) == .ofRgb 214 119 0 && atPx (7,9) == .transparent &&
    atPx (20,0) == .transparent

private def placed : Bool := Id.run do
  let child : Box := { size := ⟨8,8⟩ }
  let mid : Box := { size := ⟨8,8⟩, children := #[⟨⟨2.25,1⟩, child⟩] }
  let root : Box := { size := ⟨12,20⟩, children := #[⟨⟨3.25,4⟩, mid⟩] }
  let .ok openD := debugPaint .default root | return false
  let .ok clipped := debugPaint .default { root with clip := true } | return false
  -- The grandchild starts at round(3.25 + 2.25) = 6 and ends at 14.
  return openD.denote (13,8) .transparent == .ofRgb 29 79 165 &&
    clipped.denote (13,8) .transparent == .transparent &&
    clipped.denote (0,12) .transparent == .ofRgb 0 113 98

private def limits : Bool := Id.run do
  let leaf : Box := { size := ⟨2,2⟩ }
  let b : Box := { size := ⟨8,8⟩, children := #[⟨⟨1,1⟩, leaf⟩] }
  let .error (.limitExceeded .treeDepth 2 1) :=
    debugPaint { Limits.default with treeDepth := 1 } b | return false
  let .error (.limitExceeded .nodes ..) :=
    debugPaint { Limits.default with nodes := 10 } b | return false
  let .error (.limitExceeded .imageSide 7 6) :=
    debugPaint { Limits.default with imageSide := 6 } b | return false
  let .ok d := debugPaint .default leaf | return false
  return d.denote (2,1) .transparent == .transparent

/-- Paint diagnostics, clipping and limit checks. -/
def suite : Suite where
  name := "layout.debugPaint"
  run := do
    let mut fails := 0
    fails := fails + (← expect "preorder label, overflow and baseline" pixels)
    fails := fails + (← expect "absolute snapping and ancestor clipping" placed)
    fails := fails + (← expect "tree and image limits, small frame clipping" limits)
    return fails

end Tests.Layout.DebugPaint
