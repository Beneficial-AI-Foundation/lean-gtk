import LeanGtk.Tree.ControlMotion
import LeanGtk.Tree.Paint
import LeanGtk.View.Builder
import LeanGtk.View.Primitives
import LeanGtk.Widgets.Toggle
import LeanGtk.App.Scheduler
import Tests.Kit.Suite

/-! # Interaction samples and control lifetimes (Plan.md §4.8 and §4.9) -/

namespace Tests.Tree.ControlMotion
open LeanGtk LeanGtk.ControlMotion

private abbrev Tree := LaidOut Nat .default

private def toggle (checked : Bool) : Tree :=
  let node := (LeanGtk.Toggle "Sync" (Binding.mk checked (fun _ => (0 : Nat)))).one
  { source := build node, env := {}, style := TreeStyle.enter {} node.props
    origin := ⟨0,0⟩, box := {size := ⟨80,32⟩}, clip := none
    paragraph := none, textOrigin := ⟨8,3⟩, children := #[] }

private def timing : Timing := ⟨100,60,80,120⟩

private def interaction : Bool := Id.run do
  let tree := toggle false
  let session := (Lifecycle.step Lifecycle.empty (some tree.source)).1
  let input : ControlInput := {hovered := some tree.id, focused := some tree.id, keyboard := some tree.id}
  let .ok (some a) := read session {} tree | return false
  let .ok (some b) := read session input tree | return false
  let m := update .default 10 (some a) b none false timing
  let some v := lookup [m] session 40 tree.id | return false
  let ring := Theme.light.color .focusRing
  let control := v.colors b.state .light .standard
  return candidates {} input == [tree.id] && (candidates input input).isEmpty &&
    m.sample 10 == a.values && v.press > 0 && v.press < 255 &&
    v.hover > 0 && v.hover < 255 && v.focus > 0 && v.focus < 255 &&
    (v.ring ring).a == v.focus && WCAG.passes control.foreground control.background .text &&
    (m.sample 70).press == 255 && (m.sample 70).focus < 255 &&
    (m.sample 90).ring ring == ring && m.active 109 && !m.active 110 &&
    m.sample 110 == b.values && (lookup [m] session 110 tree.id).isNone

private def reversal : Bool := Id.run do
  let off := toggle false
  let on := toggle true
  let session := (Lifecycle.step Lifecycle.empty (some off.source)).1
  let .ok (some a) := read session {} off | return false
  let .ok (some b) := read session {} on | return false
  let m := update .default 0 (some a) b none false timing
  let same := update .default 30 (some b) b (some m) false timing
  let mid := same.sample 60
  let back := update .default 60 (some b) a (some same) false timing
  let x := mid.position 0 20
  return same.toggle == m.toggle && mid.toggle > 0 && mid.toggle < 255 &&
    0 < x && x < 20 && mid.position 20 0 < 20 &&
    back.sample 60 == mid && (back.sample 100).toggle < mid.toggle &&
    (back.sample 180).position 0 20 == 0 && (m.sample 120).position 0 20 == 20 &&
    (m.sample 0).colors b.state .light .prominent .accent b.checked ==
      a.state.colors .light .standard &&
    (m.sample 120).colors b.state .light .prominent .accent b.checked ==
      b.state.colors .light .prominent

private def cancel : Bool := Id.run do
  let t := toggle false
  let session := (Lifecycle.step Lifecycle.empty (some t.source)).1
  let newSession := (Lifecycle.step (Lifecycle.step session none).1 (some t.source)).1
  let input : ControlInput := {pressed := some t.id}
  let .ok (some a) := read session {} t | return false
  let .ok (some b) := read session input t | return false
  let .ok (some c) := read newSession input t | return false
  let .ok (some d) := read session input {t with style.disabled := true} | return false
  let .ok (some e) := read session input {t with env := t.env.set .reduceMotion true} | return false
  let m := update .default 0 (some a) b none false timing
  let replace := fun next => update .default 15 (some b) next (some m) false timing
  let forced := update .default 15 (some b) b (some m) true timing
  return m.active 15 && (lookup [m] newSession 15 t.id).isNone &&
    [forced,replace c,replace d,replace e,replace {b with hidden := true}].all
      (fun motion => (motion.retain 15).isNone && motion.sample 15 == motion.target.values)

private def pacing : Bool := Id.run do
  let t := toggle false
  let session := (Lifecycle.step Lifecycle.empty (some t.source)).1
  let .ok (some a) := read session {} t | return false
  let .ok (some b) := read session {hovered := some t.id} t | return false
  let m := update {Limits.default with animDuration := 40} 10 (some a) b none false timing
  let agrees := fun time =>
    let clock : Scheduler.Clock := {now := 1000, animation := time, lastFrame := some 994}
    let base : Scheduler.Plan := ⟨false,none⟩
    let p := Scheduler.planTracks clock 16 m.deadlines base
    p.frame == m.active time && p.wakeAt == wakeAt [m] time 1000 (some 994) 16
  return m.diagnostics == [.limitExceeded .animDuration 100 40] &&
    (m.diagnostics (some m)).isEmpty && [10,20,49,50,75].all agrees &&
    wakeAt [m] 40 1000 (some 994) 16 (some 1002) == some 1002

-- Use a bare control to isolate each painted channel from the model's
-- immediate label change. Compare complete raster surfaces at both ends.
private def pixels (old next : Tree) (before after : ControlInput) (duration : Nat) : Bool := Id.run do
  let session := (Lifecycle.step Lifecycle.empty (some old.source)).1
  let current := (Lifecycle.step session (some next.source)).1
  let replaced := (Lifecycle.step (Lifecycle.step current none).1 (some next.source)).1
  let .ok (some a) := read session before old | return false
  let .ok (some b) := read current after next | return false
  let m := update .default 10 (some a) b none false timing
  let .ok dst := Surface.new .default 80 32 | return false
  let raster := fun (p : PaintedTree) => (p.render (.ofRect dst.bounds) dst).bytes
  let .ok start := old.paint .one before | return false
  let .ok stop := next.paint .one after | return false
  let .ok first := next.paint .one after (lookup [m] current 10) | return false
  let .ok mid := next.paint .one after (lookup [m] current (10 + duration / 2)) | return false
  let .ok last := next.paint .one after (lookup [m] current (10 + duration)) | return false
  let .ok stale := next.paint .one after (lookup [m] replaced 20) | return false
  let .ok explicit := next.paint .one after (fun _ => some b.values) | return false
  let x := raster start
  let y := raster stop
  let z := raster mid
  return x != y && z != x && z != y && raster first == x && raster last == y &&
    raster stale == y && raster explicit == y && mid.root.id == next.id &&
    mid.root.frame == stop.root.frame && mid.ancestor == stop.ancestor

private def nested (fonts : LayoutFonts Limits.default) : Bool := Id.run do
  let view : View Nat := VStack do
    Button "Apply" 1
    TextField "Name" ⟨"",String.length⟩
  let .ok tree := (build view.one).toLayout fonts | return false
  let .ok out := tree.place .unbounded | return false
  let root := out.root
  let some button := root.locate [0] | return false
  let some field := root.locate [1] | return false
  let session := (Lifecycle.step Lifecycle.empty (some root.source)).1
  let input : ControlInput := {focused := some field.id, pressed := some button.id}
  let .ok (some a) := read session {} field | return false
  let .ok (some b) := read session input field | return false
  let m := update .default 0 (some a) b none false timing
  let .ok mid := root.paint .one input (lookup [m] session 40) | return false
  let .ok final := root.paint .one input | return false
  let some child := mid.locate [1] | return false
  let some sibling := mid.locate [0] | return false
  let some direct := final.locate [0] | return false
  let .roundedRect .. :: .border _ _ _ (.solid outline) :: _ := child.root.own | return false
  let .ok dst := Surface.new .default 240 120 | return false
  let raster := fun (p : PaintedTree) => (p.render (.ofRect dst.bounds) dst).bytes
  let base := Theme.light.color .boundary
  let focus := Theme.light.color .focusRing
  return outline == (m.sample 40).ring focus base && outline != base && outline != focus &&
    raster sibling == raster direct && raster mid != raster final

/-- Check the same snapshots a painter and the window scheduler consume. -/
def suite : Suite where
  name := "tree.controlMotion"
  run := do
    let a ← expect "press, hover, ring and independent expiry" interaction
    let b ← expect "switch colors, position and continuous reversal" reversal
    let c ← expect "retirement, disability and reduce motion" cancel
    let d ← expect "scheduler pacing and clamped durations" pacing
    let t := toggle false
    let e ← expect "hover pixels" (pixels t t {} {hovered := some t.id} timing.hover)
    let f ← expect "press pixels" (pixels t t {} {pressed := some t.id} timing.press)
    let focus : ControlInput := {focused := some t.id}
    let g ← expect "focus fade in and out" (pixels t t {} focus timing.focus &&
      pixels t t focus {} timing.focus)
    let h ← expect "switch pixels" (pixels t (toggle true) {} {} timing.toggle)
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "paint font" false
    let i ← expect "nested outline and unsampled sibling" (nested (.single face))
    return a+b+c+d+e+f+g+h+i

end Tests.Tree.ControlMotion
