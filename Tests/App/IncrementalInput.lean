import LeanGtk.App.Fast.Input
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Headless native motion and bridge checks (Plan.md §4.6 H-8, H-9, §4.9 X-1, §8.4) -/

namespace Tests.App.IncrementalInput
open LeanGtk LeanGtk.Runtime

private def lim : Limits := {Limits.default with eventQueue := 8, msgsPerFrame := 1}
private abbrev WindowState := State Nat Nat lim

private def counter : Program Nat Nat Nat Nat where
  init := (0,[])
  update msg n := (n+msg,[])
  scene n := Window (toString n) (Button (toString n) 1)

private def pointer (a : PointerAction) (x : Len := 3) : RawEvent :=
  .pointer {action := a,position := ⟨x,3⟩}

private def hover : List RawEvent :=
  [pointer .enter,pointer .move 2,pointer .move 4,pointer .move]

private def barriers (s : WindowState) : Bool :=
  let raw := hover ++ [pointer (.down 1),pointer .move 4,pointer .move,
    pointer (.up 1),.key {physical := 3,logical := .tab,down := true},
    pointer .move 5,pointer .move,pointer (.down 1),.window (.focus false)]
  let full := Input.dispatch .everySample s raw
  let out := Input.dispatch .hover s raw
  full.events.length == out.events.length + 3 && out.events.any (·.synthetic) &&
    full.events.filter Coalesce.barrier == out.events.filter Coalesce.barrier &&
    full.state.route.stream == out.state.route.stream &&
    full.state.route.pointer == out.state.route.pointer && out.state.route.gate.dwell.isNone &&
    out.state.route.activation.issued == full.state.route.activation.issued

private def protectedPaths (s : WindowState) : Bool :=
  let secure := {s with cfg.host.routing.secure := fun _ => true}
  let gesture := {s with cfg.host.routing.recognizers := fun _ => [.hover]}
  let app := {counter with
    scene := fun _ =>
      Window "hover" ((Button "hover" 1).onHover fun _ => 2)}
  let (observed,_) := start app s.cfg
  [secure,gesture,observed].all fun state =>
    let out := Input.dispatch .hover state hover
    !Input.eligible .hover state && out.events.length == 4 &&
      out.events == (Input.reference state hover).events

private def publication (s : WindowState) : Bool := Id.run do
  let cache := Accessibility.initial s
  let clicked := Input.stepAccessible .hover .ordinary counter s cache
    (hover ++ [pointer (.down 1),pointer (.up 1)])
  let (n,out) := clicked.1
  let .splice _ := clicked.2.change | return false
  let again := Input.stepAccessible .hover .ordinary counter clicked.1.1 clicked.2.cache
    [pointer .move 4,pointer .move 3]
  let .unchanged := again.2.change | return false
  let closed := Input.stepAccessible .everySample .ordinary counter again.1.1 again.2.cache
    [.window .closed]
  return out.events.length == 4 && out.published && n.model == 1 &&
    clicked.2.change.apply cache.tree == n.accessibility &&
    again.1.2.events.length == 1 && again.2.cache.tree == again.1.1.accessibility &&
    closed.1.1.closed && (closed.2.change.apply again.2.cache.tree).isNone

private def deferred (cfg : Config Nat lim) : Bool := Id.run do
  let burst := {counter with
    subscriptions := fun _ =>
      (List.range 9).map fun _ => .rawKeys fun _ => 1}
  let (s,_) := start burst cfg
  let cache := Accessibility.initial s
  let raw := hover ++ [.key {physical := 1,logical := .tab,down := true}]
  let result := Input.stepAccessible .hover .ordinary burst s cache raw
  let (n,out) := result.1
  let .splice patch := result.2.change | return false
  return !out.published && out.retry.length == 1 && out.processed == [1] &&
    n.host.queue.items.size == 7 && n.host.route.focus.isSome && !patch.insert.isEmpty &&
    result.2.change.apply cache.tree == n.accessibility

/-- Run real dispatch, retry and publication on one headless button. -/
def suite : Suite where
  name := "app.incrementalInput"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "input font" false
    let cfg : Config Nat lim :=
      {context := {fonts := .single face, constraints := .tight ⟨80,40⟩},target := {w := 80,h := 40}}
    let (s,_) := start counter cfg
    let a ← expect "press, held motion, key and synthetic reset" (barriers s)
    let b ← expect "secure and path-sensitive hosts retain all samples" (protectedPaths s)
    let c ← expect "live click, unchanged hover and closed bridge" (publication s)
    let d ← expect "deferred publication, overflow suffix and focus splice" (deferred cfg)
    return a+b+c+d

end Tests.App.IncrementalInput
