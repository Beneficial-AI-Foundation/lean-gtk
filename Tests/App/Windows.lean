import LeanGtk.Backend.Headless
import LeanGtk.View.Primitives
import LeanGtk.Widgets.Canvas
import LeanGtk.View.Offset
import LeanGtk.View.Transition
import Tests.Kit.Suite

/-! # Shared model, independent windows (Plan.md §3.3, §4.6 H-5, §4.7, §4.11 C-1) -/

namespace Tests.App.Windows
open LeanGtk LeanGtk.Headless.Multi

private def lim : Limits := {Limits.default with eventQueue := 4,msgsPerFrame := 1}
private abbrev Cfg := Runtime.Config Nat lim
private abbrev App := Program Nat Nat Nat Nat
private abbrev Run := Round Nat Nat Nat Nat lim
private def auxKey := WindowKey.named "document"
private def a : WindowRoster.Owner := ⟨.main,1⟩
private def b : WindowRoster.Owner := ⟨auxKey,1⟩

private def click (o : WindowRoster.Owner) : List (LeanGtk.Windows.Input Nat Nat) :=
  [.native o (.pointer {action := .down 1,position := ⟨3,3⟩}),
   .native o (.pointer {action := .up 1,position := ⟨3,3⟩})]

private def counter : App where
  init := (0,[.app 100,.task ⟨fun _ => 3⟩])
  update i n := (n+i,[.app (n+i)])
  scene n := (Window (toString n) (Button (toString n) 1)).addWindow auxKey
    s!"Second {n}" (Button (toString n) 2) {initial := some ⟨64,32⟩}
  onEffect _ r := some r

private def effects (r : Run) := r.steps.toList.flatMap fun x => x.output.effects
private def frames (r : Run) := r.steps.toList.flatMap fun x => x.output.frames.toList.map (·.owner)

private def shared (cfg : Cfg) : Bool := Id.run do
  let .ok boot := start counter cfg | return false
  let .ok primary := boot.surface .main | return false
  let .ok second := boot.surface auxKey | return false
  let .ok r := replay counter cfg (click b ++ click a) | return false
  let .ok changed := r.surface .main | return false
  let .ok other := r.surface auxKey | return false
  let .ok ignored := send counter r (.effectDone a 1 1000) | return false
  let .ok reply := send counter ignored (.effectDone b 1 10) | return false
  let .ok again := send counter reply (.effectDone b 1 10) | return false
  let .ok task := send counter again (.taskDone a 0 3) | return false
  let .ok refresh := send counter task (.native b (.window .expose)) | return false
  let .ok idle := send counter refresh .pump | return false
  let #[last] := idle.steps | return false
  return primary.w == 80 && second.w == 64 && primary.bytes != changed.bytes &&
    second.bytes != other.bytes && frames boot == [a,b] &&
    (r.steps.toList.flatMap fun x => x.output.tasks).length == 1 &&
    effects r == [(a,0,100),(b,1,2),(a,2,3)] && r.machine.state.model == 3 &&
    ignored.machine.state.model == 3 && effects reply == [(b,3,13)] &&
    again.machine.state.model == 13 && task.machine.state.model == 16 &&
    frames refresh == [b] && last.output.plan == ⟨false,none⟩ && frames idle == []

private def focus (cfg : Cfg) : Bool := Id.run do
  let .ok boot := start counter cfg | return false
  let .ok tab := send counter boot (.native b (.key {physical := 1,logical := .tab,down := true}))
    | return false
  let .ok resize := send counter tab (.native b (.window (.resized ⟨52,26⟩))) | return false
  let some root := resize.machine.state.lookup .main | return false
  let some doc := resize.machine.state.lookup auxKey | return false
  let .ok closed := send counter resize (.native b (.window .closeRequested)) | return false
  let .ok reopened := send counter closed (.reopen auxKey) | return false
  let some current := reopened.machine.state.roster.owner? auxKey | return false
  let some fresh := reopened.machine.state.lookup auxKey | return false
  let .ok one := send counter reopened (.native a (.window .closed)) | return false
  let #[first] := one.steps | return false
  let .ok quit := send counter one (.native current (.window .closeRequested)) | return false
  let #[last] := quit.steps | return false
  return root.host.route.focus.isNone && doc.host.route.focus.isSome &&
    root.cfg.target.w == 80 && doc.cfg.target.w == 52 && frames resize == [b] &&
    closed.machine.state.roster.owners == [a] && current.birth > b.birth &&
    fresh.host.route.focus.isNone && fresh.cfg.target.w == 64 &&
    !(send counter reopened (.native b (.window .closed))).isOk &&
    first.output.cancelTasks == #[(a,0)] && first.output.exit.isNone && last.output.exit == some 0

private def clocks (cfg : Cfg) : Bool := Id.run do
  let p := {counter with init := (0,[]),subscriptions := fun _ =>
    [.frames (fun _ => 10),.every 5 1,.appearance (fun _ => 100)]}
  let .ok boot := start p {cfg with host.interval := 5} | return false
  let .ok tick := send p boot (.clock 5) | return false
  let .ok same := send p tick (.clock 5) | return false
  let .ok changed := send p same (.appearance {reduceMotion := true}) | return false
  let .ok closed := send p changed (.native a (.window .closed)) | return false
  let .ok tick2 := send p closed (.clock 10) | return false
  let some doc := changed.machine.state.lookup auxKey | return false
  let some last := tick2.steps.back? | return false
  return tick.machine.state.model == 11 && effects tick == [(a,0,1),(a,1,11)] &&
    frames tick == [a,b] && (tick.steps.pop.all fun x => x.surfaces.isEmpty) &&
    frames same == [] && effects same == [] && changed.machine.state.model == 111 &&
    doc.animation.forceReduce && tick2.machine.state.model == 122 &&
    effects tick2 == [(b,3,112),(b,4,122)] && last.output.plan.wakeAt == some 15

private def backpressure (cfg : Cfg) : Bool := Id.run do
  let p := {counter with init := (0,[.app 1,.app 2,.app 3,.app 4,.app 5,.app 6])}
  let .ok r := replay p cfg (click b) | return false
  let .ok x := send p r (.acknowledge a 0) | return false
  let .ok y := send p x (.acknowledge a 1) | return false
  let .ok z := send p r (.native a (.window .closed)) | return false
  return effects r == [(a,0,1),(a,1,2),(a,2,3),(a,3,4)] &&
    r.machine.pending.length == 3 && r.machine.state.model == 2 &&
    effects x == [(a,4,5)] && effects y == [(a,5,6),(b,6,2)] && y.machine.pending.isEmpty &&
    effects z == [(a,4,5),(a,5,6),(b,6,2)] && z.machine.pending.isEmpty

private def dynamic (cfg : Cfg) : Bool := Id.run do
  let app : App := {counter with
    init := (0,[])
    update := fun m n => (n+m,[.app m])
    scene := fun n =>
      let base := Window (toString n) (Button "Open" 1)
      let doc : WindowSpec Nat := {
        key := auxKey, title := "Doc"
        content := .emit {kind := .button, handlers := {
          onAppear := some 10,onDisappear := some 100,onTap := some 1}}}
      if n % 10 == 1 then {base with additional := #[doc]}
      else if n % 10 == 2 then {toWindowSpec := doc,additional := #[base.toWindowSpec]}
      else base}
  let .ok r := replay app cfg (click a) | return false
  let some old := r.machine.state.roster.owner? auxKey | return false
  let .ok reordered := replay app cfg (click a ++ click a) | return false
  let .ok removed := replay app cfg (click a ++ click a ++ click old) | return false
  return r.machine.state.model == 11 && reordered.machine.state.model == 12 &&
    reordered.machine.state.roster.owners == [old,a] && removed.machine.state.model == 113 &&
    removed.machine.state.roster.owners == [a] && !(removed.surface auxKey).isOk &&
    (effects removed).map (fun x => x.2.2) == [1,10,1,1,100] &&
    (removed.steps.toList.flatMap fun x => x.output.removed) == [old]

private def authority (cfg : Cfg) : Bool := Id.run do
  let app : Program (Option UserActivation) UserActivation Empty Unit := {
    init := (none,[])
    update := fun token old => (some token,[.clipboardWrite (old.getD token) "x"])
    scene := fun _ => (Window "A" (Text "A")).addWindow auxKey "B" (Text "B")
    subscriptions := fun _ => [.activated (fun _ t => t)] }
  let settings : Runtime.Config UserActivation lim := {context := cfg.context,target := cfg.target}
  let press := RawEvent.key {physical := 1,logical := .tab,down := true}
  let .ok x := start app settings | return false
  let .ok y := send app x (.native a press) | return false
  let .ok z := send app y (.native b press) | return false
  let some t := y.machine.state.model | return false
  let some u := z.machine.state.model | return false
  let #[first] := y.steps | return false
  let #[second] := z.steps | return false
  let #[(_,r)] := first.output.records | return false
  let #[(_,q)] := second.output.records | return false
  let .privileged .. := r.request | return false
  let .denied .. := q.request | return false
  return t != u && second.output.errors.size == 1

private def overflow (cfg : Cfg) : Bool := Id.run do
  let p := {counter with
    init := (0,[])
    subscriptions := fun _ => [1,2,3,4,5].map fun i => .rawKeys (fun _ => i)}
  let .ok boot := start p cfg | return false
  let event : LeanGtk.Windows.Input Nat Nat := .native b (.key {physical := 1,logical := .tab,down := true})
  let .ok (part,first) := LeanGtk.Windows.step p boot.machine event | return false
  let .ok r := send p boot event | return false
  let .ok ack := send p r (.acknowledge b 0) | return false
  let .ok quit := send p ack .quit | return false
  let #[last] := quit.steps | return false
  return part.busy && first.processed == [(b,1)] && first.frames.isEmpty &&
    !(LeanGtk.Windows.step p part (.native a (.window .expose))).isOk &&
    r.steps.size == 5 && r.steps.pop.all (fun sample => sample.surfaces.isEmpty) &&
    r.steps.all (fun sample => sample.output.processed.length ≤ 1) &&
    r.machine.state.model == 15 && frames r == [a,b] &&
    effects r == [(b,0,1),(b,1,3),(b,2,6),(b,3,10)] && effects ack == [(b,4,15)] &&
    last.output.removed == [a,b] && last.output.exit == some 0

private def invalid (cfg : Cfg) : Bool := Id.run do
  let p := {counter with scene := fun n =>
    if n == 0 then counter.scene n
    else (counter.scene n).addWindow auxKey "Duplicate" (Button "Duplicate" 3)}
  let .ok boot := start p cfg | return false
  let .ok r := send p boot (.effectDone a 0 2) | return false
  let .ok before := boot.surface auxKey | return false
  let .ok after := r.surface auxKey | return false
  let #[sample] := r.steps | return false
  return r.machine.state.model == 2 && effects r == [(a,1,2)] && sample.output.errors.size == 1 &&
    r.machine.state.roster.owners == [a,b] && sample.surfaces.isEmpty && before.bytes == after.bytes

private def startup (cfg : Cfg) : Bool := Id.run do
  let .ok quit := start {counter with init := (0,[.app 7,.quit])} cfg | return false
  let .ok close := start {counter with init := (0,[.closeWindow])} cfg | return false
  let #[x] := quit.steps | return false
  let #[y] := close.steps | return false
  return x.output.exit == some 0 && effects quit == [(a,0,7)] &&
    x.output.added.isEmpty && x.output.removed.isEmpty && x.output.frames.isEmpty &&
    y.output.exit.isNone && y.output.added == [b] && y.output.removed.isEmpty &&
    frames close == [b] && close.machine.state.roster.owners == [b]

private def repair (cfg : Cfg) : Bool := Id.run do
  let p := {counter with scene := fun n =>
    if n == 0 then counter.scene n
    else (Window "A" (Text "A")).addWindow auxKey "B" (Text "B")}
  let .ok boot := start p cfg | return false
  let .ok tab := send p boot (.native b (.key {physical := 1,logical := .tab,down := true}))
    | return false
  let .ok replaced := send p tab (.effectDone a 0 1) | return false
  let some w := replaced.machine.state.lookup auxKey | return false
  let .ok pumped := send p replaced .pump | return false
  let some next := pumped.machine.state.lookup auxKey | return false
  let .ok idle := send p pumped .pump | return false
  let #[last] := idle.steps | return false
  return w.dirty && w.host.route.focus.isNone && frames pumped == [b] &&
    !next.dirty && last.output.plan == ⟨false,none⟩ && frames idle == []

private def red := Rgba.ofRgb 255 0 0
private def blue := Rgba.ofRgb 0 0 255

private def reader : App where
  init := (0,[])
  update m _ := (m,[])
  scene n :=
    let color := if n == 1 then blue else red
    let huge : DisplayList := .fill (.rect (-200) (-200) 900 900) .nonzero (.solid color)
    let page : View Nat := (Canvas huge ⟨500,400⟩).offset ⟨0,-18⟩
    let view : View Nat := ZStack do
      if n == 0 then
        page.onTap (withAnimation (.linear 100000000) 1) |>.transition .opacity |>.id "before"
      else
        page.onTap 2 |>.id "after"
    {Window "Untrusted document" view with options := {initial := some ⟨144,80⟩,fullScreen := n == 1}}

-- Compare the actual front against an independently painted, content-free strip.
private def strip (cfg : Cfg) (surface : Surface) (size : Size) : Bool := Id.run do
  let w : WindowChrome := {size,identity := cfg.applicationName}
  let v : View Empty := w.bars
  let .ok t := (build v.one).toLayout cfg.context.fonts | return false
  let .ok layout := t.place (.tight size) | return false
  let .ok bars := layout.root.paint cfg.context.scale | return false
  let .ok dst := Surface.new lim surface.w surface.h | return false
  let reference := bars.render (.ofRect dst.bounds) dst
  for y in [:(cfg.context.scale.edge w.strip.y1).toNat] do
    if surface.row y != reference.row y then return false
  return surface.get 3 3 == Theme.light.color .accent

private def fullScreen (cfg : Cfg) : Bool := Id.run do
  let cfg := {cfg with applicationName := "Reader"}
  let .ok first := start reader cfg | return false
  let .ok ordinary := first.surface .main | return false
  let .ok entering := replay reader cfg (click a) | return false
  let .ok entered := entering.surface .main | return false
  let .ok half := send reader entering (.clock 50000000) | return false
  let some live := half.machine.state.lookup .main | return false
  let .ok mid := half.surface .main | return false
  let .ok resized := send reader half (.native a (.window (.resized ⟨168,68⟩))) | return false
  let .ok larger := resized.surface .main | return false
  let .ok settled := send reader resized (.clock 100000000) | return false
  let .ok done := settled.surface .main | return false
  let .ok small := send reader settled (.native a (.window (.resized ⟨144,16⟩))) | return false
  let .ok tiny := small.surface .main | return false
  let .ok ignored := send reader settled (.native a (.pointer {action := .down 1,position := ⟨3,24⟩}))
    | return false
  let .ok stayed := send reader ignored (.native a (.pointer {action := .up 1,position := ⟨3,24⟩}))
    | return false
  let .ok down := send reader stayed (.native a (.pointer {action := .down 1,position := ⟨3,40⟩}))
    | return false
  let .ok left := send reader down (.native a (.pointer {action := .up 1,position := ⟨3,40⟩}))
    | return false
  let .ok after := left.surface .main | return false
  return ordinary.get 3 3 == red && live.transitions.ghosts.size == 1 &&
    strip cfg entered ⟨144,80⟩ && strip cfg mid ⟨144,80⟩ && mid.get 3 40 != blue &&
    larger.w == 168 && strip cfg larger ⟨168,68⟩ && strip cfg done ⟨168,68⟩ &&
    done.get 3 32 == blue && tiny.h == 16 && strip cfg tiny ⟨144,16⟩ &&
    stayed.machine.state.model == 1 && left.machine.state.model == 2 && after.get 3 3 == red

/-- Native inputs, redraw, clock fan-out, closure, backpressure and command authority. -/
def suite : Suite where
  name := "app.windows"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "window font" false
    let cfg : Cfg := {context := {fonts := .single face, constraints := .tight ⟨80,40⟩}
                      target := {w := 80,h := 40}}
    let x ← expect "one init, two live fronts, global IDs and one reply" (shared cfg)
    let y ← expect "independent geometry, focus, task cancellation and reopening" (focus cfg)
    let z ← expect "single periodic, frame and appearance subscription across primary close" (clocks cfg)
    let w ← expect "ordered owner-tagged command retries and close under pressure" (backpressure cfg)
    let d ← expect "appearance, reorder, removal and final departure callback" (dynamic cfg)
    let e ← expect "activation cannot cross a window boundary" (authority cfg)
    let f ← expect "no publication across retry or message budget boundaries" (overflow cfg)
    let g ← expect "invalid sibling preserves both fronts and reports a diagnostic" (invalid cfg)
    let h ← expect "init closes only windows already known to the backend" (startup cfg)
    let i ← expect "manual pump resamples repaired focus once" (repair cfg)
    let j ← expect "full-screen identity survives ghosts, resize and content hits" (fullScreen cfg)
    return x+y+z+w+d+e+f+g+h+i+j

end Tests.App.Windows
