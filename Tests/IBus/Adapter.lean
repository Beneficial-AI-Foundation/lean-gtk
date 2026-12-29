import LeanGtk.Backend.IBus.Adapter
import LeanGtk.View.Primitives
import LeanGtk.Widgets.SecureField
import Tests.IBus.AdapterReader
import Tests.IBus.AdapterStream
import Tests.Kit.Suite

/-! # IBus at the installed editor boundary (Plan.md §4.6 H-10, §4.9 X-6) -/

namespace Tests.IBus.Adapter
open LeanGtk LeanGtk.IBus LeanGtk.IBus.Adapter

private def lim := {Limits.default with eventQueue := 7,paragraphBytes := 32}
private abbrev Msg := Option String
private abbrev WindowState := Runtime.State (Bool × String) Msg lim
private def owner : WindowRoster.Owner := ⟨.main,1⟩
private def key : Native := ⟨{down := true,physical := 38,logical := .character 'a'},some 'a'⟩
private def wire : Wire.Key := ⟨97,30,0⟩

private def app : Program (Bool × String) Msg Empty Unit where
  init := ((false,""),[])
  update msg s := match msg with
    | some text => ((s.1,text),[])
    | none => ((!s.1,s.2),[])
  scene s :=
    let b : Binding String Msg := ⟨s.2,some⟩
    Window "Field" (if s.1 then SecureField "Key" b else TextField "Key" b)

private def toggle (w : WindowState) : WindowState :=
  (Runtime.step app w (.retry [{message := none}])).1

private def barriers (w : WindowState) : Bool := Id.run do
  let (s,some (.focus 1 (some _))) := (start lim 5).sync owner w | return false
  let .ok (held,some (.key ticket id _)) := s.offer owner w 0 key wire | return false
  let secret := toggle w
  let some editor := secret.host.route.editor | return false
  if !editor.input.secret || (focused owner secret).isSome then return false
  let .ok (_,none) := held.offer owner secret 1 key wire | return false
  let .ok (_,none) := held.accept owner secret (.text ticket (.commit "bad")) | return false
  let .ok (_,none) := held.accept owner secret (.key ticket id .fallback) | return false
  let (lost,some (.focus 2 none)) := held.sync owner secret | return false
  let plain := toggle secret
  let (fresh,some (.focus 3 (some _))) := lost.sync owner plain | return false
  let .ok (_,none) := fresh.accept owner plain (.text ticket (.commit "bad")) | return false
  let other := {owner with birth := 2}
  let protectedField := {w with cfg.host.routing.secure := fun _ => true}
  let (blurred,some (.focus 4 none)) := fresh.blur | return false
  return lost.held == 0 && fresh.ticket != some ticket && blurred.ticket.isNone &&
    !(held.live other w ticket) && (focused owner protectedField).isNone &&
    (held.sync other w).1.held == 0 && (held.sync owner w).2.isNone

private def timeout (w : WindowState) : Bool := Id.run do
  let .ok boot := Service.start lim "test" | return false
  let (s,some focus) := (start lim 5).sync owner w | return false
  let .ok d := boot.model.application focus | return false
  let .ok (s,some request) := s.offer owner w 3 key wire | return false
  let .ok d := d.model.application request | return false
  let .ok (s,some second) := s.offer owner w 4 {key with printable := some 'b'} {wire with symbol := 98}
    | return false
  let .ok d := d.model.application second | return false
  if s.held != 2 || d.model.held != 2 || s.deadline? != some 8 || (s.timeout 7).isSome then return false
  let some due := s.timeout 8 | return false
  let .ok endState := d.model.application due | return false
  let #[one,two] := endState.messages | return false
  if d.model.disconnected != #[one,two] || !endState.model.disabled then return false
  let .ok (next,some (.fallback t a)) := s.accept owner w one | return false
  let .ok (skipped,none) := next.accept owner w one | return false
  let .ok (last,some (.fallback _ b)) := skipped.accept owner w two | return false
  let (typed,_) := Runtime.step app w (.native (.key a.key))
  if !last.live owner typed t then return false
  let some c := a.printable | return false
  let (inserted,_) := Runtime.step app typed (.native (.text (.commit (String.singleton c))))
  return a == key && b.printable == some 'b' && next.held == 1 && last.held == 0 &&
    last.deadline?.isNone && inserted.model.2 == "a"

private def edit (w : WindowState) : Bool := Id.run do
  let (s,_) := (start lim 5).sync owner w
  let some t := s.ticket | return false
  let .ok (_,some (.text pre)) := s.accept owner w (.text t (.preedit "é" 2)) | return false
  let (overlay,_) := Runtime.step app w (.native (.text pre))
  let some editor := overlay.host.route.editor | return false
  if editor.input.composition.map (·.cursor) != some 2 || overlay.model.2 != "" then return false
  let .ok (_,some (.text commit)) := s.accept owner overlay (.text t (.commit "é")) | return false
  let (done,out) := Runtime.step app overlay (.native (.text commit))
  let some ed := done.host.route.editor | return false
  let .ok (_,some (.synthetic forwarded)) := s.accept owner done (.forward t wire) | return false
  let tooLarge := String.ofList (List.replicate 32 'a')
  return ed.input.composition.isNone && ed.input.history.length == 1 && done.model.2 == "é" &&
    out.processed == [some "é"] && forwarded == wire &&
    !(s.accept owner done (.text t (.preedit "a" 2))).isOk &&
    !(s.accept owner done (.text t (.commit tooLarge))).isOk &&
    !(s.accept owner done (.text t (.commit "a\x00b"))).isOk

private def capacity (w : WindowState) : Bool := Id.run do
  let mut s := ((start lim 1).sync owner w).1
  for i in [:lim.eventQueue - 2] do
    let .ok (next,some _) := s.offer owner w i key wire | return false
    s := next
  let some t := s.ticket | return false
  let .ok (next,none) := s.accept owner w (.key t 1 .handled) | return false
  return !(s.offer owner w 10 key wire).isOk && (next.offer owner w 10 key wire).isOk &&
    !(next.offer owner w 10 key {wire with state := 0x40000000}).isOk

/-- The test program has one actual retained binding, switched in place
between secure and ordinary mode without changing the focus address. -/
def suite : Suite where
  name := "ibus.adapter"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "adapter font" false
    let cfg : Runtime.Config Msg lim := {
      context := {fonts := .single face,constraints := .tight ⟨100,40⟩}
      target := {w := 100,h := 40}}
    let (initial,_) := Runtime.start app cfg
    let (w,_) := Runtime.step app initial (.native (.key {physical := 23,logical := .tab,down := true}))
    let a ← expect "focus and secret barriers" (barriers w && (focused owner initial).isNone)
    let b ← expect "service timeout and exactly once local fallback" (timeout w)
    let c ← expect "scalar cursor, transient preedit and validated commit" (edit w)
    let d ← expect "bounded local queue and handled release" (capacity w)
    -- One output at a time, and the bytes of the daemon up to the field.
    let e ← Tests.IBus.AdapterReader.suite.run
    let f ← Tests.IBus.AdapterStream.suite.run
    return a+b+c+d+e+f

end Tests.IBus.Adapter
