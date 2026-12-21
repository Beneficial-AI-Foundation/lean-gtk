import LeanGtk.App.Embed
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Host-owned GUI operations and continuations (Plan.md §3.3, C-0, R-PDF-10) -/

namespace Tests.App.Embed
open LeanGtk

private def lim := {Limits.default with eventQueue := 2, msgsPerFrame := 1}
private abbrev Config := LeanGtk.Runtime.Config Nat lim

private def app : Program Nat Nat Nat Nat where
  init := (99,[.quit])
  update n model := (model + n,[])
  scene _ := Window "Embedded" (Text "Page")
  subscriptions _ := [1,2,3,4].map fun n => .rawKeys (fun _ => n)
  onEffect _ answer := some answer

private def delivery (cfg : Config) : Bool := Id.run do
  let (_,some foreignToken) := Activation.State.initial.observe
    ⟨.key {physical := 1,logical := .space,down := true},false⟩ | return false
  let (s,out) := LeanGtk.Embed.start app cfg 10 [
    .app 7,.clipboardWrite foreignToken "refused",.task ⟨fun _ => 8⟩,.app 9,.app 11]
  let [.app 0 7,.task 0 job,.app 1 9] := out.ops | return false
  if s.more || !out.published || out.present.isEmpty || out.errors != [Cmd.denied] ||
      s.state.model != 10 || s.deferred.length != 1 then return false
  let .ok (s,out) := s.step (.effectDone 1 20) | return false
  let [.app 2 11] := out.ops | return false
  if s.state.model != 30 || !s.deferred.isEmpty then return false
  let .ok (s,_) := s.step (.effectDone 1 20) | return false
  let .ok (s,_) := s.step (.acknowledge 0) | return false
  let .ok (s,_) := s.step (.taskDone 0 (job.run ())) | return false
  let .ok (s,_) := s.step (.acknowledge 2) | return false
  return s.state.model == 38 && s.state.host.commands.effects.isEmpty

private def drain (cfg : Config) : Bool := Id.run do
  let (s,_) := LeanGtk.Embed.start app cfg 0
  let .error _ := s.step .resume | return false
  let .ok (s,a) := s.step (.native (.key {physical := 1,logical := .space,down := true}))
    | return false
  if a.published || !s.more || s.state.model != 1 then return false
  let .error _ := s.step (.clock 100) | return false
  let .ok (s,b) := s.step .resume | return false
  let .ok (s,c) := s.step .resume | return false
  let .ok (s,d) := s.step .resume | return false
  if b.published || c.published || !d.published || s.more || s.state.model != 10 then return false
  let .ok (s,_) := s.step (.clock 100) | return false
  let .ok (_,out) := s.step (.native (.window .closeRequested)) | return false
  return out.exit == some 0

/-- Test the adapter against the native runtime without a driver or display. -/
def suite : Suite where
  name := "app.embed"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "embedding font" false
    let cfg : Config := {context := {fonts := .single face, constraints := .tight ⟨80,40⟩}
                         target := {w := 80,h := 40}}
    let a ← expect "ordered operations, rejection, backpressure and replies" (delivery cfg)
    let b ← expect "continuations precede fresh input and final exit" (drain cfg)
    return a + b

end Tests.App.Embed
