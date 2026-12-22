import LeanGtk.App.Commands
import LeanGtk.App.Storage
import Tests.Kit.Suite

/-! # Pure settings persistence and effect delivery (Plan.md §4.11 C-2, §5.7) -/

namespace Tests.App.Storage
open LeanGtk LeanGtk.Storage

private def zoom : Key Nat := ⟨⟨"notes","zoom"⟩,2⟩
private def other : Key Nat := ⟨⟨"viewer","zoom"⟩,2⟩
private def recent : Key (Array (String × Nat)) := ⟨⟨"notes","recent"⟩,1⟩

private def persistence : Bool := Id.run do
  let empty : Memory := {}
  let .ok none := empty.read zoom | return false
  let (a,.write _ (.ok ())) := empty.run (.write zoom.address (zoom.encode 125)) | return false
  let (b,_) := a.run (.write other.address (other.encode 90))
  let list := #[("Résumé",4),("Tea",7)]
  let (c,_) := b.run (.write recent.address (recent.encode list))
  let (d,_) := c.run (.write zoom.address (zoom.encode 150))
  let .ok (some 125) := c.read zoom | return false
  let .ok (some 150) := d.read zoom | return false
  let (e,.remove _ (.ok ())) := d.run (.remove zoom.address) | return false
  let (f,.remove _ (.ok ())) := e.run (.remove zoom.address) | return false
  let .ok none := f.read zoom | return false
  let .ok (some 90) := f.read other | return false
  let .ok (some rows) := f.read recent | return false
  return list == rows

private def errors : Bool := Id.run do
  let .error (.protocol _ _) := zoom.decode (.write zoom.address (.ok ())) | return false
  let .error (.protocol _ _) := zoom.decode (.read other.address (.ok none)) | return false
  let .error (.unsupported _) :=
    zoom.decode (.read zoom.address (.ok (some ⟨1,.int 100⟩))) | return false
  let .error (.invalidArgument _) :=
    zoom.decode (.read zoom.address (.ok (some ⟨2,.int (-1)⟩))) | return false
  let err := Error.notFound "profile unavailable"
  let .error reason := zoom.decode (.read zoom.address (.error err)) | return false
  return reason == err

private def app : Program Nat Nat Request Response where
  init := (100,[zoom.write 130,zoom.read,zoom.remove])
  update value _ := (value,[])
  scene _ := Window "Settings" (pure ())
  onEffect _ reply := (zoom.decode reply).toOption.join

private def delivery : Bool := Id.run do
  let batch := Commands.run .initial Lifecycle.empty
    ({} : Commands.State Nat .default) app.init.2
  let [(0,w),(1,r),(2,d)] := batch.effects | return false
  if w != .write zoom.address (zoom.encode 130) || r != .read zoom.address ||
      d != .remove zoom.address then return false
  let memory : Memory := {}
  let (a,writeReply) := memory.run w
  let (b,readReply) := a.run r
  let (c,removeReply) := b.run d
  let .ok none := c.read zoom | return false
  let (s,none) := Commands.effectDone app batch.state 0 writeReply | return false
  let (t,some 130) := Commands.effectDone app s 1 readReply | return false
  let (u,none) := Commands.effectDone app t 1 readReply | return false
  let (v,none) := Commands.effectDone app u 2 removeReply | return false
  return v.effects.isEmpty && batch.errors.isEmpty

/-- Reference persistence, decoding checks and exactly-once runtime delivery. -/
def suite : Suite where
  name := "app.storage"
  run := do
    let a ← expect "typed overwrite, scope isolation and removal" persistence
    let b ← expect "settings protocol and schema errors" errors
    let c ← expect "host commands and duplicate reply suppression" delivery
    return a+b+c

end Tests.App.Storage
