import LeanGtk.Backend.Wayland.Client
import Tests.Kit.Suite

/-! # Wayland discovery and toplevel transcripts (Plan.md §4.10 B-4 through B-6) -/

namespace Tests.Wayland.Client
open LeanGtk LeanGtk.Wayland.Wire LeanGtk.Wayland.Client

private def lim := {Limits.default with side := 1024,children := 4}
private abbrev S := State lim

private def packet (e : Endian) (schema : Schema) (args : List Arg) : Option Frame := do
  let b ← (Arguments.encode lim e schema args).toOption
  (Frame.decode lim e b).toOption

private def decoded (e : Endian) (bytes : ByteArray) (schema : Schema) (args : List Arg) :=
  (Arguments.decode lim e schema bytes).toOption == some args

private def connect (e : Endian) : Option S := do
  let (s,#[list,sync]) ← (start lim e).toOption | none
  guard (decoded e list ⟨1,1,[.newId]⟩ [.newId 2] && decoded e sync ⟨1,0,[.newId]⟩ [.newId 3])
  let done ← packet e ⟨3,0,[.uint]⟩ [.uint 77]
  guard (!(s.receive done).isOk && !(s.openWindow "early" "demo").isOk)
  let mut s := s
  for (n,iface) in [(6,"xdg_wm_base"),(8,"wl_compositor")] do
    let event ← packet e ⟨2,0,[.uint,.string false,.uint]⟩ [.uint n,.string (some iface),.uint 6]
    s := (← (s.receive event).toOption).state
  let ⟨t,.ready,#[comp,wm]⟩ ← (s.receive done).toOption | none
  let schema : Schema := ⟨2,0,[.uint,.dynamicId]⟩
  guard (decoded e comp schema [.uint 8,.dynamicId "wl_compositor" 4 4] &&
    decoded e wm schema [.uint 6,.dynamicId "xdg_wm_base" 1 5])
  let deleted ← packet e ⟨1,1,[.uint]⟩ [.uint 3]
  let u := (← (t.receive deleted).toOption).state
  guard (!(u.receive done).isOk)
  return u

private def window (e : Endian) : Option (S × Window) := do
  let s ← connect e
  let (t,w,#[a,b,c,d,f,g]) ← (s.openWindow "Δ" "demo").toOption | none
  guard (decoded e a ⟨4,0,[.newId]⟩ [.newId 3] &&
    decoded e b ⟨5,2,[.newId,.object false]⟩ [.newId 6,.object 3] &&
    decoded e c ⟨6,1,[.newId]⟩ [.newId 7] &&
    decoded e d ⟨7,2,[.string false]⟩ [.string (some "Δ")] &&
    decoded e f ⟨7,3,[.string false]⟩ [.string (some "demo")] &&
    decoded e g ⟨3,6,[]⟩ [] && (t.presentable w.surface).isNone)
  return (t,w)

private def configure (e : Endian) : Option Unit := do
  let (s,w) ← window e
  let (s,other,_) ← (s.openWindow "other" "demo").toOption
  let ping ← packet e ⟨5,0,[.uint]⟩ [.uint 0xffffffff]
  let ⟨_,.ping _,#[pong]⟩ ← (s.receive ping).toOption | none
  guard (decoded e pong ⟨5,3,[.uint]⟩ [.uint 0xffffffff])
  let hint := fun x flags => packet e ⟨7,0,[.int,.int,.array]⟩ [.int x,.int 0,.array flags]
  let flags := (e.write32 (e.write32 (.empty 8) 2) 4).bytes
  for invalid in [← hint (-1) flags,← hint 1025 flags,← hint 10 ⟨#[1]⟩,
      ← hint 10 ⟨Array.replicate 20 0⟩,{ping with opcode := 1}] do
    guard (!(s.receive invalid).isOk)
  let t := (← (s.receive (← hint 800 flags)).toOption).state
  let u := (← (t.receive (← hint 640 flags)).toOption).state
  guard ((u.presentable w.surface).isNone)
  guard (!(u.control w.surface .maximize).isOk)
  let event ← packet e ⟨6,0,[.uint]⟩ [.uint 0xffffffff]
  let ⟨a,.configured _,#[ack]⟩ ← (u.receive event).toOption | none
  let ready ← a.presentable w.surface
  guard (decoded e ack ⟨6,4,[.uint]⟩ [.uint 0xffffffff] &&
    ready.current == {width := 640,fullscreen := true,activated := true} &&
    (a.presentable other.surface).isNone && !(a.receive event).isOk)
  for (action,opcode) in [(Control.maximize,9),(.restore,10),(.minimize,13)] do
    let bytes ← (a.control w.surface action).toOption
    guard (decoded e bytes ⟨7,opcode,[]⟩ [])
  guard (!(a.control other.surface .maximize).isOk)
  let wrap ← packet e ⟨6,0,[.uint]⟩ [.uint 0]
  let ⟨_,.configured updated,#[reply]⟩ ← (a.receive wrap).toOption | none
  guard (updated.current == ready.current && decoded e reply ⟨6,4,[.uint]⟩ [.uint 0])

private def lifecycle : Option Unit := do
  let (s,w) ← window .little
  let close : Frame := ⟨7,1,{}⟩
  let ⟨t,.close h,#[]⟩ ← (s.receive close).toOption | none
  guard (h == w.surface && !t.finish.isOk)
  let (u,#[a,b,c]) ← (t.closeWindow h).toOption | none
  guard (decoded .little a ⟨7,0,[]⟩ [] && decoded .little b ⟨6,0,[]⟩ [] &&
    decoded .little c ⟨3,0,[]⟩ [] && !(u.closeWindow h).isOk)
  let ⟨_,.none,#[]⟩ ← (u.receive close).toOption | none
  let freed := (← (u.receive ⟨1,1,⟨#[3,0,0,0]⟩⟩).toOption).state
  let (v,fresh,_) ← (freed.openWindow "new" "demo").toOption
  guard (fresh.surface.id == h.id && fresh.surface != h && !(v.closeWindow h).isOk)
  let event ← packet .little ⟨fresh.shell.id,0,[.uint]⟩ [.uint 8]
  let v := (← (v.receive event).toOption).state
  guard ((v.control fresh.surface .restore).isOk && !(v.control h .restore).isOk)
  let (last,_) ← (v.closeWindow fresh.surface).toOption
  let (closed,bye) ← last.finish.toOption
  guard (decoded .little bye ⟨5,0,[]⟩ [] && !closed.finish.isOk &&
    !(closed.openWindow "late" "demo").isOk)

/-- Simulate both byte orders, configure transactions and destruction. -/
def suite : Suite where
  name := "wayland.client"
  run := do
    let a ← expect "registry sync, ping, pending hints and serial wrap" (configure .little).isSome
    let b ← expect "big-endian xdg-shell transcript" (configure .big).isSome
    let c ← expect "ordered teardown, late close and generation reuse" lifecycle.isSome
    return a+b+c

end Tests.Wayland.Client
