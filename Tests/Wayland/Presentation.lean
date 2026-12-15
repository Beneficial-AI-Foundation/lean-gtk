import LeanGtk.Backend.Wayland.Presentation
import Tests.Kit.Suite

/-! # Wayland presentation wire transcripts (Plan.md §4.10 B-4, B-5, B-8) -/

namespace Tests.Wayland.Presentation
open LeanGtk LeanGtk.Wayland LeanGtk.Wayland.Wire
open LeanGtk.Wayland.Presentation (start)

private def lim := Limits.default

private def packet (e : Endian) (s : Schema) (args : List Arg) : Option Frame := do
  let b ← (Arguments.encode lim e s args).toOption
  (Frame.decode lim e b).toOption

private def decoded (e : Endian) (b : ByteArray) (s : Schema) (args : List Arg) :=
  (Arguments.decode lim e s b).toOption == some args

private def connect (e : Endian) (version : UInt32) (viewport scale : Bool) :
    Option (Client.State lim × Client.Window) := do
  let (c,_) ← (Client.start lim e).toOption
  let mut catalog := c
  for (id,iface,v) in [(21,"wl_compositor",version),(22,"xdg_wm_base",6),(23,"wl_shm",1),
      (24,"wp_viewporter",1),(25,"wp_fractional_scale_manager_v1",1)] do
    if (id == 24 && !viewport) || (id == 25 && !scale) then continue
    let f ← packet e ⟨2,0,[.uint,.string false,.uint]⟩ [.uint id,.string (some iface),.uint v]
    catalog := (← (catalog.receive f).toOption).state
  let sync ← packet e ⟨3,0,[.uint]⟩ [.uint 101]
  let ⟨c,.ready,_⟩ ← (catalog.receive sync).toOption | none
  let (c,w,_) ← (c.openWindow "Demo" "demo").toOption
  return (c,w)

private def configure (c : Client.State lim) : Option (Client.State lim) := do
  let f ← packet c.registry.endian ⟨7,0,[.uint]⟩ [.uint 22]
  let ⟨t,.configured _,#[_]⟩ ← (c.receive f).toOption | none
  return t

private def pool (r : Registry.State lim) (w h : Nat) :
    Option (Registry.State lim × Shm.Pool lim) := do
  let (r,b,_) ← (Shm.bindShm r).toOption
  let format ← packet r.endian ⟨b.shm.id,0,[.uint]⟩ [.uint 0]
  let b ← (b.format r format).toOption
  let (r,p,_) ← (b.create r w h).toOption
  return (r,p)

private def fallback : Option Unit := do
  for (v,f) in [(false,false),(true,false),(false,true)] do
    let (c,w) ← connect .little 4 v f
    let (r,s,#[]) ← (start c.registry w.surface).toOption | none
    let size ← (s.measure 3 1).toOption
    guard (s.extensions.isNone && size.scale == Scale.one && size.width == 3 && size.height == 1)
    let (r,p) ← pool r 3 1
    let image ← (Surface.new lim 3 1).toOption
    let c := {c with registry := r}
    guard (!(s.submit c p 3 1 image).isOk)
    let pub ← (s.submit (← configure c) p 3 1 image).toOption
    let #[_,_,frame,commit] := pub.requests | none
    guard (decoded .little frame ⟨6,3,[.newId]⟩ [.newId 13] &&
      decoded .little commit ⟨6,6,[]⟩ [] && !(s.measure 0 1).isOk &&
      !(s.measure (lim.side + 1) 1).isOk && !(s.measure 16384 16384).isOk)

private def scaling : Option Unit := do
  let (c,w) ← connect .little 4 true true
  let (r,s,_) ← (start c.registry w.surface).toOption
  let preference := fun n => packet .little ⟨12,0,[.uint]⟩ [.uint n]
  guard (!(s.receive r (← preference 0)).isOk && !(s.receive r ⟨12,0,{}⟩).isOk &&
    !(s.receive r ⟨11,0,⟨#[120,0,0,0]⟩⟩).isOk)
  for (n,w,h) in [(1,1,1),(0xffffffff,2,2),(240,16384,1),(240,8192,8192)] do
    let (_,t,.preferred _) ← (s.receive r (← preference n)).toOption | none
    let size ← (t.measure w h).toOption
    guard (size.scale == Scale.one && size.width == w && size.height == h)
  let (_,t,_) ← (s.receive r (← preference 150)).toOption
  let size ← (t.measure 2 3).toOption
  guard (size.scale.factor == 5/4 && size.width == 3 && size.height == 4)

private def transcript (e : Endian) (version : UInt32) : Option Unit := do
  let (c,w) ← connect e version true true
  let (r,s,#[v,f,a,b,x,y]) ← (start c.registry w.surface).toOption | none
  let bindSchema : Schema := ⟨2,0,[.uint,.dynamicId]⟩
  guard (decoded e v bindSchema [.uint 24,.dynamicId "wp_viewporter" 1 9] &&
    decoded e f bindSchema [.uint 25,.dynamicId "wp_fractional_scale_manager_v1" 1 10] &&
    decoded e a ⟨9,1,[.newId,.object false]⟩ [.newId 11,.object 6] &&
    decoded e b ⟨10,1,[.newId,.object false]⟩ [.newId 12,.object 6] &&
    decoded e x ⟨9,0,[]⟩ [] && decoded e y ⟨10,0,[]⟩ [])
  let c := {c with registry := r}
  let preference := fun n => packet e ⟨12,0,[.uint]⟩ [.uint n]
  let event ← preference 180
  let ⟨_,.external _,_⟩ ← (c.receive event).toOption | none
  let (r,s,.preferred 180) ← (s.receive r event).toOption | none
  let size ← (s.measure 3 1).toOption
  guard (size.scale.factor == 3/2 && size.width == 5 && size.height == 2)
  let (r,p) ← pool r size.width size.height
  let c ← configure {c with registry := r}
  let image ← (Surface.new lim 5 2).toOption
  guard (!(s.submit c p 4 1 image).isOk)
  let pub ← (s.submit c p 3 1 image).toOption
  let #[dest,attach,damage,frame,commit] := pub.requests | none
  let damageOK := if version ≥ 4 then
      decoded e damage ⟨6,9,[.int,.int,.int,.int]⟩ [.int 0,.int 0,.int 5,.int 2]
    else decoded e damage ⟨6,2,[.int,.int,.int,.int]⟩ [.int 0,.int 0,.int 3,.int 1]
  guard (decoded e dest ⟨11,2,[.int,.int]⟩ [.int 3,.int 1] && damageOK &&
    decoded e attach ⟨6,1,[.object true,.int,.int]⟩ [.object 15,.int 0,.int 0] &&
    decoded e frame ⟨6,3,[.newId]⟩ [.newId 17] && decoded e commit ⟨6,6,[]⟩ [] &&
    pub.upload.bytes.size == 40)
  let old ← pub.state.pending
  let (r,t,_) ← (pub.state.receive pub.registry (← preference 181)).toOption
  let c := {c with registry := r}
  let p ← (pub.pool.release r ⟨15,0,{}⟩).toOption
  guard (t.pending == some old && !(t.submit c p 3 1 image).isOk &&
    !(t.receive r ⟨17,0,{}⟩).isOk && !(t.receive r ⟨17,1,⟨#[0,0,0,0]⟩⟩).isOk)
  let done ← packet e ⟨17,0,[.uint]⟩ [.uint 0xffffffff]
  let (r,u,.ready 0xffffffff) ← (t.receive r done).toOption | none
  guard (u.pending.isNone && u.preferred == 181 && (r.resolve old).isNone &&
    !(u.receive r done).isOk)
  let c := {c with registry := r}
  let ⟨_,.none,_⟩ ← (c.receive done).toOption | none
  let deleted ← packet e ⟨1,1,[.uint]⟩ [.uint 17]
  let c := (← (c.receive deleted).toOption).state
  let next ← (u.submit c p 3 1 image).toOption
  let fresh ← next.state.pending
  guard (fresh.id == old.id && fresh != old && !(t.receive next.registry done).isOk)
  let (r,#[d1,d2]) ← (next.state.finish next.registry).toOption | none
  guard (decoded e d1 ⟨12,0,[]⟩ [] && decoded e d2 ⟨11,0,[]⟩ [] &&
    (r.resolve fresh).isNone && !(next.state.receive r done).isOk)
  let c := {c with registry := r}
  let (c,_) ← (c.closeWindow w.surface).toOption
  let ⟨_,.none,_⟩ ← (c.receive done).toOption | none
  let ⟨_,.none,_⟩ ← (c.receive event).toOption | none
  guard ((c.receive deleted).isOk && !(start c.registry w.surface).isOk)

/-- Exercise negotiation, scale changes and callback lifetimes on wire frames. -/
def suite : Suite where
  name := "wayland.presentation"
  run := do
    let a ← expect "core fallback and configure gate" fallback.isSome
    let b ← expect "half-up rounding and bounded preferences" scaling.isSome
    let c ← expect "frame pacing, ID reuse and late done" (transcript .little 4).isSome
    let d ← expect "legacy logical damage and big-endian wire" (transcript .big 3).isSome
    return a+b+c+d

end Tests.Wayland.Presentation
