import LeanGtk.Backend.X11.Ids
import Tests.Kit.Suite

/-! # X11 lifetime and quarantine tests (Plan.md §4.10 B-4/B-5) -/

namespace Tests.X11.Ids

open LeanGtk LeanGtk.X11.Ids

private def sparse : Bool := Id.run do
  let .ok g := grant 0 0xa | return false
  let start : State .default := {grant := g}
  let .ok (a,w) := start.create 65534 .window | return false
  let .ok (b,p) := a.create 65535 .pixmap [w] | return false
  let .ok (c,gc) := b.create 65536 .gc [p] | return false
  let .ok d := c.use 65537 [w,p,gc] | return false
  let .error _ := d.create 65538 .window | return false
  let .ok e := d.destroy 65538 w | return false
  let early := e.acknowledge 65537
  let .error _ := early.create 65539 .window | return false
  let .error _ := early.use 65539 [w] | return false
  let ack := (early.acknowledge 65538).acknowledge 1
  let .ok (f,w2) := ack.create 65539 .window | return false
  let .error _ := f.use 65540 [w] | return false
  let .error _ := f.destroy 65540 w | return false
  let .error _ := f.use 65540 [{w2 with kind := .pixmap}] | return false
  let .error _ := f.use 65539 [w2] | return false
  let .ok _ := f.use 65540 [w2,p,gc] | return false
  return [w.id,p.id,gc.id] == [2,8,10] && w.id == w2.id && ack.acknowledged == 65538 &&
    e.window? w.id 65538 == none && f.window? w.id 65538 == none &&
    f.window? w.id 65539 == some w2 && f.window? p.id 65539 == none

private def subtree : Bool := Id.run do
  let .ok g := grant 0x200000 0x1fffff | return false
  let s : State .default := {grant := g}
  let .ok (a,w) := s.create 1 .window | return false
  let .ok (b,child) := a.create 2 .window [] (some w) | return false
  let .ok (c,leaf) := b.create 3 .window [] (some child) | return false
  let .ok (d,p) := c.create 4 .pixmap [child] | return false
  let .error _ := d.create 5 .window [] (some p) | return false
  let .ok e := d.destroy 5 child | return false
  let .error _ := e.create 6 .window [] (some leaf) | return false
  let .ok f := e.destroy 6 w | return false
  let early := f.acknowledge 5
  let free := early.acknowledge 6
  return w.id == 0x200000 && !e.live child && !e.live leaf && e.live p && e.live w &&
    f.rows.length == 4 && early.rows.length == 2 && free.rows.length == 1 && free.live p

private def limits : Bool := Id.run do
  let .error _ := grant 1 1 | return false
  let .error _ := grant 0 0 | return false
  let .error _ := grant 0 0x80000000 | return false
  let s : State {Limits.default with eventQueue := 1} := {grant := ⟨0x100,7⟩}
  let .ok (a,w) := s.create 1 .window | return false
  let .ok b := a.destroy 2 w | return false
  let .error (.limitExceeded .eventQueue 2 1) := b.create 3 .pixmap | return false
  let .ok (c,p) := (b.acknowledge 2).create 3 .pixmap | return false
  return c.live p && !c.live w

private def sharedGrant : Bool := Id.run do
  let s : State .default := {grant := ⟨0x400000,0x1fffff⟩}
  let .ok (a,w) := s.create 1 .window | return false
  let .ok (b,font) := a.create 2 .font | return false
  let .ok (c,cursor) := b.create 3 .cursor [font] | return false
  let .ok (d,cmap) := c.create 4 .colormap [w] | return false
  let .error _ := d.create 5 .cursor [] (some w) | return false
  let .ok e := d.destroy 5 w | return false
  let .ok f := e.destroy 6 font | return false
  let .ok g := f.use 7 [cursor,cmap] | return false
  return g.live cursor && g.live cmap && !g.live font && !g.live w

/-- Check sparse grant exhaustion, generation changes and cascading retirement. -/
def suite : Suite where
  name := "x11.ids"
  run := do
    let a ← expect "sparse mask, wrap, outstanding destroy, stale event and handle" sparse
    let b ← expect "descendants and independent pixmap" subtree
    let c ← expect "invalid grants and quarantine capacity" limits
    let d ← expect "font, cursor and colormap share the grant without ancestry" sharedGrant
    return a+b+c+d

end Tests.X11.Ids
