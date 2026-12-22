import LeanGtk.Event.DragDrop
import Tests.Kit.Suite

/-! # Press-to-release transfer tests (Plan.md §4.11 C-4) -/

namespace Tests.Event.DragDrop
open LeanGtk LeanGtk.DragDrop

private def lim := { Limits.default with clipboard := 4 }
private abbrev Ctx := Grab.Context Nat lim
private abbrev Tree := LaidOut Nat lim

private def placed (r : Retained Nat) (x : Len) : Tree :=
  { source := r, env := {}, style := {}, origin := ⟨x,0⟩, box := {size := ⟨10,10⟩}
    paragraph := none, textOrigin := ⟨x,0⟩, clip := none, children := #[] }

private def window (prior : Lifecycle.Session Nat := Lifecycle.empty) : Ctx :=
  let src : Node Nat := { kind := .button, handlers.onTap := some 1 }
  let dst : Node Nat := { kind := .custom "drop" }
  let top : Node Nat := { kind := .custom "overlay" }
  let root := build (Node.group #[src,dst,top])
  let children := root.children.mapIdx fun i r =>
    placed r (if i == 0 then 0 else if i == 1 then 10 else 20)
  { session := (Lifecycle.step prior (some root)).1
    root := { placed root 0 with children, box.size := ⟨30,10⟩ } }

private def pointer (action : PointerAction) (p : Point := ⟨12,5⟩) : RawEvent :=
  .pointer { action, position := p }

private def beginPress (c : Ctx) (button : UInt8 := 1) :=
  Grab.raw c {} none 1 (pointer (.down button) ⟨2,5⟩)

private def accepts (o : Lifecycle.Owner) : Accept := fun x format => x == o && format == .text

private def delivery : Bool := Id.run do
  let c := window
  let (v,b) := beginPress c
  let g := b.state
  let some o := front c ⟨12,5⟩ | return false
  let .ok s := start c g none "éé" | return false
  let [e] := (Validator.step lim v (pointer (.up 1))).events | return false
  let (next,some d) := step c (accepts o) g s e | return false
  return d.payload.text == "éé" && d.position == ⟨12,5⟩ && d.target == o &&
    d.source != d.target && next.isNone && (step c (accepts o) g next e).2.isNone &&
    targetAt c (accepts o) .files d.position == none &&
    targetAt c (fun x f => x == o && f == .files) .files d.position == some o

private def cancelCases : Bool := Id.run do
  let c := window
  let (v,b) := beginPress c
  let g := b.state
  let some o := front c ⟨12,5⟩ | return false
  let .ok s := start c g none "abc" | return false
  let v := (Validator.step lim v (pointer .move)).state
  let synthetic :: _ := (Validator.step lim v (.window (.focus false))).events | return false
  let reject := fun (_ : Lifecycle.Owner) (_ : Format) => false
  let up : Event := ⟨pointer (.up 1), false⟩
  let escape : Event := ⟨.key { physical := 9, logical := .escape, down := true }, false⟩
  return synthetic.synthetic && (step c (accepts o) g s ⟨pointer (.up 2),false⟩ == (s,none)) &&
    step c reject g s up == (none,none) &&
    [synthetic,escape,⟨pointer .leave,false⟩,⟨pointer (.up 1) ⟨32,5⟩,false⟩,
      ⟨.window .unmapped,false⟩].all (fun e => step c (accepts o) g s e == (none,none))

private def presentation : Bool := Id.run do
  let c := window
  let g := (beginPress c).2.state
  let some o := front c ⟨12,5⟩ | return false
  let .ok s := start c g none "a" | return false
  let some src := c.root.children[0]? | return false
  let some dst := c.root.children[1]? | return false
  let some top := c.root.children[2]? | return false
  let overlay := { top with origin := ⟨10,0⟩, style.disabled := true }
  let replaced := window (Lifecycle.step c.session none).1
  let moved := { dst with origin := ⟨15,0⟩ }
  let scene := fun (children : Array Tree) => { c with root.children := children }
  let up : Event := ⟨pointer (.up 1),false⟩
  return (repair replaced g s).isNone && (repair c none s).isNone &&
    [scene #[src,dst,overlay], scene #[src,moved,top], scene #[src,{dst with style.disabled := true}],
      { c with root.clip := some ⟨0,0,10,10⟩ }, replaced].all
        (fun ctx => step ctx (accepts o) g s up == (none,none))

private def invalid : Bool := Id.run do
  let c := window
  let g := (beginPress c).2.state
  let .ok s := start c g none "x" | return false
  let .error (.limitExceeded .clipboard 5 4) := start c g none "ééx" | return false
  let .error _ := start c none none "a" | return false
  let .error _ := start c (beginPress c 2).2.state none "a" | return false
  let .error _ := start c g s "a" | return false
  let .error _ := Payload.decode lim ⟨#[0xc0,0xaf]⟩ | return false
  let .error _ := Payload.decode lim ⟨#[65,0]⟩ | return false
  let .ok p := Payload.decode lim "éé".toUTF8 | return false
  return p.text == "éé"

/-- Real grabs, validator repairs, current owner checks and payload limits. -/
def suite : Suite where
  name := "event.dragDrop"
  run := do
    let a ← expect "accepted primary release once, format isolation" delivery
    let b ← expect "synthetic and cancelled releases, chords and refusal" cancelCases
    let c ← expect "re-hit current scene, cancel stale source" presentation
    let d ← expect "invalid starts, byte limits and UTF-8" invalid
    return a+b+c+d

end Tests.Event.DragDrop
