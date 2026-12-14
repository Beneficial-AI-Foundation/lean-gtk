import LeanGtk.View.Animation
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import LeanGtk.Tree.Keyed
import Tests.Kit.Suite

/-! # Explicit actions and implicit scopes (Plan.md §4.8 A-6, §5.2, §5.6) -/

namespace Tests.View.Animation

open LeanGtk

private inductive Msg where
  | shuffle | reset
  deriving DecidableEq

private structure Counter where
  count : Nat

private def counterView (s : Counter) : View (Update Counter) :=
  (VStack do
    Button "−" (fun s => { s with count := s.count - 1 })
    Button "+" (withAnimation .easeOut (fun s => { s with count := s.count + 1 })))
  |>.padding 20
  |>.animation .spring (value := s.count)

private def counter : Bool := Id.run do
  let root := build (counterView ⟨5⟩).one
  let some minus := root.locate [0,0] | return false
  let some plus := root.locate [0,1] | return false
  let some dec := minus.handlers.onTap | return false
  let some inc := plus.handlers.onTap | return false
  return root.props.animations == #[⟨.spring,.int 5⟩] &&
    minus.props.tapAnimation.isNone && plus.props.tapAnimation == some .easeOut &&
    (dec ⟨5⟩).count == 4 && (inc ⟨5⟩).count == 6

private def shuffle :=
  Button "Shuffle" (withAnimation (.spring (response := 0.35) (damping := 0.8)) Msg.shuffle)

private def mapping : Bool := Id.run do
  let actions : View Msg := Group do
    shuffle
    Button "Same message" .shuffle
    (Text "Reset").onTap (withAnimation .linear .reset)
  let decorated := actions.animation .easeIn (value := true) |>.animation .easeInOut (value := "A")
  let parent := View.map (fun m => if m == .shuffle then 1 else 2) decorated
  let root := build parent.one
  let some a := root.children[0]? | return false
  let some b := root.children[1]? | return false
  let some c := root.children[2]? | return false
  let keys : Array AnimationTrigger := #[⟨.easeIn,.bool true⟩,⟨.easeInOut,.string "A"⟩]
  return a.handlers.onTap == some 1 && b.handlers.onTap == some 1 && c.handlers.onTap == some 2 &&
    a.props.tapAnimation == some .spring && b.props.tapAnimation.isNone &&
    c.props.tapAnimation == some .linear && root.props.animations.isEmpty &&
    root.children.all (fun child => child.props.animations == keys)

private def reconcileKeys : Bool := Id.run do
  let prior : View Msg := Group do
    (shuffle.animation .linear (value := "A")).id "button"
    (Text "Title").id "title"
  let next : View Msg := Group do
    (Text "Title").id "title"
    ((shuffle.onTap .reset).animation .easeIn (value := "B")).id "button"
  let previous := (Keyed.run none prior.one).tree
  let current := (Keyed.run (some previous) next.one).tree
  let some a := previous.children[0]? | return false
  let some b := current.children[1]? | return false
  let some old := a.props.animations[0]? | return false
  let some fresh := b.props.animations[0]? | return false
  return a.id == b.id && a.props.tapAnimation == some .spring &&
    b.handlers.onTap == some .reset && b.props.tapAnimation.isNone &&
    fresh.animation == .easeIn && old.changed fresh && !(old.changed {old with animation := .linear 9})

/-- Ordinary action inference and both animation channels on live declarations. -/
def suite : Suite where
  name := "view.animation"
  run := do
    let a ← expect "implicit counter scope and update lambdas" counter
    let b ← expect "explicit transactions across mapped handlers" mapping
    let c ← expect "keyed reorder and replacement clear stale metadata" reconcileKeys
    return a+b+c

end Tests.View.Animation
