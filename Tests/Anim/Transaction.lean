import LeanGtk.Tree.Transaction
import Tests.Kit.Suite

/-! # Target comparisons across committed trees (Plan.md §4.8 A-6, §5.6) -/

namespace Tests.Anim.Transaction
open LeanGtk LeanGtk.Transactions

private abbrev Tree := LaidOut Nat .default
private abbrev Session := Lifecycle.Session Nat

private def place (r : Retained Nat) (x : Len) (env : Env) (style : TreeStyle) : Tree :=
  { source := r, env, style := style.enter r.props, origin := ⟨x,0⟩
    box := {size := ⟨12,16⟩}, textOrigin := ⟨x+1,2⟩, clip := none
    paragraph := none, children := #[] }

private def scene (n : Node Nat) (x : Len := 0) (env : Env := {}) : Tree :=
  let root := place (build n) x env {}
  let children := root.source.children.mapIdx fun i r =>
    place r (x + Len.ofPx (12 * i)) env root.style
  { root with children }

private def commit (t : Tree) (prior : Session := Lifecycle.empty) : Session :=
  (Lifecycle.step prior (some t.source)).1

private def pair (a b : Tree) (explicit : Option Animation := none) : Result (List Match) := do
  let prior := commit a
  return compute (← snapshot prior a) (← snapshot (commit b prior) b) explicit

private def text (key : Nat) : Node Nat := Node.keyed {kind := .text} key

private def explicit : Bool := Id.run do
  let n := Node.group #[text 1,text 2]
  let m := Node.group #[text 2,text 1]
  let .ok [(_,root),(i,a),(j,b)] := pair (scene n) (scene m) (some .spring) | return false
  let .ok [_,(_,noRequest),_] := pair (scene n) (scene m) | return false
  let events : List (Nat × Option Animation) := [(1,some .easeIn),(2,some .spring),(3,none)]
  return i != j && root.channels.isEmpty && a.channels == [.frame,.textOrigin] &&
    b.channels == [.frame,.textOrigin] && a.before.frame.x0 == 12 && a.after.frame.x0 == 0 &&
    a.animation .frame == some .spring && !root.changed .frame &&
    noRequest.changed .frame && noRequest.channels.isEmpty &&
    Anim.Transaction.latest events == some .spring

private def nested (value : Int) : Node Nat :=
  let inner := { text 1 with props.animations :=
    #[⟨.easeOut,.int value⟩,⟨.easeInOut,.int value⟩] }
  let outer := { text 2 with props.animations := #[⟨.spring,.int 1⟩] }
  { Node.group #[inner,outer] with props.animations := #[⟨.easeIn,.int value⟩] }

private def scopes : Bool := Id.run do
  let a := scene (nested 0)
  let b := scene (nested 1) 5
  let .ok [(_,root),(_,inner),(_,outer)] := pair a b (some .spring) | return false
  let .ok [_,(_,inherited),(_,sibling)] := pair a b | return false
  let changed := { nested 0 with props.animations := #[⟨.linear,.int 0⟩] }
  let .ok list := pair a (scene changed 5) | return false
  return root.animation .frame == some .easeIn && inner.animation .textOrigin == some .easeOut &&
    outer.animation .frame == some .easeIn && inherited.animation .frame == some .easeOut &&
    sibling.animation .frame == some .easeIn && list.all (fun p => p.2.channels.isEmpty)

private def colors : Bool := Id.run do
  let n := { text 1 with props.backgroundToken := some .surface }
  let env := (Env.set {} .reduceMotion true).set .colorScheme .dark
  let m := { n with props.opacity := 80 }
  let .ok [(_,t)] := pair (scene n) (scene m 0 env) (some .easeInOut) | return false
  let equivalent := { text 1 with props.background := some ((Theme.select false false).color .surface) }
  let .ok [(_,same)] := pair (scene n) (scene equivalent) (some .spring) | return false
  return t.channels == [.opacity,.foreground,.background] &&
    t.animation .opacity == some .immediate && t.animation .background == some .immediate &&
    same.channels.isEmpty

private def stale : Bool := Id.run do
  let n := Node.group #[text 1]
  let a := scene n
  let s := commit a
  let .ok old := snapshot s a | return false
  let .ok reborn := snapshot (commit a (Lifecycle.step s none).1) a | return false
  let changedParent := scene { n with stateTag := some "replacement" } 9
  let .ok replacement := pair a changedParent (some .spring) | return false
  let some child := a.children[0]? | return false
  let .error _ := snapshot s {a with children := #[child,child]} | return false
  let .error _ := snapshot Lifecycle.empty a | return false
  return (compute old reborn (some .spring)).isEmpty && replacement.isEmpty

/-- Keyed reordering, scope precedence, colors and invalid lifetime crossings. -/
def suite : Suite where
  name := "anim.transaction"
  run := do
    let a ← expect "explicit requests and unchanged targets" explicit
    let b ← expect "nearest changed key, inherited parent motion" scopes
    let c ← expect "theme resolution, byte opacity, reduce motion" colors
    let d ← expect "stale or ambiguous ownership" stale
    return a+b+c+d

end Tests.Anim.Transaction
