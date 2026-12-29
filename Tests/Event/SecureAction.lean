import LeanGtk.Event.SecureAction
import Tests.Kit.Suite

/-! # Secure press traces on changing geometry (Plan.md §4.6 H-8) -/

namespace Tests.Event.SecureAction

open LeanGtk LeanGtk.SecureAction

private def lim := { Limits.default with secureDelay := 50 }
private abbrev Ctx := Grab.Context Nat lim
private abbrev Tree := LaidOut Nat lim

private def placed (r : Retained Nat) (x : Len) : Tree :=
  { source := r, env := {}, style := {}, origin := ⟨x,0⟩, box := {size := ⟨10,10⟩}
    paragraph := none, textOrigin := ⟨x,0⟩, clip := none, children := #[] }

private def window (prior : Lifecycle.Session Nat := Lifecycle.empty) : Ctx :=
  let button : Node Nat := { kind := .button, handlers.onTap := some 1 }
  let cover : Node Nat := { kind := .custom "cover" }
  let root := build (Node.group #[button,cover])
  let children := root.children.mapIdx fun i r => placed r (if i == 0 then 0 else 10)
  { session := (Lifecycle.step prior (some root)).1
    root := { placed root 0 with children, box.size := ⟨20,10⟩ } }

private def p : Point := ⟨2,5⟩

private def allowed (s : State) (c : Ctx) (now : Nat) (pos : Point := p) : Bool :=
  match hitTest c.root pos with
  | none => false
  | some target => permit s c now target pos

private def blocked (c other : Ctx) : Bool :=
  let s := run [⟨c,0,some p⟩,⟨other,55,some p⟩,⟨c,60,some p⟩]
  !allowed s c 109 && allowed s c 110 && !allowed (observe {} c 0 (some p)) other 70

private def boundary : Bool :=
  let c := window
  let s := run [⟨c,10,some p⟩,⟨c,35,some ⟨4,5⟩⟩]
  let restart := run [⟨c,0,some p⟩,⟨c,51,none⟩,⟨c,60,some p⟩]
  let backwards := observe s c 30 (some p)
  !allowed {} c 500 && !allowed s c 59 && allowed s c 60 &&
    !allowed s c 60 ⟨10,5⟩ && !allowed restart c 100 && allowed restart c 110 &&
    !allowed backwards c 79 && allowed backwards c 80 && !allowed s c 25

private def geometry : Bool := Id.run do
  let c := window
  let some a := c.root.children[0]? | return false
  let some b := c.root.children[1]? | return false
  let overlay := { b with origin := ⟨1,0⟩ }
  let scene := fun (children : Array Tree) => { c with root.children := children }
  let covered := scene #[a,overlay]
  let some t := hitTest covered.root p | return false
  if t.id != a.id then return false
  let duplicate := { a with origin := ⟨30,0⟩ }
  let hiddenCover := { overlay with source.props.opacity := 0 }
  if !allowed (observe {} c 0 (some p)) (scene #[a,hiddenCover]) 50 then return false
  return [covered, scene #[a,{ overlay with style.disabled := true }], scene #[a,duplicate],
      scene #[{ a with origin := ⟨3,0⟩ },b], scene #[{ a with source.props.hidden := true },b],
      scene #[{ a with source.props.disabled := true },b], { c with root.style.disabled := true },
      { c with root.source.props.opacity := 0 }, { c with root.clip := some ⟨3,0,8,7⟩ }].all
    (blocked c)

private def replacement : Bool := Id.run do
  let c := window
  let s := observe {} c 0 (some p)
  let live := window c.session
  let replaced := window (Lifecycle.step c.session none).1
  let some old := Grab.pick c p | return false
  let some new := Grab.pick replaced p | return false
  let reset := observe s replaced 100 (some p)
  return old.owner.id == new.owner.id && old.birth != new.birth &&
    allowed s live 100 && !allowed s replaced 100 &&
    !allowed reset replaced 149 && allowed reset replaced 150

/-! ## Acceptance of review/PLAN.md §6 -/

/-- Two buttons under a pointer that never moves. Each sample has the tree of its time. `allowed` is asked
one unit before the threshold and at it. -/
private def stationary : Bool := Id.run do
  let c := window
  let some a := c.root.children[0]? | return false
  let some cover := c.root.children[1]? | return false
  -- The second child is a button of its own here, and stands where the first one was.
  let other : Tree := { cover with source.handlers.onTap := some 2 }
  let front := { c with root.children := #[a,other] }
  let away := { c with root.children := #[{ a with origin := ⟨10,0⟩ },{ other with origin := ⟨0,0⟩ }] }
  let opens (s : State) (x : Ctx) (since : Nat) : Bool := !allowed s x (since+49) && allowed s x (since+50)
  let swapped := run [⟨front,0,some p⟩,⟨away,40,some p⟩]
  let back := observe swapped front 60 (some p)
  -- A layer that comes after the whole rest, also if no sample was made of it.
  let rested := run [⟨front,0,some p⟩]
  let over := { c with root.children := #[a,{ cover with origin := ⟨0,0⟩ }] }
  return opens rested front 0 && opens swapped away 40 && !allowed swapped front 500 && opens back front 60 &&
    allowed rested front 500 && !allowed rested over 500 && !allowed (observe rested over 500 (some p)) over 1000

/-- After a reset only later samples count. The same samples without it are the control. -/
private def restarted : Bool :=
  let c := window
  let seen (time : Nat) : Observation Nat lim := .sample ⟨c,time,some p⟩
  let cut := replay [seen 0,.reset,seen 10]
  let whole := replay [seen 0,seen 10]
  !allowed cut c 59 && allowed cut c 60 && !allowed whole c 49 && allowed whole c 50 &&
    !allowed (replay [seen 0,.reset]) c 500

/-- A press is older than the last sample. The rest would be long enough for it, but it is not after what was
seen. This catches a `permit` that does not compare the two times. -/
private def outOfOrder : Bool :=
  let c := window
  let seen := run [⟨c,10,some p⟩,⟨c,100,some p⟩]
  !allowed seen c 99 && allowed seen c 100 && allowed (run [⟨c,10,some p⟩]) c 99

/-- Check the press deadline, changes without motion, and reused addresses. -/
def suite : Suite where
  name := "event.secureAction"
  run := do
    let a ← expect "dwell boundary, loss and clock regression" boundary
    let b ← expect "occlusion, clips, disabled ancestors and ambiguous identity" geometry
    let c ← expect "no dwell transfer across owner replacement" replacement
    let d ← expect "another button and a later layer under a resting pointer" stationary
    let e ← expect "a reset starts the rest again" restarted
    let f ← expect "a press that is older than the last sample" outOfOrder
    return a + b + c + d + e + f

end Tests.Event.SecureAction
