import LeanGtk.Layout.Fast.Scratch
import LeanGtk.Layout.Frame
import LeanGtk.Layout.Grid
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Layout in reused storage (Plan.md §4.12 P-1, §8.4 "memory", §9)

Carry one dirty pool through random trees and proposals and compare each pass
with the reference driver. Then observe the native arrays: the same addresses
must come back, unshared, after passes that filled them again.
-/

namespace Tests.Layout.Scratch
open LeanGtk LeanGtk.LayoutScratch Tests.Kit

/-- Structural equality of boxes. Running out of fuel counts as a difference. -/
private def same : Nat → Box → Box → Bool
  | 0, _, _ => false
  | fuel+1, a, b =>
    a.size == b.size && a.baseline == b.baseline && a.overflow == b.overflow &&
      a.clip == b.clip && a.scrollPosition == b.scrollPosition &&
      a.children.size == b.children.size &&
      (a.children.zip b.children).all fun (p,q) => p.origin == q.origin && same fuel p.box q.box

private def samePass (a b : LayoutPass) : Bool :=
  same 64 a.box b.box && a.calls == b.calls && a.intrinsicQueries == b.intrinsicQueries &&
    a.diagnostics == b.diagnostics

/-! ## Generators -/

private def len (n : Nat) : Gen Len := do return ⟨← Gen.nat n⟩

private def leaf : Gen LayoutNode := do
  let lo : Size := ⟨← len 200,← len 200⟩
  let base ← if ← Gen.bool then do pure (some (← len 300)) else pure none
  let natural : Size := ⟨lo.w + (← len 900),lo.h + (← len 900)⟩
  let flex ← Gen.nat 3
  let priority ← Gen.int 2
  return .leaf {minimum := lo,natural,flex,priority} base

private def grid (a : LayoutNode) : Gen LayoutNode := do
  let .ok g := Grid.checked #[.auto,.fixed (← len 500),.fraction 2] #[.auto,.fraction 1]
    #[⟨0,0,1,2⟩,⟨1,0,2,1⟩,⟨1,1,1,1⟩] (← len 90) (← len 90) | return a
  match g.node [a,← leaf,← leaf] with
  | .ok n => return n
  | .error _ => return a

private def tree : Nat → Gen LayoutNode
  | 0 => leaf
  | depth+1 => do
    let wide := (← Gen.nat 9) == 0
    let count ← Gen.nat (if wide then 40 else 4)
    let mut kids : List LayoutNode := []
    for _ in [0:count] do
      kids := (← if wide then leaf else tree depth) :: kids
    match ← Gen.nat 5 with
    | 0 => return .hstack kids (← len 60) .baseline
    | 1 => return .vstack kids (← len 60)
    | 2 => return .zstack kids
    | 3 => return (← tree depth).offset ⟨← len 90,← len 90⟩
    | 4 => grid (← tree depth)
    | _ => leaf

private def proposal : Gen Constraints := do
  let s : Size := ⟨← len 5000,← len 5000⟩
  match ← Gen.nat 3 with
  | 0 => return .unbounded
  | 1 => return .tight s
  | _ => return .loose s

private def environment : Gen LayoutEnv := do return {rtl := ← Gen.bool}

/-! ## Dirty storage -/

/-- Add an idle buffer that still holds elements, if the limit allows it. -/
private def soil {α : Type} {lim : Limits} (p : Pool α lim) (xs : Array α) : Pool α lim :=
  if h : 0 < xs.size ∧ p.held + xs.size ≤ lim.nodes then
    ⟨⟨xs,xs.size,Nat.le_refl _,h.1⟩ :: p.buffers,p.held + xs.size,
      by simp [p.held_eq,Nat.add_comm],h.2⟩
  else p

private def junk : Gen (Array Box) := do
  let n ← Gen.nat 50
  return (Array.range n).map fun i : Nat => {size := ⟨⟨(i : Int)⟩,⟨7⟩⟩, overflow := i % 2 == 0}

private def dirtyCount {α : Type} {lim : Limits} (p : Pool α lim) : Nat :=
  (p.buffers.filter fun b => !b.items.isEmpty).length

private def within {α : Type} {lim : Limits} (p : Pool α lim) : Bool :=
  p.held == (p.buffers.map Buffer.peak).sum && p.held ≤ lim.nodes

/-- Limits that force release, partial retention, or ample retention. -/
private def limits (n : Nat) : Limits := {Limits.default with nodes := n}

private def trees (nodes : Nat) (seed : UInt64) : Bool :=
  Gen.sample (α := Bool) (seed := seed.toNat) do
    let mut pool : Pool Box (limits nodes) := {}
    let mut jobs : List Job := []
    for _ in [0:8] do
      pool := soil (soil pool (← junk)) (← junk)
      let j : Job := ⟨← tree 4,← environment,← proposal⟩
      jobs := j :: jobs
      let (pass,next) := layoutPass pool j.node j.env j.constraints
      if !samePass pass j.reference || !within next then return false
      pool := next
    let (all,last) := layoutAll pool jobs
    return all.length == jobs.length && within last &&
      (all.zip jobs).all fun (pass,j) => samePass pass j.reference

private def sessions (nodes : Nat) (seed : UInt64) : Bool :=
  Gen.sample (α := Bool) (seed := seed.toNat) do
    let env ← environment
    let node := LayoutNode.hstack ((← Gen.listOf 12 (tree 2)) ++ [← leaf]) (← len 40)
    let start := LayoutSession.Core.start node env 2
    let stale := (LayoutSession.Core.start (.vstack [← leaf,← tree 1]) env 2).children.toArray
    let mut core := start
    let mut fast := start
    let mut s : Scratch env 2 (limits nodes) := {}
    let choices := #[← proposal,← proposal,← proposal]
    for _ in [0:10] do
      s := ⟨soil s.boxes (← junk),soil s.children stale⟩
      let c := choices[← Gen.nat 2]?.getD .unbounded
      let (next,pass,hits) := core.resize c
      let ((fastNext,out),scratch) := resize s fast c
      if !samePass pass out.1 || hits != out.2 ||
          next.children.map (·.cache.entries.map (·.constraints)) !=
            fastNext.children.map (·.cache.entries.map (·.constraints)) ||
          !within scratch.boxes || !within scratch.children then return false
      core := next
      fast := fastNext
      s := scratch
    return true

private def released : Bool := Id.run do
  let row (n : Nat) := LayoutNode.hstack (List.replicate n (.leaf {natural := ⟨3,2⟩})) 1
  let run (p : Pool Box (limits 10)) (n : Nat) := (layoutPass p (row n) {} .unbounded).2
  let small := run {} 10
  let large := run small 11
  return small.held == 10 && small.buffers.length == 1 && dirtyCount small == 0 &&
    large.buffers.isEmpty && large.held == 0 && (run large 4).held == 4 && (run {} 0).held == 0

/-! ## Native storage -/

private unsafe def inspectImpl {α : Type} (xs : @& Array α) : Nat × Bool :=
  ((ptrAddrUnsafe xs).toNat,isExclusiveUnsafe xs)

/-- Address of an array and whether it has a single owner. Tests only. -/
@[implemented_by inspectImpl, noinline]
private opaque inspect {α : Type} (xs : @& Array α) : Nat × Bool

/-- Borrow the first `k` buffers, inspect each as its only holder, and return them
in order. Reading them inside the pool would itself add an owner. -/
@[noinline] private def surveyFirst {α : Type} {lim : Limits} :
    Nat → Pool α lim → List (Nat × Bool) × Pool α lim
  | 0, p => ([],p)
  | k+1, p =>
    let ⟨xs,peak,p⟩ := p.take
    let seen := inspect xs
    let (rest,p) := surveyFirst k p
    (seen :: rest,p.give xs peak)

private def survey {α : Type} {lim : Limits} (p : Pool α lim) : List (Nat × Bool) × Pool α lim :=
  surveyFirst p.buffers.length p

private def exclusive (xs : List (Nat × Bool)) : Bool := !xs.isEmpty && xs.all (·.2)

/-- `n` children, each a stack of `n` leaves. Both depths borrow a buffer. -/
@[noinline] private def nested (n : Nat) : LayoutNode :=
  .vstack ((List.range n).map fun i : Nat =>
    .hstack ((List.range n).map fun k : Nat => .leaf {natural := ⟨⟨((i+k : Nat) : Int)⟩,2⟩}) 1) 1

@[noinline] private def width (n i : Nat) : Constraints := .loose ⟨⟨n*(i+1)⟩,⟨100000⟩⟩

private def driverStorage (n : Nat) : Bool := Id.run do
  let node := nested n
  let (first,p) := layoutPass ({} : Pool Box .default) node {} (width n 0)
  let (before,p) := survey p
  let mut pool := p
  let mut kept := [first]
  for i in [1:6] do
    let (pass,next) := layoutPass pool node {} (width n i)
    kept := pass :: kept
    pool := next
  let (after,_) := survey pool
  return before.length == 2 && exclusive before && after == before && kept.length == 6 &&
    samePass first (LeanGtk.layoutPass node {} (width n 0))

private def sessionStorage (n : Nat) : Bool := Id.run do
  let start := LayoutSession.Core.start (nested n) {} 2
  let ((core,_),⟨boxPool,childPool⟩) := resize ({} : Scratch {} 2 .default) start (width n 0)
  let (boxes,boxPool) := survey boxPool
  let (children,childPool) := survey childPool
  let mut state := (core,(⟨boxPool,childPool⟩ : Scratch {} 2 .default))
  for i in [1:6] do
    let (core,s) := state
    let ((core,_),s) := resize s core (width n i)
    state := (core,s)
  let (_,⟨boxPool,childPool⟩) := state
  return boxes.length == 2 && exclusive boxes && exclusive children && children.length == 1 &&
    (survey boxPool).1 == boxes && (survey childPool).1 == children

/-- A retained alias must be reported as shared and must force a copy. -/
private def control (n : Nat) : Bool := Id.run do
  let (_,p) := layoutPass ({} : Pool Box .default) (nested n) {} (width n 0)
  let some alias := p.buffers.head? | return false
  let (before,p) := survey p
  let (_,next) := layoutPass p (nested n) {} (width n 1)
  let (after,_) := survey next
  return before.map (·.2) == [false,true] && exclusive after &&
    after.map (·.1) != before.map (·.1) && alias.items.isEmpty

/-- Dirty differential sequences, the release rule and native reuse. -/
def suite : Suite where
  name := "layout.scratch"
  run := do
    let mut fails := 0
    for nodes in [0,20,Limits.default.nodes] do
      fails := fails + (← checkWith s!"dirty pool through random trees, {nodes} slots"
        Gen.uint64 (fun _ => []) (trees nodes) 150)
      fails := fails + (← checkWith s!"dirty scratch through random resizes, {nodes} slots"
        Gen.uint64 (fun _ => []) (sessions nodes) 100)
    fails := fails + (← expect "release above the slot budget and clear on return" released)
    let n := 40 + (← envSeed) % 8
    fails := fails + (← expect "driver keeps its two buffers in place" (driverStorage n))
    fails := fails + (← expect "boundary pass keeps box and child buffers in place" (sessionStorage n))
    fails := fails + (← expect "a retained alias is detected and copied" (control n))
    return fails

end Tests.Layout.Scratch
