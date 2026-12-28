import LeanGtk.Backend.Mac.Surfaces
import Tests.Kit.Gen
import Tests.Kit.Suite

/-! # Reused layer surfaces against whole frames (Plan.md §4.10 B-8, §8.4 R-4, R-10)

Random histories of frames, sizes, held surfaces and failing calls on a
simulated layer. The fake and the expected pixels use plain byte loops,
independent of the converters, the model and the proofs under test.
-/

namespace Tests.Mac.Surfaces

-- Closed terms are computed when the program starts, also when it only opens a window for `--win-field`.
-- Here they would take seconds.
set_option compiler.extract_closed false
open LeanGtk LeanGtk.Mac.Surfaces Tests.Kit

private def lim := {Limits.default with side := 4096}

private structure Plane where
  w : Nat
  h : Nat
  bgra : Bool
  bytes : ByteArray

/-- Surfaces are numbered for life, so that the layer can outlive a slot. -/
private structure Fake where
  planes : Array Plane := #[]
  slots : List (Option Nat) := [none,none,none]
  layer : Option Nat := none
  held : List Nat := []
  createFails : Bool := false
  writeFails : Bool := false
  assignFails : Bool := false
  written : Nat := 0
  faults : Nat := 0

private abbrev M := StateM Fake

private def Fake.id (f : Fake) (slot : UInt32) : Option Nat := (f.slots[slot.toNat]?).join

private def fault : M UInt32 := do
  modify fun f => {f with faults := f.faults+1}
  return 5

private def ops : Ops M where
  inUse := do
    let f ← get
    let mut mask := 0
    for i in [:3] do
      if ((f.id i.toUInt32).map f.held.contains).getD true then mask := mask + 2^i
    return mask.toUInt32
  create slot w h := do
    let f ← get
    if (f.id slot).isSome || slot ≥ 3 then return ← fault
    if f.createFails then return 12
    set {f with
      planes := f.planes.push ⟨w.toNat,h.toNat,true,⟨Array.replicate (4*w.toNat*h.toNat) 0xa5⟩⟩
      slots := f.slots.set slot.toNat (some f.planes.size)}
    return 0
  write slot row bytes := do
    let f ← get
    let some id := f.id slot | fault
    let some p := f.planes[id]? | fault
    let start := 4*p.w*row.toNat
    if f.layer == some id || f.held.contains id || bytes.isEmpty || bytes.size % (4*p.w) != 0 ||
        start + bytes.size > p.bytes.size then return ← fault
    let mut out := p.bytes
    for i in [:if f.writeFails then bytes.size/2 else bytes.size] do
      out := Buf.wr out (start+i) (Buf.rd bytes i)
    set {f with
      planes := f.planes.setIfInBounds id {p with bytes := out}
      written := f.written + bytes.size}
    return if f.writeFails then 5 else 0
  assign slot := do
    let f ← get
    let some id := f.id slot | fault
    if f.assignFails then return 57
    set {f with layer := some id}
    return 0
  clear := modify fun f => {f with slots := [none,none,none]}

private def image (w h : UInt32) (bytes : ByteArray) : M Unit := modify fun f =>
  {f with planes := f.planes.push ⟨w.toNat,h.toNat,false,bytes⟩,layer := some f.planes.size}

/-- Compare every channel of the visible pixels. -/
private def Fake.shows (f : Fake) (s : Surface) : Bool := Id.run do
  let some p := f.layer.bind (f.planes[·]?) | return false
  if p.w != s.w || p.h != s.h || p.bytes.size != 4*s.w*s.h then return false
  for i in [:s.w*s.h] do
    for c in [:4] do
      let at' := if p.bgra then [2,1,0,3].getD c 0 else c
      if Buf.rd p.bytes (4*i+at') != Buf.rd s.bytes (4*i+c) then return false
  return true

private def paint (s : Surface) (seed x0 y0 x1 y1 : Nat) : Option Surface :=
  Surface.ofBytes? s.w s.h (Id.run do
    let mut b := s.bytes
    for y in [y0:min y1 s.h] do
      for x in [x0:min x1 s.w] do
        for c in [:4] do
          b := Buf.wr b (4*(y*s.w+x)+c) (seed*7919 + x*31 + y*131 + c*57).toUInt8
    return b)

private structure Counts where
  images : Nat := 0
  created : Nat := 0
  reused : Nat := 0
  short : Nat := 0

private abbrev G := StateT Rng Option
private def pick (lo hi : Nat) : G Nat := fun r => some (Gen.natRange lo hi r)

private def history (seed steps : Nat) : Option Counts := do
  let run : G Counts := do
    let mut s ← (Surface.new lim 9 11).toOption
    let mut pool : Pool := {}
    let mut fake : Fake := {}
    let mut n : Counts := {}
    for _ in [:steps] do
      let x ← pick 0 (s.w-1)
      let y ← pick 0 (s.h-1)
      let mut d : IRect := ⟨x,y,x + (← pick 0 6),y + (← pick 0 3)⟩
      if (← pick 0 24) == 0 then
        let next ← (Surface.new lim (← pick 1 12) (← pick 1 14)).toOption
        -- Damage means nothing after a change of size.
        d := if next.w == s.w && next.h == s.h then s.bounds else .empty
        s := next
      else s ← paint s (← pick 0 999) x y d.x1.toNat d.y1.toNat
      -- Hold any surfaces, including those that no slot names any more.
      let mut held := []
      for id in (fake.slots ++ [fake.layer]).filterMap (·) do
        if (← pick 0 2) == 0 then held := id :: held
      let fails := (← pick 0 40)
      let before := fake.written
      let ((next,how),after) := (present lim ops image pool s d).run {fake with
        held,createFails := fails == 0,writeFails := fails == 1,assignFails := fails == 2}
      guard (after.shows s && after.faults == 0 && next.slots.length ≤ 3 &&
        after.written - before ≤ 4*s.w*s.h && next.shown.isSome == (how != .image) &&
        next.slots.all fun m => (m.map List.length).getD 0 ≤ 16)
      let raw := ((after.layer.bind (after.planes[·]?)).map (·.bytes)).getD .empty
      guard (next.decode raw == s.bytes && next.decode (Buf.wr raw 0 (Buf.rd raw 0 + 1)) != s.bytes)
      pool := next
      fake := after
      n := match how with
        | .image => {n with images := n.images+1}
        | .created => {n with created := n.created+1}
        | .reused => {n with
            reused := n.reused+1
            short := n.short + if after.written - before < 4*s.w*s.h then 1 else 0}
    return n
  let (n,_) ← run.run (Rng.ofSeed seed)
  return n

-- Wrong damage must show, or the histories above would prove little.
private def sensitive : Option Unit := do
  let a ← paint (← (Surface.new lim 8 8).toOption) 1 0 0 8 8
  let b ← paint a 2 0 0 8 8
  let ((p,_),f) := (present lim ops image {} a .empty).run {}
  let ((p,_),f) := (present lim ops image p a .empty).run f
  let ((_,how),f) := (present lim ops image p b ⟨0,2,1,3⟩).run f
  guard (how == .reused && !f.shows b)

/-- `rows` against a loop over bytes, for every width from 0 to 70 and some of the rows. The
surface is shared and must not change. -/
private def converted (_ : Unit) : Bool :=
  let image (w : Nat) := (Surface.new lim w 4).toOption.bind (paint · w 0 0 w 4)
  (List.range 71).all fun w => match image w with
    | none => w == 0
    | some s => [(0,4),(1,3),(3,4),(2,2)].all fun (y0,y1) =>
        rows s ⟨0,y0,w,y1⟩ == Fold.range (4*w*y0) (4*w*y1) ByteArray.empty (fun out i =>
          out.push (Buf.rd s.bytes (4*(i/4) + [2,1,0,3].getD (i%4) 0))) &&
        (image w).map (·.bytes) == some s.bytes

/-- Compare partial writes with the whole frame after every present. -/
def suite : Suite where
  name := "mac.surfaces"
  run := do
    let seed := 20261223
    let runs := (List.range 40).map fun i => history (seed+i) 120
    let a ← expect s!"exact layer, no write to a surface in use, seed {seed}" (runs.all (·.isSome))
    let sum := fun (f : Counts → Nat) => (runs.map fun r => (r.map f).getD 0).sum
    let b ← expect "every path is exercised"
      (sum (·.images) > 50 && sum (·.created) > 50 && sum (·.reused) > 500 && sum (·.short) > 400)
    let c ← expect "missing damage is noticed" sensitive.isSome
    let d ← expect "converted rows of 0 to 70 pixels against a loop over bytes" (converted ())
    return a+b+c+d

end Tests.Mac.Surfaces
