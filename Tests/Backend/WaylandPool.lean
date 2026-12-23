import LeanGtk.Backend.Wayland.Shm
import Tests.Kit.Gen
import Tests.Kit.Suite

/-! # Wayland buffer reuse against full copies (Plan.md §4.10 B-8, §8.4 R-4, R-10)

Random histories on a simulated mapping. The mapping and the expected pixels
use plain byte loops, independent of the converters and proofs under test.
-/

namespace Tests.Backend.WaylandPool
open LeanGtk LeanGtk.Wayland LeanGtk.Wayland.Wire LeanGtk.Wayland.Shm Tests.Kit

private def lim := {Limits.default with side := 4096}

private abbrev M := StateT Rng Option

private def pick (lo hi : Nat) : M Nat := fun r => some (Gen.natRange lo hi r)

private structure Peer where
  registry : Registry.State lim
  binding : Binding
  window : Registry.Handle "wl_surface"

private def connect : Option Peer := do
  let (r,_) ← (Registry.start lim .little).toOption
  let (r,_) ← (r.announce 7 "wl_shm" 1).toOption
  let (r,b,_) ← (bindShm r).toOption
  let b ← (b.format r ⟨b.shm.id,0,⟨#[0,0,0,0]⟩⟩).toOption
  let (registry,window) ← (r.allocate "wl_surface" 4).toOption
  return ⟨registry,b,window⟩

-- Premultiplied noise. Vary alpha so that the converter must keep it.
private def noise (seed x y c : Nat) : UInt8 :=
  let v := (seed * 7919 + x * 31 + y * 131) % 256
  if c == 3 then v.toUInt8 else (v * (c+1) / 4).toUInt8

private def paint (s : Surface) (seed x0 y0 x1 y1 : Nat) : Option Surface :=
  Surface.ofBytes? s.w s.h (Id.run do
    let mut b := s.bytes
    for y in [y0:min y1 s.h] do
      for x in [x0:min x1 s.w] do
        for c in [:4] do
          b := Buf.wr b (4*(y*s.w+x)+c) (noise seed x y c)
    return b)

private def expected (s : Surface) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for i in [:s.w*s.h] do
    for c in [2,1,0,3] do b := b.push (Buf.rd s.bytes (4*i+c))
  return b

private def poke (memory : ByteArray) (p : Patch) : Option ByteArray := do
  guard (0 < p.bytes.size && p.offset + p.bytes.size ≤ memory.size)
  let mut m := memory
  for i in [:p.bytes.size] do m := Buf.wr m (p.offset+i) (Buf.rd p.bytes i)
  return m

private structure Sim where
  registry : Registry.State lim
  pool : Pool lim
  history : History := {}
  memory : ByteArray
  image : Surface
  held : Option ByteArray × Option ByteArray := (none,none)
  partials : Nat := 0
  refused : Nat := 0

private def Sim.slots (s : Sim) : ByteArray × ByteArray :=
  let n := s.pool.size/2
  (s.memory.extract 0 n,s.memory.extract n (2*n))

private def Sim.valid (s : Sim) : Bool :=
  s.held.1.all (· == s.slots.1) && s.held.2.all (· == s.slots.2) &&
    [s.history.first,s.history.second].all fun m => m.all (·.length ≤ areaCap lim)

private def create (p : Peer) (r : Registry.State lim) (w h seed : Nat) : Option Sim := do
  let (registry,pool,_) ← (p.binding.create r w h).toOption
  let image ← paint (← (Surface.new lim w h).toOption) seed 0 0 w h
  return {registry,pool,image,memory := ⟨Array.replicate pool.size 0xa5⟩}

private def Sim.present (p : Peer) (s : Sim) (next : Surface) (d : IRect) : Option Sim := do
  let r := s.pool.refresh s.history s.registry p.window next d
  let full := s.pool.submit s.registry p.window next
  if s.pool.first.busy && s.pool.second.busy then
    guard (!r.isOk && !full.isOk)
    return {s with refused := s.refused+1}
  let q ← r.toOption
  let (pool,u) ← full.toOption
  let bytes := expected next
  let second := s.pool.first.busy
  let area := s.history.sent s.pool d
  let named ← (Arguments.encode lim .little ⟨p.window.id,9,[.int,.int,.int,.int]⟩
    ([area.x0,area.y0,area.x1-area.x0,area.y1-area.y0].map fun n => .int n.toUInt32.toInt32)).toOption
  -- Every changed pixel lies in the reported area.
  if s.held != (none,none) then
    for y in [:next.h] do
      for x in [:next.w] do
        if !(area.x0 ≤ x && x < area.x1 && area.y0 ≤ y && y < area.y1) then
          guard ((List.range 4).all fun c =>
            Buf.rd next.bytes (4*(y*next.w+x)+c) == Buf.rd s.image.bytes (4*(y*next.w+x)+c))
  let copied := (q.patches.map (·.bytes.size)).sum
  guard (u.bytes == bytes && q.upload.offset == u.offset && q.upload.buffer == u.buffer &&
    q.upload.attach == u.attach && q.upload.commit == u.commit && q.upload.damage == named &&
    q.pool.first.busy == pool.first.busy && q.pool.second.busy == pool.second.busy &&
    copied ≤ bytes.size)
  let memory ← q.patches.foldlM poke s.memory
  let t : Sim := {s with
    pool := q.pool,history := q.history,memory,image := next
    held := if second then (s.held.1,some bytes) else (some bytes,s.held.2)
    partials := s.partials + if copied < bytes.size then 1 else 0}
  guard t.valid
  return t

private def Sim.release (s : Sim) (id : UInt32) (opcode : UInt16) (body : ByteArray) : Option Sim := do
  let slot := if id == s.pool.first.handle.id then some s.pool.first
    else if id == s.pool.second.handle.id then some s.pool.second else none
  let real := opcode == 0 && body.isEmpty && slot.any (·.busy)
  match s.pool.release s.registry ⟨id,opcode,body⟩ with
  | .error _ => guard (!real); return s
  | .ok pool => guard real; return {s with pool}

private def turn (p : Peer) (s : Sim) : M Sim := do
  let action ← pick 0 19
  if action == 0 then
    let w ← if (← pick 0 1) == 0 then pick 1 24 else pick 1040 1100
    let next ← create p s.registry w (← pick 1 9) (← pick 0 999)
    return {next with partials := s.partials,refused := s.refused}
  if action < 9 then
    -- Real, repeated and forged messages in any order.
    let id := [s.pool.first.handle.id,s.pool.second.handle.id,s.pool.handle.id,0xff000000]
    let i ← pick 0 9
    let id := id.getD (if i < 4 then 0 else if i < 8 then 1 else i-6) 0
    let bad ← pick 0 7
    return ← s.release id (if bad == 0 then 1 else 0) (if bad == 1 then ⟨#[0,0,0,0]⟩ else .empty)
  let x ← pick 0 (s.image.w-1)
  let y ← pick 0 (s.image.h-1)
  let x1 := x + (← pick 0 20)
  let y1 := y + (← pick 0 4)
  let next ← paint s.image (← pick 0 999) x y x1 y1
  let slack ← pick 0 2
  -- Damage may be loose, empty or reach outside the buffer.
  s.present p next ⟨(x : Int)-slack,(y : Int)-slack,x1+slack,y1+slack⟩

private def history (seed steps : Nat) : Option (Nat × Nat) := do
  let p ← connect
  let run : M Sim := do
    let mut s ← create p p.registry 1060 6 seed
    for _ in [:steps] do s ← turn p s
    return s
  let (s,_) ← run.run (Rng.ofSeed seed)
  return (s.partials,s.refused)

-- The history relies on honest damage: a lie leaves the old pixels behind.
private def sensitive : Option Unit := do
  let p ← connect
  let s ← create p p.registry 1060 4 1
  let s ← s.present p s.image s.image.bounds
  let s ← s.release s.pool.first.handle.id 0 .empty
  let next ← paint s.image 2 0 0 1060 4
  let q ← (s.pool.refresh s.history s.registry p.window next ⟨5,1,6,2⟩).toOption
  guard (q.patches.map (·.bytes.size) == [4])
  let memory ← q.patches.foldlM poke s.memory
  guard (memory.extract 0 (4*1060*4) != expected next)
  -- Reject pixels that are not premultiplied, but only where they are written.
  let broken ← Surface.ofBytes? 1060 4 (Buf.wr (Buf.wr next.bytes 0 9) 3 1)
  guard (!(s.pool.refresh s.history s.registry p.window broken ⟨0,0,1,1⟩).isOk)

-- Bytes one frame writes, from the plan alone.
private def planned (p : Pool lim) (t : History) (d : IRect) : Nat :=
  (((t.areas p d).flatMap (Area.pieces p.width)).map fun a => 4*a.pixels).sum

private def budget : Option (List Nat) := do
  let p ← connect
  let (_,pool,_) ← (p.binding.create p.registry 3840 2160).toOption
  let one : IRect := ⟨600,400,720,440⟩
  let two : IRect := ⟨2000,900,2120,940⟩
  let first := planned pool {} one
  let t := ({} : History).advance pool one
  let same := planned pool t one
  -- The other buffer missed `one` while the compositor held it.
  let stale : History := {t with second := some []}
  let missed := absorb lim 3840 2160 (.clip 3840 2160 one) stale.second
  let moved := planned pool {t with first := missed} two
  let (_,small,_) ← (p.binding.create p.registry 640 480).toOption
  let band := planned small (({} : History).advance small one) ⟨60,40,180,80⟩
  return [first,same,moved,band]

private def overflow : Bool := Id.run do
  let mut m : Missed := some []
  for i in [:areaCap lim] do m := absorb lim 3840 2160 ⟨10*i,10*i,10*i+5,10*i+5⟩ m
  let full := m
  m := absorb lim 3840 2160 ⟨1,1,4,4⟩ m
  let again := m == full
  m := absorb lim 3840 2160 ⟨3000,0,3001,1⟩ m
  return full.any (·.length == areaCap lim) && again && m.isNone &&
    absorb lim 3840 2160 ⟨0,0,9,9⟩ none == none &&
    absorb lim 100 100 ⟨0,0,100,60⟩ (some [⟨0,50,100,100⟩]) == none

/-- Compare partial updates with full copies and pin the byte counts. -/
def suite : Suite where
  name := "backend.wayland-pool"
  run := do
    let mut failed := 0
    let mut partials := 0
    let mut refused := 0
    for seed in [1951:1975] do
      match history seed 120 with
      | some (a,b) => partials := partials+a; refused := refused+b
      | none => failed := failed + (← expect s!"history with seed {seed}" false)
    let a ← expect "histories exercise partial writes and full pools" (partials > 200 && refused > 50)
    let b ← expect "false damage is visible, invalid pixels are rejected" sensitive.isSome
    let c ← expect "planned bytes per frame" (budget == some [33177600,19200,38400,102400])
    let d ← expect "bounded damage lists" overflow
    return failed+a+b+c+d

end Tests.Backend.WaylandPool
