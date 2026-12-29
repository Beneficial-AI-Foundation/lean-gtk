import LeanGtk.Backend.Win.Event
import Tests.Fuzz.Common

/-!
# Records of the Win32 shim (Plan.md §4.10 B-1, B-6, §9; docs/windows.md)

`lake exe fuzz win [cases [seed [start]]]`. A case is a few records in a row, most of them right
and some with changed bytes or cut short. A second reader takes the fields at their offsets,
divides whole numbers where the library has fractions, and reads text by looking for pairs in a
list. It must find the same events, the same waiting half, the same number of dropped halves, and
the same kind of refusal. A refused record must leave no trace.
-/

namespace Tests.Fuzz.Win
open LeanGtk Tests.Kit Tests.Fuzz.Common

/-- Low bounds for sizes and texts, so that both are reached. -/
def limits : Limits := { Limits.default with side := 4000, paragraphBytes := 60 }

/-! ## A second reading -/

/-- What the second reader remembers between records. -/
structure Memory where
  /-- Dots per inch. -/
  dpi : Nat := 96
  /-- The size in 1/64 logical pixel. -/
  size : Int × Int := (0, 0)
  /-- A half that waits. -/
  half : Option Nat := none

private def signed (b : ByteArray) (i : Nat) : Int :=
  let n := number false b i 4
  if n < 2 ^ 31 then n else (n : Int) - 2 ^ 32

/-- `n / d` to the nearest whole number, halves up. -/
private def nearest (n : Int) (d : Nat) : Int := (2 * n + d).fdiv (2 * d)

/-- The characters of a list of units, the half at the end, and the number of other halves. -/
private def characters : List Nat → List Char × Option Nat × Nat
  | [] => ([], none, 0)
  | [u] => if u / 1024 == 54 then ([], some u, 0) else
      if u / 1024 == 55 then ([], none, 1) else ([Char.ofNat u], none, 0)
  | u :: v :: rest =>
    if u / 1024 == 54 && v / 1024 == 55 then
      let (cs, h, n) := characters rest
      (Char.ofNat (65536 + u % 1024 * 1024 + v % 1024) :: cs, h, n)
    else
      let (cs, h, n) := characters (v :: rest)
      if u / 1024 == 54 || u / 1024 == 55 then (cs, h, n + 1) else (Char.ofNat u :: cs, h, n)

private def names : List (Nat × LogicalKey) :=
  [(8, .backspace), (9, .tab), (13, .enter), (16, .shift), (17, .control), (18, .alt),
    (20, .capsLock), (27, .escape), (32, .space), (33, .pageUp), (34, .pageDown), (35, .end),
    (36, .home), (37, .left), (38, .up), (39, .right), (40, .down), (45, .insert), (46, .delete),
    (91, .meta), (92, .meta), (144, .numLock), (160, .shift), (161, .shift), (162, .control),
    (163, .control), (164, .alt), (165, .alt)] ++
  (List.range 24).map fun i => (112 + i, .function (i + 1))

private def control (c : Char) : Bool := c.toNat < 32 || (c.toNat > 126 && c.toNat < 160)

/-- The events of one record, what to remember, and the number of dropped halves. -/
def judge (m : Memory) (b : ByteArray) : Except Refusal (List RawEvent × Memory × Nat) := do
  let word (i : Nat) := number false b i 4
  unless b.size == 136 do throw .bad
  let tag := word 0; let code := word 4; let flags := word 8; let again := word 12
  let x := signed b 16; let y := signed b 20; let dx := signed b 24; let dy := signed b 28
  let dpi := word 32; let lines := word 36; let virtual := word 40; let size := word 44
  let pointing := 8 ≤ tag && tag ≤ 13
  let fine := 1 ≤ tag && tag ≤ 15 && size ≤ 80 && size % 2 == 0 &&
    (List.range (80 - size)).all (fun i => byte b (48 + size + i) == 0) &&
    (code == 0 || ([11, 12].contains tag && code ≤ 4) || (tag ≥ 14 && code ≤ 511)) &&
    (flags == 0 || (tag ≥ 8 && flags ≤ 1023)) && (again == 0 || (tag == 14 && again == 1)) &&
    ((x == 0 && y == 0) || pointing || (tag == 1 && x ≥ 0 && y ≥ 0)) &&
    ((dx == 0 && dy == 0 && lines == 0) || tag == 13) && ((dpi == 0) == (tag != 1)) &&
    (virtual == 0 || (tag ≥ 14 && virtual ≤ 255)) && (size == 0 || tag == 14) &&
    ((word 132 == 0 && word 128 == 0) || (word 132 == 1 && pointing))
  unless fine do throw .bad
  let bit (i : Nat) := flags / 2 ^ i % 2 == 1
  let cut (n : Int) := max (-(64 * limits.side : Int)) (min (64 * limits.side) n)
  let place (dpi : Nat) (n : Int) := nearest (n * 6144) dpi
  let at_ : Point := ⟨⟨cut (place m.dpi x)⟩, ⟨cut (place m.dpi y)⟩⟩
  let plain : Modifiers := ⟨bit 0 || bit 1, bit 2 || bit 3, bit 4 || bit 5, bit 6 || bit 7, bit 8, bit 9⟩
  let one (e : RawEvent) := return ([e], m, 0)
  let point (a : PointerAction) := one (.pointer ⟨a, at_, plain, none⟩)
  let buttons : List UInt8 := [1, 3, 2, 4, 5]
  match tag with
  | 1 =>
    let w := place dpi x; let h := place dpi y
    if max x y > limits.side || max w h > 64 * limits.side then throw (.limit .side)
    return ([.window (.resized ⟨⟨w⟩, ⟨h⟩⟩)], { m with dpi, size := (w, h) }, 0)
  | 2 => one (.window (.focus true))
  | 3 => return ([.window (.focus false)], { m with half := none }, m.half.toList.length)
  | 4 => one (.window .closeRequested)
  | 5 => one (.window .mapped)
  | 6 => one (.window .unmapped)
  | 7 => one (.window .expose)
  | 8 => point .enter
  | 9 => point .leave
  | 10 => point .move
  | 11 => point (.down (buttons[code]?.getD 0))
  | 12 => point (.up (buttons[code]?.getD 0))
  | 13 =>
    let move (page n : Int) : Len :=
      ⟨cut (nearest (n * if lines == 2 ^ 32 - 1 then page else lines * 1024) 120)⟩
    let whole := dx.natAbs % 120 == 0 && dy.natAbs % 120 == 0
    one (.scroll ⟨at_, ⟨move m.size.1 dx, move m.size.2 (-dy)⟩, plain, !whole⟩)
  | _ =>
    let units := (List.range (size / 2)).map fun i => number false b (48 + 2 * i) 2
    let (cs, half, dropped) := if units.isEmpty then ([], m.half, 0)
      else characters (m.half.toList ++ units)
    let types := !cs.isEmpty && !cs.any control
    let mods := if types && bit 2 && bit 5 then { plain with control := bit 3, alt := bit 4 } else plain
    let letter : LogicalKey :=
      if 65 ≤ virtual && virtual ≤ 90 then
        .character (Char.ofNat (if mods.shift then virtual else virtual + 32))
      else if 48 ≤ virtual && virtual ≤ 57 && !mods.shift then .character (Char.ofNat virtual)
      else .other (UInt32.ofNat virtual)
    let logical := (names.lookup virtual).getD <| match cs with
      | [c] => if control c then letter else .character c
      | _ => letter
    let key : RawEvent := .key ⟨UInt32.ofNat code, logical, tag == 14, mods, again == 1, .plain⟩
    let text := String.ofList cs
    let typed := types && !(mods.control || mods.alt || mods.meta)
    if typed && text.utf8ByteSize > limits.paragraphBytes then throw (.limit .paragraphBytes)
    return (if typed then [key, .text (.commit text)] else [key], { m with half }, dropped)

/-! ## Checking -/

/-- What a campaign reached. -/
structure Stats where
  /-- All cases. -/
  cases : Nat := 0
  /-- Malformed records. -/
  bad : Nat := 0
  /-- Windows over the limit. -/
  wide : Nat := 0
  /-- Texts over the limit. -/
  long : Nat := 0
  /-- Geometry records. -/
  sizes : Nat := 0
  /-- Pointer records. -/
  pointers : Nat := 0
  /-- Wheel records. -/
  wheels : Nat := 0
  /-- Keys without text. -/
  keys : Nat := 0
  /-- Keys with text. -/
  texts : Nat := 0
  /-- Characters that came in two records. -/
  joined : Nat := 0
  /-- Dropped halves. -/
  dropped : Nat := 0
  deriving Repr

/-- Every outcome was reached, in a campaign that is long enough. -/
def Stats.covered (s : Stats) (count : Nat) : Bool :=
  s.cases == count && (count < 20000 || [s.bad, s.wide, s.long, s.sizes, s.pointers, s.wheels,
    s.keys, s.texts, s.joined, s.dropped].all (· > 0))

/-- Run the records of a case through both readers. The last one may be short. -/
def check (b : ByteArray) (stats : Stats) : Except String Stats := do
  let mut stats := { stats with cases := stats.cases + 1 }
  let mut state : LeanGtk.Win.State := {}
  let mut memory : Memory := {}
  for i in [0:(b.size + 135) / 136] do
    let r := b.extract (136 * i) (136 * i + 136)
    match LeanGtk.Win.Event.decode limits state r, judge memory r with
    | .error e, .error why =>
      unless refusal e == why do throw s!"record {i}: refused with {e}, expected {repr why}"
      unless sound r.size e do throw s!"record {i}: the error {e} makes no sense"
      stats := match why with
        | .limit .side => { stats with wide := stats.wide + 1 }
        | .limit _ => { stats with long := stats.long + 1 }
        | _ => { stats with bad := stats.bad + 1 }
    | .ok out, .ok (events, next, dropped) =>
      let time := if number false r 132 4 == 1 then some (number false r 128 4) else none
      unless (LeanGtk.Win.Event.stamp? r).map (·.toNat) == time do throw s!"record {i}: another time"
      unless out.events == events do
        throw s!"record {i}: {repr out.events}, expected {repr events}"
      unless out.dropped == dropped do
        throw s!"record {i}: {out.dropped} halves dropped, expected {dropped}"
      unless out.state.high.map (·.toNat) == next.half do throw s!"record {i}: another half waits"
      unless out.state.scale.factor == mkRat next.dpi 96 &&
          (out.state.size.w.units, out.state.size.h.units) == next.size do
        throw s!"record {i}: another scale or size is remembered"
      let joins := memory.half.isSome && next.half.isNone && dropped == 0
      stats := { stats with
        dropped := stats.dropped + dropped, joined := stats.joined + if joins then 1 else 0 }
      stats := match events with
        | [.window (.resized _)] => { stats with sizes := stats.sizes + 1 }
        | [.pointer _] => { stats with pointers := stats.pointers + 1 }
        | [.scroll _] => { stats with wheels := stats.wheels + 1 }
        | [.key _] => { stats with keys := stats.keys + 1 }
        | [_, _] => { stats with texts := stats.texts + 1 }
        | _ => stats
      state := out.state
      memory := next
    | .ok _, .error why => throw s!"record {i}: accepted, expected {repr why}"
    | .error e, .ok _ => throw s!"record {i}: refused with {e}"
  return stats

/-! ## Generating -/

private def coordinate : Gen Int := do
  let n ← Gen.oneOf (Gen.nat 2000) [Gen.nat 5000, pick 0 [1, 4000, 4001, 2 ^ 31 - 1]]
  return if ← oneIn 4 then -(n : Int) else n

private def flagBits : Gen Nat := do Gen.oneOf (pure 0) [Gen.nat 1023, pick 36 [1, 2, 4, 8, 32, 44, 52]]

/-- Units with whole characters, halves and control characters. -/
private def someUnits : Gen (List Nat) := do
  let one := Gen.oneOf (Gen.natRange 32 126) [Gen.natRange 128 0xFFFF, Gen.natRange 0xD800 0xDBFF,
    Gen.natRange 0xDC00 0xDFFF, pick 1 [13, 127, 159, 0xD7FF, 0xE000, 0xFFFF]]
  -- Texts that go past the limit must have nothing in them that keeps a key from typing.
  if ← oneIn 6 then return ← Gen.vector (← Gen.natRange 15 40) (Gen.natRange 0x3040 0x30FF)
  Gen.vector (← Gen.oneOf (pure 1) [pure 0, pure 2, Gen.nat 40]) one

/-- The time of a message, or none. -/
private def someTime : Gen (Option Nat) := do
  if ← oneIn 4 then return none
  return some (← Gen.oneOf (Gen.nat 100000) [pick 0 [1, 2 ^ 31, 2 ^ 32 - 1]])

/-- One record, right in most cases. -/
private def someRecord : Gen (List ByteArray) := do
  let make (tag code flags again : Nat) (x y dx dy : Int) (dpi lines virtual : Nat)
      (units : List Nat) (time : Option Nat := none) : ByteArray :=
    let word (n : Int) := put false 4 (n % 2 ^ 32).toNat
    let text := units.foldl (fun b u => b ++ put false 2 u) .empty
    ([(tag : Int), code, flags, again, x, y, dx, dy, dpi, lines, virtual, text.size].foldl
      (fun b n => b ++ word n) .empty) ++ text ++ bytesOf (List.replicate (80 - text.size) 0) ++
      word (time.getD 0) ++ word (if time.isSome then 1 else 0)
  match ← Gen.nat 9 with
  | 0 =>
    let side := do return (← coordinate).natAbs
    return [make 1 0 0 0 (← side) (← side) 0 0 (← Gen.oneOf (pick 96 [120, 144, 192, 480]) [Gen.nat 700])
      0 0 []]
  | 1 => return [make (← Gen.natRange 2 7) 0 0 0 0 0 0 0 0 0 0 []]
  | 2 | 3 =>
    let tag ← Gen.natRange 8 12
    let code ← if tag > 10 then Gen.nat 5 else pure 0
    return [make tag code (← flagBits) 0 (← coordinate) (← coordinate) 0 0 0 0 0 [] (← someTime)]
  | 4 =>
    let turn : Gen Int := do
      let n ← Gen.oneOf (pick 0 [120, 240]) [Gen.nat 400, pure (2 ^ 31 - 1)]
      return if ← Gen.bool then -(n : Int) else n
    return [make 13 0 (← flagBits) 0 (← coordinate) (← coordinate) (← turn) (← turn) 0
      (← Gen.oneOf (pure 3) [Gen.nat 20, pure (2 ^ 32 - 1)]) 0 [] (← someTime)]
  | 5 =>
    -- One character in two presses, as SendInput gives it, sometimes with something between.
    let high ← Gen.natRange 0xD800 0xDBFF
    let low ← Gen.natRange 0xDC00 0xDFFF
    let between ← pick [make 15 0 0 0 0 0 0 0 0 0 0xE7 []] [[], [make 3 0 0 0 0 0 0 0 0 0 0 []]]
    return make 14 0 0 0 0 0 0 0 0 0 0xE7 [high] :: between ++ [make 14 0 0 0 0 0 0 0 0 0 0xE7 [low]]
  | _ =>
    let down ← Gen.nat 3
    let again ← if down == 0 then pure 0 else Gen.nat 1
    let units ← if down == 0 then pure [] else someUnits
    return [make (if down == 0 then 15 else 14) (← Gen.nat 511) (← flagBits) again 0 0 0 0 0 0
      (← Gen.nat 255) units]

/-- A few records in a row. One case in three has changed bytes, and a few end early. -/
def gen : Gen ByteArray := do
  let mut all := ByteArray.empty
  for _ in [0:(← Gen.natRange 1 5)] do
    for r in ← someRecord do all := all ++ r
  if ← oneIn 3 then
    for (i, v) in ← someEdits all.size do
      if h : i < all.size then all := all.set i (UInt8.ofNat v)
  if ← oneIn 20 then return all.extract 0 (all.size - (← Gen.natRange 1 135))
  return all

/-- Without one record, or simpler by a chunk. -/
private def shrink (b : ByteArray) : List ByteArray :=
  (List.range (b.size / 136)).map (fun i => b.extract 0 (136 * i) ++ b.extract (136 * i + 136) b.size)

/-- One case, a function of the seed and its number only. A failure comes reduced. -/
def trial (seed index : Nat) (stats : Stats) : Except String Stats :=
  Common.trial gen id shrink check {} seed index stats

end Tests.Fuzz.Win
