import LeanGtk.Backend.Mac.Merge
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Merging the input that waits on macOS (Plan.md §4.1 S-7, §4.6 H-3, H-9; docs/macos-frames-plan.md §5.3)

Each line of the table both ways, the limits, damaged records, and a small program that must end in the same
state with the merged records as with all of them.
-/

namespace Tests.Mac.Merge
open LeanGtk LeanGtk.Mac Tests.Kit

/-- The layout of the shim, written a second time. -/
private def record (tag : UInt32) (code flags : UInt32 := 0) (x y dx dy : Int32 := 0) (precise : UInt32 := 0)
    (stamp : Option UInt32 := none) : ByteArray :=
  let w := (Bytes.Writer.empty 128).u32le tag |>.u32le code |>.u32le flags |>.u32le 0
  let w := w.i32le x |>.i32le y |>.i32le dx |>.i32le dy
  let w := w.u32le 0 |>.u32le precise
  -- Whether there is a time, and the time.
  let w := if 8 ≤ tag && tag ≤ 13 then w.u32le (if stamp.isSome then 1 else 2) |>.u32le (stamp.getD 0) else w.zeros 8
  (w.zeros 80).bytes

private def shift : UInt32 := 0x20000
private def move (x y : Int32) (flags : UInt32 := 0) : ByteArray := record 10 0 flags x y
private def press (x y : Int32) : ByteArray := record 11 0 0 x y
private def release (x y : Int32) : ByteArray := record 12 0 0 x y
/-- A scroll by a distance as the program sees it: AppKit counts the other way. -/
private def scroll (dx dy : Int32) (x y : Int32 := 64) (flags : UInt32 := 0) : ByteArray :=
  record 13 0 flags x y (-dx) (-dy) 1
private def click (dy : Int32) : ByteArray := record 13 0 0 64 64 0 (-dy) 0
private def pinch (change : Int32) (x y : Int32 := 64) (phase : UInt32 := 4) : ByteArray :=
  record 22 phase 0 x y change

private def lim : Limits := .default
private def joined := Merge.join? lim
private def apart (a b : ByteArray) : Bool := joined a b == none && joined b a == none
private def isOther (b : ByteArray) : Bool := Merge.kind lim b == .other

private def corrupt (b : ByteArray) (i : Nat) (value : UInt8) : ByteArray :=
  if h : i < b.size then b.set i value h else b

/-! ## The table -/

private def moves : Bool :=
  joined (move 1 2) (move (-3) 4) == some (move (-3) 4) &&
    joined (move 1 2 shift) (move 5 6 shift) == some (move 5 6 shift) &&
    -- A bit that is no modifier does not count, and the second record keeps its own.
    joined (move 1 2) (move 5 6 1) == some (move 5 6 1) &&
    -- A drag: the button went down before.
    Merge.run lim [press 1 1, move 2 2, move 3 3, release 3 3] == [press 1 1, move 3 3, release 3 3] &&
    apart (move 1 2) (move 1 2 shift)

private def scrolls : Bool :=
  joined (scroll 3 5) (scroll 0 7) == some (scroll 3 12) &&
    joined (scroll (-3) 5) (scroll (-4) 0) == some (scroll (-7) 5) &&
    joined (scroll 0 0) (scroll (-4) 9) == some (scroll (-4) 9) &&
    joined (scroll 1 1 7 8 shift) (scroll 1 1 7 8 shift) == some (scroll 2 2 7 8 shift) &&
    apart (scroll 0 10) (scroll 0 (-5)) && apart (scroll 1 10) (scroll (-1) 5) &&
    apart (scroll 0 1) (scroll 0 1 65) && apart (scroll 0 1) (scroll 0 1 64 65) &&
    apart (scroll 0 1) (scroll 0 1 (flags := shift))

/-- Each click of a wheel is a step for some views, so none is lost. -/
private def wheel : Bool :=
  apart (click 48) (click 48) && apart (click 48) (scroll 0 48) &&
    Merge.run lim (List.replicate 5 (click 48)) == List.replicate 5 (click 48) &&
    Merge.run lim [scroll 0 1, scroll 0 1, click 48, scroll 0 1, scroll 0 1] == [scroll 0 2, click 48, scroll 0 2]

private def pinches : Bool :=
  -- 1.5 * 1.5 = 2.25 is too much, 1.25 * 1.25 = 1.5625, 0.75 * 0.75 = 0.5625.
  apart (pinch 32768) (pinch 32768) && joined (pinch 16384) (pinch 16384) == some (pinch 36864) &&
    joined (pinch (-16384)) (pinch (-16384)) == some (pinch (-28672)) &&
    -- Out, then in, and in, then out: a limited zoom would end elsewhere. No change goes with either.
    apart (pinch 16384) (pinch (-16384)) && apart (pinch 1) (pinch (-1)) &&
    joined (pinch 0) (pinch 7) == some (pinch 7) && joined (pinch 7) (pinch 0) == some (pinch 7) &&
    joined (pinch 0) (pinch (-7)) == some (pinch (-7)) && joined (pinch (-7)) (pinch 0) == some (pinch (-7)) &&
    -- The last term is 1/65536, 1/2, just below 1/2, -1/2 and just below -1/2.
    Merge.product 1 1 == 2 && Merge.product 128 256 == 385 && Merge.product 127 256 == 383 &&
    Merge.product (-128) 256 == 128 && Merge.product (-129) 256 == 126 &&
    -- The phase of the second one stays: 2, 4 and unknown bits all mean a change.
    joined (pinch 0 (phase := 4)) (pinch 9 (phase := 2)) == some (pinch 9 (phase := 2)) &&
    apart (pinch 1) (pinch 1 65) && apart (pinch 1) (pinch 1 64 65) &&
    [1, 5, 8, 16, 32, 12, 9].all fun phase =>
      isOther (pinch 1 (phase := phase)) && apart (pinch 1) (pinch 1 (phase := phase)) &&
        apart (pinch 1 (phase := phase)) (pinch 1 (phase := phase))

private def barriers : Bool :=
  let all := [move 1 1, scroll 0 1, click 1, pinch 1, press 1 1, release 1 1, record 14, record 15, record 16 56,
    record 2, record 3, record 4, record 8, record 9, record 17 1, .empty]
  let mergeable := fun (b : ByteArray) => (joined b b).isSome
  -- Two different ones never merge, and only the first, second and fourth merge with themselves.
  (all.map mergeable == [true, true, false, true] ++ List.replicate 12 false) &&
    (List.range all.length).all fun i => (List.range all.length).all fun j =>
      i == j || apart (all.getD i .empty) (all.getD j .empty)

/-- What stands for several records has the time of the last one, or none if that has none. -/
private def times : Bool :=
  let at_ := fun (tag : UInt32) (stamp : Option UInt32) => if tag == 13 then record tag 0 0 64 64 0 (-5) 1 stamp else record tag 0 0 64 64 (stamp := stamp)
  [10,13].all fun tag => [none,some 0,some 7,some 0xffffffff].all fun a => [none,some 0,some 9].all fun b =>
    (joined (at_ tag a) (at_ tag b)).map Event.stamp? == some b

private def across : Bool :=
  let list := [scroll 0 1, move 1 1, scroll 0 1, press 1 1, scroll 0 1, pinch 1, pinch 2 (phase := 8), pinch 3]
  Merge.run lim list == list && Merge.run lim [] == []

/-! ## Limits -/

private def bounds : Bool :=
  let most : Int32 := 1048576 -- `side * 64` of the default limits
  joined (scroll 0 (most - 1)) (scroll 0 1) == some (scroll 0 most) &&
    joined (scroll (1 - most) 0) (scroll (-1) 0) == some (scroll (-most) 0) &&
    apart (scroll 0 most) (scroll 0 1) && apart (scroll (-most) 0) (scroll (-1) 0) &&
    joined (scroll 0 most) (scroll 0 0) == some (scroll 0 most) &&
    -- The decoder has cut the first distance already, so the record does not say what the program gets.
    apart (scroll 0 (most + 1)) (scroll 0 0) &&
    apart (scroll 0 Int32.maxValue) (scroll 0 Int32.maxValue) &&
    -- The limits of a pinch, each side.
    joined (pinch 65536) (pinch 0) == some (pinch 65536) && apart (pinch 65536) (pinch 1) &&
    joined (pinch (-32768)) (pinch 0) == some (pinch (-32768)) && apart (pinch (-32768)) (pinch (-2)) &&
    apart (pinch 65537) (pinch 0) && apart (pinch (-32769)) (pinch 0) &&
    apart (pinch Int32.maxValue) (pinch Int32.minValue)

/-- With limits so wide that only the 32 bits of the field count. -/
private def field : Bool :=
  let wide := {Limits.default with side := 1073741824}
  let raw := fun (dy : Int32) => record 13 0 0 64 64 0 dy 1
  Merge.join? wide (raw Int32.maxValue) (raw 0) == some (raw Int32.maxValue) &&
    Merge.join? wide (raw Int32.maxValue) (raw 1) == none &&
    Merge.join? wide (raw Int32.minValue) (raw 0) == some (raw Int32.minValue) &&
    Merge.join? wide (raw Int32.minValue) (raw (-1)) == none &&
    Merge.join? wide (raw Int32.minValue) (raw Int32.minValue) == none

/-- One record stands for at most `eventQueue` records, and without room for a record nothing is read. -/
private def counts : Bool :=
  let few := {Limits.default with eventQueue := 3}
  let ones := List.replicate 7 (scroll 0 1)
  Merge.run few ones == [scroll 0 3, scroll 0 3, scroll 0 1] &&
    Merge.run {Limits.default with eventQueue := 0} ones == ones &&
    Merge.run {Limits.default with eventQueue := 1} ones == ones &&
    Merge.run {Limits.default with displayReply := 127} ones == ones &&
    -- A long queue: the loop has tail calls only.
    Merge.run lim (List.replicate 20000 (move 1 1)) == List.replicate 5 (move 1 1)

/-- A byte that must be zero, and a record of another length. -/
private def damaged : Bool :=
  let hurt := fun (b : ByteArray) (i : Nat) =>
    let bad := corrupt b i 1
    isOther bad && apart b bad && apart bad bad
  (List.range 80).all (fun i => hurt (move 1 1) (48 + i) && hurt (scroll 1 1) (48 + i)) &&
    (List.range 8).all (fun i => hurt (pinch 1) (8 + i)) &&
    (List.range 100).all (fun i => hurt (pinch 1) (28 + i)) &&
    [move 1 1, scroll 1 1, pinch 1].all fun b =>
      isOther (b.push 0) && (List.range 128).all fun n => isOther (b.extract 0 n)

/-! ## A program -/

/-- Two scroll views side by side with offsets from 0 to 300, a zoom, the same zoom kept between 3/4 and 3/2, and a list of everything that is no
stream: what it was, with the pointer and the offsets at that moment. -/
private structure Program where
  pointer : Point := ⟨0, 0⟩
  left : Int × Int := (0, 0)
  right : Int × Int := (0, 0)
  zoom : Rat := 1
  limited : Rat := 1
  log : List (ByteArray × Point × (Int × Int) × (Int × Int)) := []

private def Program.note (p : Program) (b : ByteArray) : Program :=
  {p with log := (b, p.pointer, p.left, p.right) :: p.log}

private def Program.hear (p : Program) (b : ByteArray) : Program :=
  match LeanGtk.Mac.Event.decode lim b, Magnify.decode lim b with
  | .ok e, _ => match e.raw with
    | .pointer m => if m.action = .move then {p with pointer := m.position} else p.note b
    | .scroll s =>
      let cut := fun (n : Int) => max 0 (min 300 n)
      let on := fun (o : Int × Int) => (cut (o.1 + s.delta.x.units), cut (o.2 + s.delta.y.units))
      let q := if s.position.x.units < 100 then {p with left := on p.left} else {p with right := on p.right}
      if s.precise then q else q.note b
    | _ => p.note b
  | _, .ok r => (r.events lim).foldl (init := p) fun p e => match e with
    | .magnify m => 
      {p with zoom := p.zoom * m.factor, limited := max (3/4) (min (3/2) (p.limited * m.factor))}
    | _ => p
  | _, _ => p.note b

/-- The rounding of each merge changes the factor by at most 1/131072, and a factor is at least 1/2. -/
private def near (merged : Nat) (a b : Rat) : Bool :=
  let room := a * (merged : Rat) / 60000
  a - b ≤ room && b - a ≤ room

private def record' : Gen ByteArray := do
  let place := Gen.oneOf (pure (64 : Int32)) [pure 128]
  let int := fun (n : Nat) => Int32.ofInt <$> Gen.int n
  let flags := Gen.frequency (pure (0 : UInt32)) [(9, pure 0), (1, pure shift)]
  Gen.frequency (pure (press 1 1)) [
    (6, do return move (← int 500) (← int 500) (← flags)),
    (12, do return scroll (← int 90) (← int 90) (← place) 64 (← flags)),
    (12, do return scroll 0 (Int32.ofNat (← Gen.nat 90)) (← place)),
    (3, do return click (← int 90)),
    (12, do return pinch (← int 9000) (← place)),
    (1, do return pinch (← int 90000)),
    (1, do return pinch (← int 9000) (phase := ← Gen.oneOf (pure 1) [pure 8, pure 16])),
    (2, do return press (← int 50) 1),
    (2, do return release (← int 50) 1),
    (1, do return corrupt (scroll 0 5) (← Gen.nat 127) 77)]

/-- A list of records, shown by the words of each that matter. -/
private structure Records where
  list : List ByteArray

private instance : ToString Records := ⟨fun r => toString (r.list.map fun b => (b.extract 0 40).toList)⟩
private instance : Shrink Records := ⟨fun r =>
  (List.range r.list.length).map fun i => ⟨r.list.eraseIdx i⟩⟩

/-- Runs in which a kind of record stays for a while, so that many merge. -/
private def records : Gen Records := do
  let runs ← Gen.listOf 12 (do
    let b ← record'
    let more ← Gen.listOf 3 record'
    return List.replicate (← Gen.nat 4) b ++ more)
  return ⟨runs.flatten⟩

/-- The steps that the loop of the backend makes. -/
private def handed (few : Limits) : Nat → List ByteArray → List ByteArray
  | n + 1, b :: rest =>
    let (h, left) := (Merge.Held.start b).take few rest
    h.record :: handed few n left
  | _, _ => []

private def sameEnd (few : Limits) (r : Records) : Bool :=
  let out := Merge.run few r.list
  let a := r.list.foldl Program.hear {}
  let b := out.foldl Program.hear {}
  out.length ≤ r.list.length && out == handed few r.list.length r.list &&
    a.pointer == b.pointer && a.left == b.left && a.right == b.right && a.log == b.log &&
    near (r.list.length - out.length) a.zoom b.zoom && near (r.list.length - out.length) a.limited b.limited

/-- The records of a run do merge, so the property says something. -/
private def busy (seed : Nat) : Bool :=
  let all := (Gen.vector 50 records).sample seed
  let sum := fun (f : List ByteArray → Nat) => all.foldl (fun n r => n + f r.list) 0
  4 * sum (fun l => (Merge.run lim l).length) < 3 * sum List.length

/-- The rule for merging, by examples and against a small program. -/
def suite : Suite where
  name := "mac.merge"
  run := do
    let checks := [("moves merge into the second one", moves), ("scrolls add up", scrolls),
      ("the time of the last one stays", times), ("clicks of a wheel never merge", wheel), ("pinches multiply", pinches),
      ("only equal kinds merge", barriers), ("nothing merges across another record", across),
      ("nothing passes the limits", bounds), ("nothing passes the 32 bits of a field", field),
      ("one record stands for a limited number", counts), ("damaged records are left alone", damaged)]
    let mut failed := 0
    for (label, ok) in checks do failed := failed + (← expect label ok)
    failed := failed + (← expect "generated records merge" (busy (← envSeed)))
    failed := failed + (← check "a program ends in the same state" records (sameEnd lim) 400)
    return failed +
      (← check "the same with few records in one" records (sameEnd {Limits.default with eventQueue := 3}) 200)

end Tests.Mac.Merge
