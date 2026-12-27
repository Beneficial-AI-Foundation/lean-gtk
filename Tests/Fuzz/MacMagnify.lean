import LeanGtk.Backend.Mac.Files
import LeanGtk.Event.Validate
import Tests.Fuzz.Common

/-!
# Pinch records of the AppKit shim (Plan.md §4.6 H-3, §4.10 B-1, B-6, §9)

`lake exe fuzz macpinch [cases [seed [start]]]`. A case is a few records in a row: pinches in and out of order,
the loss of the keyboard and minimizing between them, some with changed bytes or cut short. A second reader takes
the fields at their offsets, looks the phases up bit by bit, and keeps the place of the open gesture. It must find
the same records refused, the same events, and the same stream after the validator.
-/

namespace Tests.Fuzz.MacMagnify
open LeanGtk Tests.Kit Tests.Fuzz.Common

/-- A low bound for places, so that it is reached. -/
def limits : Limits := { Limits.default with side := 4000 }

/-! ## A second reading -/

/-- What one record says. -/
inductive Meaning where
  /-- It is no pinch and must not be read as one. -/
  | other
  /-- A bad pinch. -/
  | bad
  /-- The keyboard is lost, or the window is minimized. -/
  | reset (e : WindowEvent)
  /-- Phase, place and change of each event. -/
  | pinch (es : List MagnifyEvent)

private def signed (b : ByteArray) (i : Nat) : Int :=
  let n := number false b i 4
  if n < 2 ^ 31 then n else (n : Int) - 2 ^ 32

private def cut (n most : Int) (least := -most) : Int := if n < least then least else if n > most then most else n

/-- Read one record at its offsets. -/
def judge (b : ByteArray) : Meaning :=
  let zero (from_ to : Nat) := (List.range (to - from_)).all fun i => byte b (from_ + i) == 0
  let tag := number false b 0 4
  if b.size == 128 && tag == 3 && zero 4 128 then .reset (.focus false)
  else if b.size == 128 && tag == 6 && zero 4 128 then .reset .unmapped
  else if tag != 22 || b.size < 4 then .other
  else if b.size != 128 || !zero 8 16 || !zero 28 128 then .bad
  else
    let code := number false b 4 4
    let bit (n : Nat) := code / n % 2 == 1
    let most := 64 * (limits.side : Int)
    let at_ : Point := ⟨⟨cut (signed b 16) most⟩, ⟨cut (signed b 20) most⟩⟩
    let change := cut (signed b 24) 65536 (-32768)
    let stop : List MagnifyPhase := if bit 16 then [.cancelled] else if bit 8 then [.ended] else []
    let all := if bit 1 then .began :: stop
      else if stop.isEmpty then if code == 32 then [] else [.changed]
      else stop
    -- Only the first event has the change, and a cancellation has none.
    .pinch <| (List.range all.length).filterMap fun i => all[i]?.map fun p =>
      ⟨p, at_, if i > 0 || p == .cancelled then 0 else change⟩

/-! ## Checking -/

/-- What a campaign reached. -/
structure Stats where
  /-- All cases. -/
  cases : Nat := 0
  /-- Bad records with the tag of a pinch. -/
  bad : Nat := 0
  /-- Records that are no pinch. -/
  other : Nat := 0
  /-- Records without an event. -/
  silent : Nat := 0
  /-- Events that began a gesture. -/
  began : Nat := 0
  /-- Changes. -/
  changed : Nat := 0
  /-- Ends. -/
  ended : Nat := 0
  /-- Cancellations that the shim sent. -/
  cancelled : Nat := 0
  /-- Records with a beginning and an end. -/
  whole : Nat := 0
  /-- Events outside of a gesture, which the validator drops. -/
  dropped : Nat := 0
  /-- Gestures that a second beginning cut. -/
  doubled : Nat := 0
  /-- Gestures that the loss of input cut. -/
  lost : Nat := 0
  /-- Changes at a limit. -/
  extreme : Nat := 0
  deriving Repr

/-- Every outcome was reached, in a campaign that is long enough. -/
def Stats.covered (s : Stats) (count : Nat) : Bool :=
  s.cases == count && (count < 20000 || [s.bad, s.other, s.silent, s.began, s.changed, s.ended, s.cancelled,
    s.whole, s.dropped, s.doubled, s.lost, s.extreme].all (· > 0))

/-- Run the records of a case through both readers. The last one may be short. -/
def check (b : ByteArray) (stats : Stats) : Except String Stats := do
  let mut stats := { stats with cases := stats.cases + 1 }
  let mut state : Validator.State := {}
  let mut opened : Option Point := none
  for i in [0:(b.size + 127) / 128] do
    let r := b.extract (128 * i) (128 * i + 128)
    let decoded := Mac.Service.decode limits r
    let cancel : List Event :=
      opened.toList.map fun p => ⟨.magnify { phase := .cancelled, position := p }, true⟩
    let mut raw : List RawEvent := []
    let mut want : List Event := []
    match judge r, decoded with
    | .pinch es, .ok (.magnify report) =>
      raw := report.events limits
      unless raw == es.map .magnify do throw s!"record {i}: {repr raw}, expected {repr es}"
      unless (match Mac.Files.notice? limits r with | .ok none => true | _ => false) && !Mac.Ime.isText r &&
          !Mac.Service.isAction r && (Mac.Service.fullScreen? r).isNone do
        throw s!"record {i}: a pinch is taken for something else"
      if es.isEmpty then stats := { stats with silent := stats.silent + 1 }
      if es.length == 2 then stats := { stats with whole := stats.whole + 1 }
      for e in es do
        if e.change == 65536 || e.change == -32768 then stats := { stats with extreme := stats.extreme + 1 }
        match e.phase with
        | .began =>
          stats := { stats with began := stats.began + 1 }
          if opened.isSome then
            stats := { stats with doubled := stats.doubled + 1 }
            want := want ++ cancel
          want := want ++ [⟨.magnify e, false⟩]
          opened := some e.position
        | phase =>
          stats := match phase with
            | .changed => { stats with changed := stats.changed + 1 }
            | .ended => { stats with ended := stats.ended + 1 }
            | _ => { stats with cancelled := stats.cancelled + 1 }
          if opened.isNone then stats := { stats with dropped := stats.dropped + 1 }
          else
            want := want ++ [⟨.magnify e, false⟩]
            opened := if phase == .changed then some e.position else none
    | .pinch _, .ok _ => throw s!"record {i}: a pinch is read as something else"
    | .pinch _, .error e => throw s!"record {i}: refused with {e}"
    | .bad, .ok _ => throw s!"record {i}: a bad pinch is accepted"
    | .bad, .error e =>
      unless refusal e == .bad && sound r.size e do throw s!"record {i}: the error {e} makes no sense"
      -- The loop ends for a bad record that is not one of these.
      unless Mac.Service.optional r do throw s!"record {i}: a bad pinch would end the run"
      stats := { stats with bad := stats.bad + 1 }
    | .reset e, .ok (.event got) =>
      unless got.raw == .window e do throw s!"record {i}: {repr got.raw}, expected {repr e}"
      raw := [got.raw]
      want := cancel ++ [⟨.window e, false⟩]
      if opened.isSome then stats := { stats with lost := stats.lost + 1 }
      opened := none
    | .reset _, _ => throw s!"record {i}: the loss of input is not read"
    | .other, .ok (.magnify _) => throw s!"record {i}: another record is read as a pinch"
    | .other, .ok (.event e) =>
      if let .magnify _ := e.raw then throw s!"record {i}: another event is a pinch"
      stats := { stats with other := stats.other + 1 }
    | .other, _ => stats := { stats with other := stats.other + 1 }
    let out := Validator.run limits state raw
    unless out.events == want do throw s!"record {i}: the program gets {repr out.events}, expected {repr want}"
    unless out.state.pinch == opened do throw s!"record {i}: another gesture is open"
    state := out.state
  return stats

/-! ## Generating -/

private def someInt (small : Nat) : Gen Int := do
  let n ← Gen.oneOf (Gen.nat small) [Gen.nat (small * 3), pick 0 [1, 2 ^ 31 - 1]]
  if ← oneIn 40 then return -(2 ^ 31)
  return if ← oneIn 3 then -(n : Int) else n

private def make (words : List Int) : ByteArray :=
  words.foldl (fun b n => b ++ put false 4 (n % 2 ^ 32).toNat) .empty ++ fill (128 - 4 * words.length) 0

/-- One record, right in most cases. -/
private def someRecord : Gen ByteArray := do
  match ← Gen.nat 11 with
  | 0 => return make [← pick 3 [6]]
  | 1 => return make [← Gen.natRange 2 7]
  | 2 => return make [← pick 8 [10, 11, 20, 21, 23], 0, 0, 0, ← someInt 40000, ← someInt 40000]
  | _ =>
    let phase ← Gen.oneOf (pick 4 [4, 1, 8, 8]) [pick 0 [2, 9, 16, 17, 32], Gen.nat 63, Gen.nat (2 ^ 32 - 1)]
    return make [22, phase, 0, 0, ← someInt 200000, ← someInt 200000, ← someInt 40000]

/-- A few records in a row. One case in four has changed bytes, and a few end early. -/
def gen : Gen ByteArray := do
  let mut all := ByteArray.empty
  for _ in [0:(← Gen.natRange 1 6)] do all := all ++ (← someRecord)
  if ← oneIn 4 then all := edit all (← someEdits all.size)
  if ← oneIn 20 then return all.extract 0 (all.size - (← Gen.natRange 1 127))
  return all

/-- Without one record. -/
private def shrink (b : ByteArray) : List ByteArray :=
  (List.range (b.size / 128)).map fun i => b.extract 0 (128 * i) ++ b.extract (128 * i + 128) b.size

/-- One case, a function of the seed and its number only. A failure comes reduced. -/
def trial (seed index : Nat) (stats : Stats) : Except String Stats :=
  Common.trial gen id shrink check {} seed index stats

end Tests.Fuzz.MacMagnify
