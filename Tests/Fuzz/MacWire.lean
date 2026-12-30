import LeanGtk.Backend.Mac.Loop
import Tests.Fuzz.Common

/-!
# Answers, choices and actions of the AppKit shim (Plan.md §4.6 H-10, §4.9 X-3, §4.10 B-1, §4.11 C-1, §9)

`lake exe fuzz macwire [cases [seed [start]]]`. A case is one record: an answer of the pasteboard or of a panel
(LPB1, LPN1), a menu choice, a report about the appearance or full screen, About, or an action of an accessibility
client (LAA1). Half of them are right, the others are damaged, cut short or too long. Every record goes through all
three readers, and an answer also to a read that waits for it. A second reader takes the fields at their offsets, by
the tables in docs/readers-mac.md. It must find the same records refused, for the same kind of reason, and the same
content.
-/

namespace Tests.Fuzz.MacWire
open LeanGtk Tests.Kit Tests.Fuzz.Common

/-- Low bounds, so that they are reached. -/
def limits : Limits :=
  { Limits.default with side := 100, clipboard := 40, paragraphBytes := 30, displayReply := 160 }

/-- The serial of the read that waits. One read was cancelled before it. -/
def serial : Nat := 2

/-! ## A second reading -/

/-- Whether bytes are UTF-8: the shortest form, no surrogates, nothing above U+10FFFF. The fuel is their number. -/
private def isText (b : ByteArray) : Bool :=
  let rec go : Nat → Nat → Bool
    | 0, i => i == b.size
    | fuel + 1, i =>
      let more (n : Nat) := (List.range n).all fun k => byte b (i + 1 + k) / 64 == 2
      let x := byte b i
      let second := byte b (i + 1)
      if i == b.size then true
      else if x < 0x80 then go fuel (i + 1)
      else if 0xc2 ≤ x && x < 0xe0 then more 1 && go fuel (i + 2)
      else if 0xe0 ≤ x && x < 0xf0 then
        more 2 && (x != 0xe0 || 0xa0 ≤ second) && (x != 0xed || second < 0xa0) && go fuel (i + 3)
      else if 0xf0 ≤ x && x < 0xf5 then
        more 3 && (x != 0xf0 || 0x90 ≤ second) && (x != 0xf4 || second < 0x90) && go fuel (i + 4)
      else false
  go b.size 0

private def signed (b : ByteArray) (i : Nat) : Int :=
  let n := number false b i 4
  if n < 2 ^ 31 then n else (n : Int) - 2 ^ 32

/-- An answer: whether it is one of a panel, the operation, the status, the serial and the text. -/
structure Answer where
  panel : Bool
  op : Nat
  status : Nat
  serial : Nat
  text : ByteArray

/-- Read an answer at its offsets. -/
def judgeAnswer (b : ByteArray) : Except Refusal Answer := do
  if b.size > limits.displayReply then throw (.limit .displayReply)
  if b.size < 32 then throw .bad
  let magic := (b.extract 0 4).toList
  let panel := magic == "LPN1".toUTF8.toList
  let op := number false b 4 4
  unless panel || magic == "LPB1".toUTF8.toList do throw .bad
  unless 1 ≤ op && op ≤ (if panel then 3 else 2) do throw .bad
  let status := number false b 8 4
  let length := number false b 12 4
  let serial := number false b 16 8
  if number false b 24 8 != 0 || serial == 0 || length != b.size - 32 then throw .bad
  -- Only a read or a panel that succeeded has a text.
  if length != 0 && (status != 2 || (!panel && op == 2)) then throw .bad
  let reads := !panel && op == 1
  if length > (if reads then limits.clipboard else limits.paragraphBytes) then
    throw (.limit (if reads then .clipboard else .paragraphBytes))
  unless 2 ≤ status && status ≤ 4 do throw .bad
  return { panel, op, status, serial, text := b.extract 32 b.size }

/-- What a service record says. -/
inductive Service where
  /-- It is none of these. -/
  | other
  | bad
  | menu (revision tag cause : Nat)
  | appearance (bits scale : Nat)
  | full (on : Bool)
  | about

/-- Read a service record at its offsets. -/
def judgeService (b : ByteArray) : Service :=
  let zero (from_ : Nat) := (List.range (128 - from_)).all fun i => byte b (from_ + i) == 0
  let word (i : Nat) := number false b (4 * i) 4
  if b.size != 128 then .bad
  else match word 0 with
    | 17 => if word 1 == 0 || number false b 8 8 == 0 || word 4 > 2 || !zero 20 then .bad
      else .menu (number false b 8 8) (word 1) (word 4)
    | 18 => if word 1 > 7 || word 2 == 0 || word 2 > 512 || !zero 12 then .bad else .appearance (word 1) (word 2)
    | 19 => if word 1 > 1 || !zero 8 then .bad else .full (word 1 == 1)
    | 23 => if zero 4 then .about else .bad
    | _ => .other

/-- What an action needs besides its number. -/
inductive Content where
  | none
  | text (bytes : ByteArray)
  | place (x y : Int)
  deriving BEq

/-- An action: its bit, the tree, the view and the rest. -/
structure Action where
  bit : Nat
  tree : Nat
  view : Nat
  content : Content

/-- Read an action at its offsets. -/
def judgeAction (b : ByteArray) : Except Refusal Action := do
  if b.size > limits.displayReply then throw (.limit .displayReply)
  if b.size < 24 || (b.extract 0 4).toList != "LAA1".toUTF8.toList then throw .bad
  let bit := number false b 4 4
  let tree := number false b 8 8
  let view := number false b 16 8
  if tree == 0 || view == 0 then throw .bad
  let content ← if bit == 4 then do
      if b.size < 28 then throw .bad
      let length := number false b 24 4
      if length > limits.paragraphBytes then throw (.limit .paragraphBytes)
      let text := b.extract 28 b.size
      if text.size != length || !isText text || text.toList.contains 0 then throw .bad
      pure (.text text)
    else if bit == 512 || bit == 1024 then do
      if b.size < 32 then throw .bad
      let (x, y) := (signed b 24, signed b 28)
      if max x.natAbs y.natAbs > 64 * limits.side then throw (.limit .side)
      if b.size != 32 then throw .bad
      pure (.place x y)
    else do
      unless [1, 2, 8, 16, 32, 64, 128, 256].contains bit && b.size == 24 do throw .bad
      pure .none
  return { bit, tree, view, content }

/-! ## Checking -/

/-- What a campaign reached. -/
structure Stats where
  /-- All cases. -/
  cases : Nat := 0
  /-- Texts that the waiting read got. -/
  pasted : Nat := 0
  /-- Reads that ended without a text. -/
  ended : Nat := 0
  /-- Answers to an older request, which mean nothing. -/
  stale : Nat := 0
  /-- Answers from the future, for a write or for a panel, which the read refuses. -/
  foreign : Nat := 0
  /-- Texts that are no UTF-8, for the waiting read. -/
  garbled : Nat := 0
  /-- Malformed answers. -/
  badAnswer : Nat := 0
  /-- Menu choices. -/
  menu : Nat := 0
  /-- Appearances. -/
  appearance : Nat := 0
  /-- Reports about full screen. -/
  full : Nat := 0
  /-- About. -/
  about : Nat := 0
  /-- Malformed service records with 128 bytes. -/
  badService : Nat := 0
  /-- Actions with nothing else. -/
  plain : Nat := 0
  /-- Actions with a text. -/
  edits : Nat := 0
  /-- Actions with a place or a distance. -/
  places : Nat := 0
  /-- Malformed actions. -/
  badAction : Nat := 0
  /-- Records over a limit. -/
  limited : Nat := 0
  deriving Repr

/-- Every outcome was reached, in a campaign that is long enough. -/
def Stats.covered (s : Stats) (count : Nat) : Bool :=
  s.cases == count && (count < 20000 || [s.pasted, s.ended, s.stale, s.foreign, s.garbled, s.badAnswer, s.menu,
    s.appearance, s.full, s.about, s.badService, s.plain, s.edits, s.places, s.badAction, s.limited].all (· > 0))

/-- The same kind of refusal, and an error that can be. -/
private def agrees (what : String) (size : Nat) (want : Refusal) (got : Error) : Except String Unit := do
  unless refusal got == want && sound size got do throw s!"{what}: refused with {got}, expected {repr want}"

private def checkAnswer (b : ByteArray) (stats : Stats) : Except String Stats := do
  let judged := judgeAnswer b
  match judged, Mac.Transfer.decode limits b with
  | .error want, .error got => agrees "answer" b.size want got
  | .error _, .ok r => throw s!"answer: accepted with the serial {r.serial}"
  | .ok _, .error e => throw s!"answer: refused with {e}"
  | .ok a, .ok r =>
    let op : Mac.Transfer.Op := match a.panel, a.op with
      | false, 1 => .read
      | false, _ => .write
      | true, 1 => .panel .openFile
      | true, 2 => .panel .saveFile
      | true, _ => .panel .directory
    let same := match r.outcome with
      | .success text => a.status == 2 && text == a.text
      | .cancelled => a.status == 3
      | .failed => a.status == 4
    unless r.op == op && r.serial.toNat == a.serial && same do throw "answer: another content"
  -- A read that was cancelled, and then the one that waits.
  let clock ← (Mac.Transfer.sample limits .initial 0 0).mapError toString
  let read : Commands.Receipt String Empty := ⟨.clipboardRead id, .clipboardRead id⟩
  let (first, _) ← ((Mac.Pasteboard.State.empty String limits).dispatch clock read).mapError toString
  let (waiting, _) ← ((first.cancel 1).1.dispatch clock read).mapError toString
  let got := waiting.receive b
  match judged with
  | .error want =>
    let .error e := got | throw "answer: the read takes a bad one"
    agrees "read" b.size want e
    -- Most records are no answer at all, and those do not count.
    if (b.extract 0 3).toList == "LPB".toUTF8.toList && want == .bad then
      return { stats with badAnswer := stats.badAnswer + 1 }
    return stats
  | .ok a =>
    if a.panel || a.serial > serial || (a.serial == serial && a.op != 1) then
      let .error e := got | throw "answer: the read takes a foreign one"
      agrees "read" b.size .bad e
      return { stats with foreign := stats.foreign + 1 }
    if a.serial < serial then
      let .ok (t, none) := got | throw "answer: an old one ends the read"
      unless t.busy do throw "answer: after an old one nothing waits"
      return { stats with stale := stats.stale + 1 }
    if a.status == 2 && !isText a.text then
      let .error e := got | throw "answer: a text that is none"
      agrees "read" b.size .bad e
      return { stats with garbled := stats.garbled + 1 }
    let .ok (t, some done) := got | throw "answer: the read does not end"
    if t.busy then throw "answer: the read still waits"
    match a.status, done with
    | 2, .pasted s =>
      unless s.toUTF8 == a.text do throw s!"answer: another text {repr s}"
      return { stats with pasted := stats.pasted + 1 }
    | 3, .cancelled | 4, .failed => return { stats with ended := stats.ended + 1 }
    | _, _ => throw "answer: another end"

private def checkService (b : ByteArray) (stats : Stats) : Except String Stats := do
  match judgeService b, Mac.Service.decode limits b with
  | .bad, .error e =>
    agrees "service" b.size .bad e
    -- Only a bad appearance ends the run. A record of another length never gets that far.
    if b.size == 128 then
      unless Mac.Service.optional b == (number false b 0 4 != 18) do throw "service: ends the run, or should"
      return { stats with badService := stats.badService + 1 }
    return stats
  | .bad, .ok _ => throw "service: a bad record is accepted"
  | .menu revision tag cause, .ok (.menu r t (cause := c)) =>
    let want : Activation.Cause := match cause with
      | 0 => .other
      | 1 => .mouse
      | _ => .key
    unless r.toNat == revision && t.toNat == tag && c == want do throw "service: another choice"
    return { stats with menu := stats.menu + 1 }
  | .appearance bits scale, .ok (.appearance a) =>
    unless a == { dark := bits % 2 == 1, highContrast := bits / 2 % 2 == 1, reduceMotion := bits / 4 == 1
                  textScale := (scale : Rat) / 64 } do throw "service: another appearance"
    return { stats with appearance := stats.appearance + 1 }
  | .full on, .ok (.fullScreen got) =>
    unless on == got do throw "service: the other state"
    return { stats with full := stats.full + 1 }
  | .about, .ok .about => return { stats with about := stats.about + 1 }
  | .other, .ok (.event _) | .other, .ok (.magnify _) | .other, .error _ => return stats
  | _, .error e => throw s!"service: refused with {e}"
  | _, .ok _ => throw "service: read as something else"

private def checkAction (b : ByteArray) (stats : Stats) : Except String Stats := do
  match judgeAction b, Mac.Ax.Request.decode limits b with
  | .error want, .error e =>
    agrees "action" b.size want e
    if Mac.Service.isAction b && want == .bad then return { stats with badAction := stats.badAction + 1 }
    return stats
  | .error _, .ok q => throw s!"action: accepted as {repr q}"
  | .ok _, .error e => throw s!"action: refused with {e}"
  | .ok a, .ok q =>
    let (bit, content) : Nat × Content := match q.action with
      | .activate => (1, .none)
      | .focus => (2, .none)
      | .setValue s => (4, .text s.toUTF8)
      | .increment => (8, .none)
      | .decrement => (16, .none)
      | .minimum => (32, .none)
      | .maximum => (64, .none)
      | .pageUp => (128, .none)
      | .pageDown => (256, .none)
      | .point p => (512, .place p.x.units p.y.units)
      | .wheel p => (1024, .place p.x.units p.y.units)
    unless bit == a.bit && content == a.content && q.revision.toNat == a.tree && q.handle.toNat == a.view &&
        Mac.Service.isAction b do throw s!"action: read as {repr q}"
    return match a.content with
      | .none => { stats with plain := stats.plain + 1 }
      | .text _ => { stats with edits := stats.edits + 1 }
      | .place .. => { stats with places := stats.places + 1 }

/-- Run a record through the three readers. -/
def check (b : ByteArray) (stats : Stats) : Except String Stats := do
  let stats := { stats with cases := stats.cases + 1 }
  let over (r : Except Refusal Unit) := match r with
    | .error (.limit _) => true
    | _ => false
  let limited := over (judgeAnswer b *> pure ()) || over (judgeAction b *> pure ())
  let stats := if limited then { stats with limited := stats.limited + 1 } else stats
  checkAction b (← checkService b (← checkAnswer b stats))

/-! ## Generating -/

private def words (xs : List Nat) : ByteArray := xs.foldl (fun b n => b ++ put false 4 n) .empty

/-- A text of at most so many bytes and a few more, sometimes with bytes that belong to none. -/
private def someText (most : Nat) : Gen ByteArray := do
  let one := pick [0x61] [[0x20], [0xc3, 0xa9], [0xe6, 0x96, 0x87], [0xf0, 0x9f, 0x99, 0x82]]
  let count ← Gen.oneOf (Gen.nat 6) [Gen.nat (most + 2), Gen.natRange (most - 1) (most + 1)]
  let odd ← if ← oneIn 8 then pick [0] [[0xc0, 0x80], [0xc3], [0xed, 0xa0, 0x80], [0xf4, 0x90, 0x80, 0x80], [0xff]]
    else pure []
  let plain ← oneIn 2
  let parts ← if plain then pure (List.replicate count [0x61]) else Gen.vector (count / 2) one
  return bytesOf (parts.flatten ++ odd)

/-- The size of a word. A constant, so that it is made once and not at each call. -/
@[noinline] private def wordSize : Nat := 2 ^ 32

private def someNumber : Gen Nat := Gen.oneOf (Gen.natRange 1 5) [pick 0 [2 ^ 32, 2 ^ 32 + 1, 2 ^ 63, 2 ^ 64 - 1]]

private def someAnswer : Gen ByteArray := do
  let panel ← oneIn 6
  let op ← Gen.oneOf (pure 1) [pure 1, pure 1, Gen.natRange 1 3, pick 0 [4, 256]]
  let status ← Gen.oneOf (pure 2) [pure 2, Gen.natRange 2 4, Gen.nat 5]
  let text ← if status == 2 && !(op == 2 && !panel) || (← oneIn 12) then
    someText (if panel then limits.paragraphBytes else limits.clipboard) else pure .empty
  let length ← Gen.oneOf (pure text.size) ((List.replicate 9 (pure text.size)) ++
    [pick (text.size + 1) [text.size - 1, 0, 2 ^ 32 - 1]])
  let number ← Gen.oneOf (pure serial) [pure serial, pure serial, Gen.nat 3, someNumber]
  return (if panel then "LPN1" else "LPB1").toUTF8 ++ words [op, status, length] ++ put false 8 number ++
    put false 8 0 ++ text

private def someService : Gen ByteArray := do
  let xs ← match ← Gen.nat 7 with
    | 0 => pure [23]
    | 1 => return words [19, ← Gen.nat 2] ++ fill 120 0
    | 2 | 3 | 4 =>
      let revision ← someNumber
      pure [17, ← Gen.oneOf (Gen.nat 4) [Gen.nat (2 ^ 32 - 1)], revision % wordSize, revision / wordSize, ← Gen.nat 3]
    | _ => pure [18, ← Gen.nat 8, ← Gen.oneOf (Gen.nat 513) [pick 0 [1, 512, 513, 2 ^ 32 - 1]]]
  return words xs ++ fill (128 - 4 * xs.length) 0

private def someAction : Gen ByteArray := do
  let bit ← Gen.oneOf (return 2 ^ (← Gen.nat 11)) [pure 4, pure 4, pick 512 [1024], Gen.nat 5]
  let rest ← match bit with
    | 4 => do
      let text ← someText limits.paragraphBytes
      let length ← if ← oneIn 10 then pick (text.size + 1) [text.size - 1, 2 ^ 32 - 1] else pure text.size
      pure (words [length] ++ text)
    | 512 | 1024 =>
      let edge := 64 * limits.side
      let one := Gen.oneOf (Gen.nat edge) [pick edge [edge + 1, 2 ^ 31 - 1, 2 ^ 31, wordSize - edge, wordSize - edge - 1],
        return 2 ^ 32 - 1 - (← Gen.nat edge)]
      pure (words [← one, ← one])
    | _ => pure .empty
  return "LAA1".toUTF8 ++ words [bit] ++ put false 8 (← someNumber) ++ put false 8 (← someNumber) ++ rest

/-- One record. One in five has changed bytes, and a few are cut short or go on. -/
def gen : Gen ByteArray := do
  let mut b ← Gen.oneOf someAnswer [someService, someAction]
  if ← oneIn 5 then b := edit b (← someEdits b.size)
  if ← oneIn 12 then b := b.extract 0 (← Gen.nat b.size)
  if ← oneIn 20 then b := b ++ (← noise (← Gen.natRange 1 9))
  if ← oneIn 200 then b := b ++ fill 160 0
  return b

/-- One case, a function of the seed and its number only. A failure comes reduced. -/
def trial (seed index : Nat) (stats : Stats) : Except String Stats :=
  Common.trial gen id shrinkBytes check {} seed index stats

end Tests.Fuzz.MacWire
