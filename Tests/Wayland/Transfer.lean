import LeanGtk.Backend.Wayland.Transfer
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Clipboard transfers through a pipe (Plan.md §4.10 B-7; docs/wayland-clipboard-plan.md §5.4)

The pipe is a list of events, each with its time. The limits are small (10 bytes, 100 ns) except in
the two long reads: 3 MiB, and 16 MiB in 32,768 pieces, where a buffer that is copied for each piece
would move 256 GiB.
-/

namespace Tests.Wayland.Transfer
open LeanGtk LeanGtk.Wayland.Transfer Tests.Kit

private def lim := {Limits.default with clipboard := 10,activationWindow := 100}

private def ascii (n : Nat) : ByteArray :=
  n.fold (fun i _ b => b.push (97 + (i % 23).toUInt8)) (.emptyWithCapacity n)

private def text (l : Limits) (n : Nat) : Except String (Clipboard.Payload l) :=
  (Clipboard.decode l (ascii n)).mapError toString

/-- Feed a read until it ends. The state is handed on, never kept. -/
private def feed {l : Limits} : Incoming l → List (Nat × Incoming.Event) →
    Step (Incoming l) ByteArray
  | r,[] => .more r
  | r,(now,e) :: rest => match r.step now e with
    | .more next => feed next rest
    | ended => ended

private def hears (events : List (Nat × Incoming.Event)) (want : ByteArray) : Bool :=
  match feed (.start lim 1000) events with
  | .done got => got == want
  | _ => false

private def refuses (events : List (Nat × Incoming.Event)) (want : Error) : Bool :=
  match feed (.start lim 1000) events with
  | .refused why => why == want
  | _ => false

private def isOpen (events : List (Nat × Incoming.Event)) (bytes latest : Nat) : Bool :=
  match feed (.start lim 1000) events with
  | .more r => r.bytes.size == bytes && r.latest == latest
  | _ => false

private def gone : Error := .protocol "Wayland" "reader gone"

private def reads : IO Nat := do
  let mut bad := 0
  for (what,ok) in [
      ("exactly the limit is a text",
        hears [(1000,.bytes (ascii 4)),(1001,.bytes ((ascii 10).extract 4 10)),(1002,.stop)]
          (ascii 10)),
      ("one byte over the limit is refused",
        refuses [(1000,.bytes (ascii 10)),(1001,.bytes (ascii 1)),(1002,.stop)]
          (.limitExceeded .clipboard 11 10)),
      ("a chunk that is too long by itself is refused",
        refuses [(1000,.bytes (ascii 11))] (.limitExceeded .clipboard 11 10)),
      ("the end without a byte is an empty text",hears [(1000,.stop)] .empty),
      ("an owner that stalls",
        isOpen [(1000,.idle),(1099,.idle)] 0 1100 && refuses [(1099,.idle),(1100,.idle)] late),
      ("a byte now and then does not move the latest time",
        isOpen ((List.range 10).map fun i => (1000+i*11,.bytes (ascii 1))) 10 1100 &&
        refuses ((List.range 10).map fun i => (1010+i*10,.bytes (ascii 1))) late),
      ("the end of the pipe at the latest time is too late",
        hears [(1099,.stop)] .empty && refuses [(1100,.stop)] late),
      ("a failed call",refuses [(1000,.bytes (ascii 3)),(1001,.failed gone)] gone),
      ("the time to look",
        !(Incoming.start lim 1000).expired 1099 && (Incoming.start lim 1000).expired 1100)] do
    bad := bad + (← expect what ok)
  return bad

/-- 3 MiB in pieces of 512 bytes: 6,144 appends. -/
private def large : IO Nat := do
  let l := Limits.default
  let size := 3 * 1024 * 1024
  let whole := ascii size
  let events := (List.range 6144).map fun i =>
    (i,Incoming.Event.bytes (whole.extract (i*512) (i*512+512)))
  let begun ← IO.monoMsNow
  let result := feed (.start l 0) (events ++ [(6144,.stop)])
  let same := match result with | .done got => got == whole | _ => false
  let spent := (← IO.monoMsNow) - begun
  return (← expect "3 MiB in small pieces" same) +
    (← expect s!"3 MiB in small pieces took {spent} ms" (spent < 1000))

/-- The default limit exactly, 32,768 times the same 512 bytes, so that only the appends cost time. -/
private def longest : IO Nat := do
  let piece := ascii 512
  let events := List.replicate 32768 (0,Incoming.Event.bytes piece)
  let begun ← IO.monoMsNow
  let size := match feed (.start Limits.default 0) (events ++ [(1,.stop)]) with
    | .done got => got.size
    | _ => 0
  let right ← expect "16 MiB, exactly the default limit" (size == 16777216)
  let spent := (← IO.monoMsNow) - begun
  return right + (← expect s!"16 MiB in small pieces took {spent} ms" (spent < 2000))

/-- Write with these counts until the write ends. The pipe collects the bytes from each offset. -/
private def pour {l : Limits} : Outgoing l → Nat → List Nat → ByteArray →
    ByteArray × Step (Outgoing l) Unit
  | o,_,[],pipe => (pipe,.more o)
  | o,now,count :: rest,pipe =>
    let pipe := pipe ++ o.payload.bytes.extract o.offset (o.offset+count)
    match o.step now (.wrote count) with
    | .more next => pour next now rest pipe
    | ended => (pipe,ended)

private def writes : Except String (List (String × Bool)) := do
  let ten ← text lim 10
  let none ← text lim 0
  let o := Outgoing.start ten 1000
  let finished := fun counts => match pour o 1000 counts .empty with
    | (pipe,.done _) => pipe == ascii 10
    | _ => false
  return [
    ("short writes to the end",finished [3,0,1,5,1] && finished [10]),
    ("a write that stops half way",match pour o 1000 [3,4] .empty with
      | (pipe,.more n) => pipe == (ascii 10).extract 0 7 && n.offset == 7 && n.remaining == 3 &&
          n.latest == 1100
      | _ => false),
    ("a count beyond the end",match pour o 1000 [3,8] .empty with
      | (_,.refused (.invalidArgument _)) => true
      | _ => false),
    ("an empty text is done at once",(Outgoing.start none 1000).remaining == 0 &&
      match (Outgoing.start none 1000).step 1000 (.wrote 0) with | .done _ => true | _ => false),
    ("a reader that is gone",match o.step 1000 (.failed gone) with
      | .refused why => why == gone
      | _ => false),
    ("a reader that never reads",(match o.step 1099 .idle with | .more _ => true | _ => false) &&
      match o.step 1100 .idle with | .refused why => why == late | _ => false)]

private def keys (s : Sinks lim) : List UInt64 := s.entries.map (·.1)

private def sinks : Except String (List (String × Bool)) := do
  let ten ← text lim 10
  let add := fun (s : Sinks lim) (key : Nat) =>
    (s.add key.toUInt64 ten (1000+key)).mapError toString
  let full ← (List.range 8).foldlM add {}
  let some (moved,none) := full.step 3 1010 (.wrote 4) | throw "a sink that goes on"
  let some (fewer,some (.ok ())) := moved.step 3 1011 (.wrote 6) | throw "a sink that is done"
  let some (broken,some (.error why)) := moved.step 5 1011 (.failed gone) | throw "a broken sink"
  let (left,overdue) := full.expire 1102
  return [
    ("eight sinks",keys full == [0,1,2,3,4,5,6,7]),
    ("a ninth sink is refused",!(full.add 8 ten 1000).isOk),
    ("a key in use is refused",!(fewer.add 5 ten 1000).isOk),
    ("only the named sink moves",(moved.find 3).any (·.offset == 4) &&
      moved.entries.all fun x => x.1 == 3 || x.2.offset == 0),
    ("a finished sink leaves room",keys fewer == [0,1,2,4,5,6,7] && (fewer.add 9 ten 1000).isOk),
    ("a broken sink goes alone",keys broken == [0,1,2,3,4,6,7] && why == gone),
    ("an unknown key",(full.step 8 1000 .idle).isNone),
    ("the late sinks go",keys left == [3,4,5,6,7] && overdue == [0,1,2]),
    ("the time to wake up",full.earliest == some 1100 && left.earliest == some 1103 &&
      ({} : Sinks lim).earliest == none)]

private def ticket : Reader Nat lim → Option Nat
  | .field n => some n
  | .paste _ => none

private def drain : Nat → Waiting Nat lim → List (Reader Nat lim)
  | 0,_ => []
  | fuel+1,w => match w.next with
    | none => []
    | some (reader,rest) => reader :: drain fuel rest

private def waiting : Except String (List (String × Bool)) := do
  let ten ← text lim 10
  let first ← (({} : Waiting Nat lim).add (.paste (·.bytes.size))).mapError toString
  let full ← (List.range 15).foldlM (fun (w : Waiting Nat lim) n => w.add (.field n)) first
    |>.mapError toString
  let some (_,rest) := full.next | throw "an empty queue"
  let again ← (rest.add (.field 99)).mapError toString
  return [
    ("sixteen reads wait",full.readers.length == 16),
    ("a seventeenth read is refused",!(full.add (.field 15)).isOk),
    ("the oldest first",(drain 17 full).map ticket == none :: (List.range 15).map some),
    ("a new one goes to the back",
      (drain 17 again).map ticket == (List.range 15).map some ++ [some 99]),
    ("who asked is kept",match full.next with
      | some (.paste deliver,_) => deliver ten == 10
      | _ => false),
    ("nothing waits",({} : Waiting Nat lim).next.isNone)]

/-- Any counts: what the pipe took is the front of the text, and all of it at the end. -/
private def front (counts : List Nat) : Bool :=
  match text lim 10 with
  | .error _ => false
  | .ok ten => match pour (.start ten 0) 0 counts .empty with
    | (pipe,.done _) => pipe == ascii 10
    | (pipe,.more o) => pipe == (ascii 10).extract 0 counts.sum && o.offset == counts.sum
    | (pipe,.refused _) => counts.sum > 10 && pipe == ascii 10

/-- Any chunks: the text is all of them, or they are more than the limit. -/
private def whole (sizes : List Nat) : Bool :=
  let events := sizes.map fun n => (0,Incoming.Event.bytes (ascii n))
  match feed (.start lim 0) (events ++ [(0,.stop)]) with
  | .done got => sizes.sum ≤ 10 && got == sizes.foldl (fun b n => b ++ ascii n) .empty
  | .refused (.limitExceeded .clipboard n 10) => sizes.sum > 10 && n > 10 && n ≤ sizes.sum
  | _ => false

/-- Reads, writes, the bounded collections, and any chunks and counts. -/
def suite : Suite where
  name := "wayland.transfer"
  run := do
    let mut failed ← reads
    failed := failed + (← large) + (← longest)
    for (what,result) in [("writes",writes),("sinks",sinks),("waiting reads",waiting)] do
      match result with
      | .error e => failed := failed + (← expect s!"{what}: {e}" false)
      | .ok checks =>
        for (label,ok) in checks do failed := failed + (← expect label ok)
    failed := failed + (← check "short writes give the front of the text" (Gen.listOf 8 (Gen.nat 5))
      front (trials := 300))
    failed := failed + (← check "chunks give the whole text or a refusal"
      (Gen.listOf 6 (Gen.nat 5)) whole (trials := 300))
    return failed

end Tests.Wayland.Transfer
