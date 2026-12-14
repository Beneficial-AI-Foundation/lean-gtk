import LeanGtk.App.Queue
import Tests.Kit.Suite

/-! # Queue pressure and frame boundaries (Plan.md §4.1 S-7, §4.7 V-9) -/

namespace Tests.App.Queue

open LeanGtk

private def lim := { Limits.default with eventQueue := 4, msgsPerFrame := 2 }

private def move (x : Len) : RawEvent := .pointer ⟨.move, ⟨x,0⟩, {},none⟩
private def press : RawEvent := .pointer ⟨.down 1, ⟨0,0⟩, {},none⟩
private def release : RawEvent := .pointer ⟨.up 1, ⟨5,0⟩, {},none⟩
private def key : RawEvent := .key {physical := 32,logical := .space,down := true}

private def full (a b c d : RawEvent) : EventQueue lim :=
  ⟨#[a,b,c,d], by simp [lim]⟩

private def coalesce : Bool := Id.run do
  let q : EventQueue lim := {}
  let (q, none) := q.offerRaw press | return false
  let (q, none) := q.offerRaw (move 1) | return false
  let (q, none) := q.offerRaw (move 2) | return false
  let (q, none) := q.offerRaw key | return false
  if q.items != #[press, move 1, move 2, key] then return false
  let (q, none) := q.offerRaw release | return false
  if q.items != #[press, move 2, key, release] then return false
  let (q, none) := (full key press release (move 4)).offerRaw (move 5) | return false
  if q.items != #[key, press, release, move 5] then return false
  let (q, none) := (full (move 1) (move 2) (move 3) (move 4)).offerRaw key | return false
  return q.items == #[move 2, move 3, move 4, key]

private def barriers : Bool := Id.run do
  for barrier in [press, release, key, .text (.commit "é"), .window (.focus false),
      .pointer ⟨.leave, ⟨1,2⟩, {},none⟩] do
    let q := full press (move 1) barrier (move 2)
    let (waiting, some retry) := q.offerRaw release | return false
    if retry != release || waiting.items != q.items then return false
    let (sent, next) := waiting.drain 1
    let (last, none) := next.offerRaw retry | return false
    if sent ++ last.items != q.items.push release then return false
  let q := full press key key release
  let (waiting, retry) := q.offerRaw (move 5)
  return waiting.items == q.items && retry == some (move 5)

private def messages : Bool := Id.run do
  let mut q : MsgQueue lim Nat := {}
  for n in [1,2,2,4] do
    let (next, none) := q.offer n | return false
    q := next
  let (waiting, some retry) := q.offer 5 | return false
  if retry != 5 || waiting.items != q.items then return false
  let (a, pending) := waiting.drainFrame
  let (resumed, none) := pending.offer retry | return false
  let (b, pending) := resumed.drainFrame
  let (c, pending) := pending.drainFrame
  let (d, pending) := pending.drainFrame
  return a == #[1,2] && b == #[2,4] && c == #[5] && d.isEmpty && pending.items.isEmpty

private def zero : Bool :=
  let events : EventQueue { lim with eventQueue := 0 } := {}
  let msgs : MsgQueue { lim with msgsPerFrame := 0 } Nat := {}
  let (sent, q) := (msgs.offer 3).1.drainFrame
  (events.offerRaw press).2 == some press && sent.isEmpty && q.items == #[3]

/-- Exercise pressure, barriers, retry, ordered progress and zero-sized limits. -/
def suite : Suite where
  name := "app.queue"
  run := do
    let a ← expect "coalesce only on overflow, retain latest position" coalesce
    let b ← expect "never coalesce across a barrier, retry after draining" barriers
    let c ← expect "bounded ordered message batches including repeated messages" messages
    let d ← expect "zero storage and budget" zero
    return a + b + c + d

end Tests.App.Queue
