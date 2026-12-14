import LeanGtk.Backend.X11.Selection
import Tests.Kit.Suite

/-! # Selection owners and requestors (Plan.md §4.10 B-7) -/

namespace Tests.X11.Selection
open LeanGtk LeanGtk.X11 LeanGtk.X11.Selection

private def lim : Limits := {Limits.default with clipboard := 16, activationWindow := 4}
private def atoms : Atoms := ⟨90,91,92,93⟩
private def key : Selection.Id := ⟨.primary,.utf8,42,99⟩
private def fails {α : Type} : Result α → Bool
  | .error _ => true
  | .ok _ => false

private def guarded : Bool := Id.run do
  let click : Event := {raw := .pointer {action := .down 1,position := ⟨1,1⟩}}
  let (ledger,some token) := Activation.State.initial.observe click | return false
  let copy : Commands.Request Nat Empty := .privileged token (.clipboardWrite "π")
  let paste : Commands.Request Nat Empty := .clipboardRead String.length
  let .ok (some (.copy p)) := Clipboard.request lim ledger copy | return false
  let .ok (some (.paste k)) := Clipboard.request lim ledger paste | return false
  return p.text == "π" && k p == 1 && fails (Clipboard.request lim (ledger.tick lim 5) copy) &&
    fails (Clipboard.write lim ledger token "0123456789012345π")

private def roundTrip (target : Target) (text : String) (cap chunks : Nat) : Bool := Id.run do
  let id := {key with target}
  let .ok p := Clipboard.decode lim text.toUTF8 | return false
  let .ok other := Clipboard.decode lim "other".toUTF8 | return false
  let board : Board lim := {primary := some p, clipboard := some other}
  let .ok first := board.offer atoms id cap | return false
  let .ok cl := board.offer atoms {id with channel := .clipboard,target := .utf8} 16
    | return false
  if cl.bytes != other.bytes || !fails ((board.set .primary none).offer atoms id cap) then
    return false
  let .ok start := Receiver.start lim atoms id | return false
  let mut sender := first
  let mut receiver := start
  for n in [:20] do
    if sender.bytes.size > cap then return false
    let phase := if n == 0 then Change.notify else .chunk
    match receiver.step id phase sender.reply with
    | .error _ => return false
    | .ok (.more next ..) =>
      let some s := sender.pending | return false
      if !fails (s.deleted 42 100) || !fails (s.deleted 43 99) then return false
      let .ok w := s.deleted 42 99 | return false
      receiver := next
      sender := w
    | .ok (.done out _) =>
      if !sender.pending.isNone || n != chunks then return false
      return match out with
        | .text q => target == .utf8 && q.text == text
        | .targets yes => target == .targets && yes
  return false

private def hint (n : UInt32) : Wire.ReplyData :=
  .property 32 atoms.incr 0 ((Bytes.Writer.empty 4).u32le n).bytes

private def data (text : String) : Wire.ReplyData := .property 8 atoms.utf8 0 text.toUTF8

private def malformed : Bool := Id.run do
  let .ok r := Receiver.start lim atoms key | return false
  let .ok p := Clipboard.decode lim "12345".toUTF8 | return false
  let board : Board lim := {primary := some p}
  let wrong := {key with property := 100}
  let bad := Wire.ReplyData.property 8 atoms.utf8 0 ⟨#[0xc0,0x80]⟩
  return fails (Receiver.start lim {atoms with incr := atoms.targets} key) &&
    fails (board.offer atoms key 3) && fails (r.step wrong .notify (data "")) &&
    fails (r.step key .chunk (data "a")) && fails (r.step key .notify bad) &&
    fails (r.step key .notify (hint 17)) &&
    fails (r.step key .notify (.property 8 atoms.utf8 1 .empty)) &&
    fails (r.step key .notify (.property 32 atoms.incr 0 .empty)) &&
    fails (r.step key .notify (.property 8 atoms.targets 0 .empty)) &&
    fails (r.step key .notify (.property 16 atoms.utf8 0 .empty))

private def incremental : Bool := Id.run do
  let .ok r := Receiver.start lim atoms key | return false
  let .ok (.more s ..) := r.step key .notify (hint 2) | return false
  let .ok (.more t ..) := s.step key .chunk (data "a") | return false
  let .ok (.more u ..) := t.step key .chunk (data "bc") | return false
  let .ok (.done (.text p) _) := u.step key .chunk (data "") | return false
  let incomplete := Wire.ReplyData.property 8 atoms.utf8 0 ⟨#[0xf0]⟩
  let .ok (.more v ..) := u.step key .chunk incomplete | return false
  return p.text == "abc" && fails (v.step key .chunk (data "")) &&
    fails (t.step key .chunk (data "")) && fails (u.step key .chunk (hint 2)) &&
    fails (u.step key .notify (data "abc")) && fails (u.step key .chunk (data "12345678901234"))

/-- Direct and incremental property exchange, failures and command checks. -/
def suite : Suite where
  name := "X11.Selection"
  run := do
    let a ← expect "command guard and callback" guarded
    let b ← expect "direct and empty" (roundTrip .utf8 "" 0 0 && roundTrip .utf8 "π" 2 0)
    let c ← expect "TARGETS" (roundTrip .targets "" 8 0 && roundTrip .targets "" 5 3)
    let d ← expect "scalar across properties" (roundTrip .utf8 "abc🌈xyz" 4 4)
    let e ← expect "reject invalid properties and IDs" malformed
    let f ← expect "INCR phases, lower and cumulative bounds, strict UTF-8" incremental
    return a+b+c+d+e+f

end Tests.X11.Selection
