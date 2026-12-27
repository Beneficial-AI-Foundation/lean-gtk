import LeanGtk.Backend.Mac.Files
import LeanGtk.Event.Validate

/-! # The pinch gesture on macOS (Plan.md §4.6 H-3, §4.10 B-1, B-6; docs/requests-plan.md §5.5)

The statements begin at the bytes that the shim sends and end at the input of the runtime. What becomes of
that input is in `Spec/Correctness/Magnify.lean`. That the shim reports what AppKit says is trusted.
-/

namespace LeanGtk.Spec
namespace MacMagnify

/-- The pinch in an input of the runtime. -/
def pinch? : RawEvent → Option MagnifyEvent
  | .magnify m => some m
  | _ => none

end MacMagnify

open Mac MacMagnify

/-- PRIMARY SPEC
B-1, B-6. The records that are read as a pinch are exactly those that the documented layout gives for a
phase, a place and a change: 128 bytes within the display budget, the tag 22, the four fields and zeros. So
the fields arrive as they were sent, no byte is ignored, and every value of a field is accepted. A
record with this tag that is refused is one of those that are counted and do not end the run. -/
def mac_magnify_record : Prop :=
  ∀ (lim : Limits) (b : ByteArray),
    (∀ r, Service.decode lim b = .ok (.magnify r) ↔ b = r.record ∧ 128 ≤ lim.displayReply) ∧
    (∀ r : Magnify.Report, r.record.size = 128 ∧ r.record.extract 0 4 = ⟨#[22,0,0,0]⟩ ∧
      ∀ other : Magnify.Report, other.record = r.record → other = r) ∧
    (b.extract 0 4 = ⟨#[22,0,0,0]⟩ → Service.optional b = true)

/-- PRIMARY SPEC
B-6. Nothing else is read as a pinch. No event of another record is one, neither alone nor with the text of
its key, and a record with another tag gives no report of a pinch. The records of a pinch are not
taken for files from outside, for text of an input method, for an action of assistive technology or for a
report about full screen, which the loop looks for first. -/
def mac_magnify_only : Prop :=
  (∀ (lim : Limits) (b : ByteArray) (e : Mac.Event), Service.decode lim b = .ok (.event e) →
    ∀ m, e.raw ≠ .magnify m ∧ RawEvent.magnify m ∉ Ime.keyEvents e.editor e) ∧
  (∀ (lim : Limits) (b : ByteArray), b.extract 0 4 ≠ ⟨#[22,0,0,0]⟩ →
    ∀ r, Service.decode lim b ≠ .ok (.magnify r)) ∧
  ∀ (lim : Limits) (r : Magnify.Report), Files.notice? lim r.record = .ok none ∧
    Ime.isText r.record = false ∧ Service.isAction r.record = false ∧ Service.fullScreen? r.record = none

/-- PRIMARY SPEC
B-1, H-3. A record stands for at most two events, each a pinch at the place of the record and within the
limits. The phases follow from the bits of AppKit. With the bit 1 the first is `began`. Without it, and
without the bits 8 and 16, there is one `changed`, but nothing if the value is 32, which says that a
gesture may begin. The last is `cancelled` with the bit 16, else `ended` with the bit 8. No value is an
error. -/
def mac_magnify_phases : Prop :=
  ∀ (lim : Limits) (r : Magnify.Report),
    (r.events lim).length ≤ 2 ∧
    (∀ e ∈ r.events lim, e.InRange lim ∧
      ∃ m : MagnifyEvent, m.position = r.place ∧ e = RawEvent.clamp lim (.magnify m)) ∧
    (r.events lim).filterMap (fun e => (pinch? e).map (·.phase)) =
      (if r.phase &&& 1 ≠ 0 then [.began]
        else if r.phase &&& 16 = 0 ∧ r.phase &&& 8 = 0 ∧ r.phase ≠ 32 then [.changed] else []) ++
      if r.phase &&& 16 ≠ 0 then [.cancelled] else if r.phase &&& 8 ≠ 0 then [.ended] else []

/-- PRIMARY SPEC
H-3. AppKit's `magnification` says what to add to a scale of 1, and it arrives as the factor
`1 + magnification`. The factors of all events of a list of records multiply to the product of
`1 + change / 65536` over the records, so each change counts once, also in a record that begins and ends
a gesture. This is for changes from a half less to twice as much, and leaves out records without an
event and those that only cancel, whose change does not count. -/
def mac_magnify_factor : Prop :=
  ∀ (lim : Limits) (reports : List Magnify.Report),
    (∀ r ∈ reports, -32768 ≤ r.change.toInt ∧ r.change.toInt ≤ 65536 ∧ r.phase ≠ 32 ∧
      (r.phase &&& 16 ≠ 0 → r.phase &&& 1 ≠ 0)) →
    ((reports.flatMap (·.events lim)).filterMap fun e => (pinch? e).map (·.factor)).foldr
        (· * ·) (1 : Rat) =
      reports.foldr (fun r product => (1 + (r.change.toInt : Rat) / 65536) * product) 1

/-- PRIMARY SPEC
H-3. A record with the phase 16, which the shim also sends when a change of full screen begins, ends an open
gesture with one `cancelled` at its place. Without an open gesture it does nothing. Either way no gesture is
open afterwards, and the rest of the stream is as before. -/
def mac_magnify_cancel : Prop :=
  ∀ (lim : Limits) (v : Validator.State) (r : Magnify.Report), r.phase = 16 →
    let out := Validator.run lim v (r.events lim)
    out.state = {v with pinch := none} ∧
    (v.pinch = none → out.events = []) ∧
    (v.pinch ≠ none → out.events =
      [⟨RawEvent.clamp lim (.magnify {phase := .cancelled,position := r.place}),false⟩])

/-- PRIMARY SPEC
B-9, H-3. When everything before it is done, the backend gives the program the first event of the record as
its next input, and leaves the other one waiting. When the runtime has nothing to go on with, the next turn
is for the event that waits. A record without an event is a turn without input. -/
def mac_magnify_given : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s : Backend.State σ μ ε ρ lim),
    (∀ r : Magnify.Report, s.drained = true → 128 ≤ lim.displayReply →
      Backend.step s (.display r.record) = match r.events lim with
        | [] => Backend.step s .pump
        | e :: rest => (s.leave rest).give e) ∧
    ∀ e rest, s.free = true → s.left = e :: rest → Backend.step s .pump = (s.leave rest).give e

end LeanGtk.Spec
