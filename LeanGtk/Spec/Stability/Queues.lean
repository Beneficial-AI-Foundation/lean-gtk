import LeanGtk.App.Queue

/-! # Queue capacity and delivery (Plan.md §4.1 S-7, §4.7 V-9) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
S-7. Input stays bounded. Append when there is room. At capacity remove only the
older of two adjacent pointer moves, or return the input unchanged for retry
exactly when no such pair exists. All non-motion events survive in order. -/
def event_queue : Prop :=
  ∀ lim (q : EventQueue lim) (e : RawEvent),
    let result := q.offerRaw e
    let all := q.items.toList ++ [e]
    let kept := result.1.items.toList
    result.1.items.size ≤ lim.eventQueue ∧
    (kept ++ result.2.toList).filter (fun x => !EventQueue.motion x) =
      all.filter (fun x => !EventQueue.motion x) ∧
    if q.items.size < lim.eventQueue then kept = all ∧ result.2 = none
    else match result.2 with
    | none => EventQueue.Coalesces all kept
    | some _ => result = (q, some e) ∧ ∀ ys, ¬ EventQueue.Coalesces all ys

/-- PRIMARY SPEC
S-7, V-9. Message storage is bounded. An offer appends in order whenever space
is available, otherwise leaves storage intact and returns the same message. -/
def message_queue : Prop :=
  ∀ lim (μ : Type) (q : MsgQueue lim μ) (m : μ),
    let result := q.offer m
    result.1.items.size ≤ lim.eventQueue ∧
      if q.items.size < lim.eventQueue then
        result.1.items.toList = q.items.toList ++ [m] ∧ result.2 = none
      else result = (q, some m)

/-- PRIMARY SPEC
V-9, S-7. A frame takes exactly the oldest messages up to its budget.
The bounded remainder stays in order, with no message lost or duplicated. -/
def message_drain : Prop :=
  ∀ lim (μ : Type) (q : MsgQueue lim μ),
    let result := q.drainFrame
    result.1.size = min lim.msgsPerFrame q.items.size ∧
    result.1.toList ++ result.2.items.toList = q.items.toList ∧
    result.2.items.size ≤ lim.eventQueue

end LeanGtk.Spec
