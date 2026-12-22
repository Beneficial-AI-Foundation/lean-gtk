import LeanGtk.Backend.X11.Translate

/-! # X11 core input contracts (Plan.md §4.10 B-6, §4.6 H-3, §4.4 T-1) -/

namespace LeanGtk.Spec
open X11 X11.Translate

/-- PRIMARY SPEC
B-6. Every translated sample has bounded logical coordinates. Every text
commit meets the paragraph budget and is valid UTF-8 with exact decoding.
Running the ordinary stream validator from any state yields an H-3 batch. -/
def x11_events : Prop :=
  ∀ lim (s : State) msg,
    let xs := (step lim s msg).events
    (∀ e ∈ xs, e.InRange lim) ∧
    (∀ text, RawEvent.text (.commit text) ∈ xs →
      text.utf8ByteSize ≤ lim.paragraphBytes ∧ Utf8.validate (Utf8.encode text) ∧
      Utf8.decode (Utf8.encode text) = text) ∧
    ∀ stream, Validator.Valid lim stream (Validator.run lim stream xs).events
      (Validator.run lim stream xs).state

/-- PRIMARY SPEC
B-6. Core SendEvent packets cannot produce toolkit input, change repeat
state or invalidate the keyboard. Unknown extension codes are ignored. -/
def x11_events_reject : Prop :=
  ∀ (lim : Limits) (s : State) (h : Ids.Handle) (n : Nat) (e : Wire.ServerEvent),
    (e.sent = true → step lim s (.window h n e) = {state := s} ∧
      step lim s (.mapping n e) = {state := s}) ∧
    (e.code < 2 ∨ 34 < e.code → step lim s (.window h n e) = {state := s}) ∧
    step lim s .ignored = {state := s}

end LeanGtk.Spec
