import LeanGtk.Backend.Mac.Event

/-! # Native AppKit decoding (Plan.md §4.10 B-1, B-6) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
B-1, B-6. The AppKit event reader consumes exactly one complete 128-byte
record within the display budget on success. Its label fits the 80-byte
field and paragraph limit. Native coordinates obey the configured bounds. -/
def mac_event_progress : Prop :=
  ∀ (lim : Limits) (b : ByteArray) (e : Mac.Event), Mac.Event.decode lim b = .ok e →
    b.size = 128 ∧ b.size ≤ lim.displayReply ∧ Mac.Event.Consumed lim b ∧
    e.label.utf8ByteSize ≤ 80 ∧ e.label.utf8ByteSize ≤ lim.paragraphBytes ∧
    e.raw.InRange lim

end LeanGtk.Spec
