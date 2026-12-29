import LeanGtk.Backend.Mac.Service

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

/-- SECONDARY SPEC
B-1, H-8. The time of an AppKit record is only beside its event. The program gets every pointer event without a
stamp, and a record with a time (`Mac.Event.stamp?`) is an event of the pointer or of its wheel. -/
def mac_event_stamp : Prop :=
  ∀ (lim : Limits) (b : ByteArray) (e : Mac.Event), Mac.Event.decode lim b = .ok e →
    (∀ q, e.raw = .pointer q → q.gestureTimeMs = none) ∧
    ∀ t, Mac.Event.stamp? b = some t → (∃ q, e.raw = .pointer q) ∨ ∃ q, e.raw = .scroll q

/-- SECONDARY SPEC
B-1, B-6. Only one record means that About was chosen in the application menu of macOS: 128 bytes
within the display budget, the tag 23 and zeros. Anything beside the tag is refused. -/
def mac_about_record : Prop :=
  ∀ (lim : Limits) (b : ByteArray), Mac.Service.decode lim b = .ok .about →
    b = Mac.Service.aboutRecord ∧ b.size = 128 ∧ b.size ≤ lim.displayReply

end LeanGtk.Spec
