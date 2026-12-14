import LeanGtk.Backend.X11.Wire.Event

/-! # X11 event decoding guarantees (Plan.md §3.4, §4.10 B-1) -/

namespace LeanGtk.Spec

open X11.Wire

/-- PRIMARY SPEC
B-1. Every decoded event consumes its exact aggregate footprint in the
bounded input slice and advances by at least 32 bytes. Its event code,
SendEvent bit and optional sequence match the framed packet. -/
def x11_event : Prop :=
  ∀ lim r s x, ServerEvent.read lim r = .ok (x,s) →
    r.Step x.size s ∧ 32 ≤ x.size ∧ x.size ≤ lim.displayReply ∧ s.remaining < r.remaining ∧
    ∃ p, Packet.inspect lim r = .ok (.ready p s) ∧
      p.kind.eventHeader? = some (x.code,x.sent) ∧ p.sequence? = x.sequence ∧
      p.window.remaining = x.size ∧ x.size = 32 + 4 * p.extraWords

/-- PRIMARY SPEC
B-1. Generic event payloads include the extension-defined 22 bytes in the
fixed prefix and exactly the additional words declared by the frame.
The entire payload fits below the budget after accounting for its header. -/
def x11_event_generic : Prop :=
  ∀ lim r s x extension subtype fields, ServerEvent.read lim r = .ok (x,s) →
    x.data = .generic extension subtype fields →
    10 + fields.size ≤ lim.displayReply ∧
    ∃ p, Packet.inspect lim r = .ok (.ready p s) ∧ fields.size = 22 + 4 * p.extraWords

/-- PRIMARY SPEC
B-1. Single-event mode accepts precisely one complete event without trailing
bytes. Its size is bounded by the display input limit. -/
def x11_event_exact : Prop :=
  ∀ lim bytes x, ServerEvent.decode lim bytes = .ok x →
    x.size = bytes.size ∧ 32 ≤ bytes.size ∧ bytes.size ≤ lim.displayReply

end LeanGtk.Spec
