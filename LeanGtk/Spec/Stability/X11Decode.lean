import LeanGtk.Backend.X11.Wire.Error

/-! # Incremental X11 response bounds (Plan.md §3.4, §4.10 B-1) -/

namespace LeanGtk.Spec

open X11.Wire

/-- PRIMARY SPEC
B-1. Inspection either requests a positive additional byte count within the
per-packet limit, or exposes a bounded slice of the original input. Its end
is exactly the next cursor and the stream advances by at least 32 bytes. -/
def x11_inspect : Prop :=
  ∀ lim r out, Packet.inspect lim r = .ok out →
    match out with
    | .need n => 0 < n ∧ r.remaining + n ≤ lim.displayReply
    | .ready p s =>
      r.Step p.size s ∧ p.window.bytes = r.bytes ∧ p.window.pos = r.pos ∧
      p.window.stop = s.pos ∧ p.window.stop ≤ r.stop ∧ p.window.remaining = p.size ∧
      32 ≤ p.size ∧ p.size ≤ lim.displayReply ∧ s.remaining < r.remaining

/-- PRIMARY SPEC
B-1. A typed reply consumes exactly its footprint in the checked packet,
preserves its sequence, stays within the display budget and advances strictly. -/
def x11_reply : Prop :=
  ∀ lim kind r s x, Reply.read lim kind r = .ok (x,s) →
    r.Step x.size s ∧ 32 ≤ x.size ∧ x.size ≤ lim.displayReply ∧ s.remaining < r.remaining ∧
    ∃ p, Packet.inspect lim r = .ok (.ready p s) ∧ p.kind = .reply ∧
      x.sequence = p.sequence ∧ x.size = p.window.remaining

/-- PRIMARY SPEC
B-1. A server error consumes exactly 32 bytes of a bounded packet and
preserves its sequence. Its detail word cannot change the packet length. -/
def x11_error : Prop :=
  ∀ lim r s x, ServerError.read lim r = .ok (x,s) →
    r.Step 32 s ∧ 32 ≤ lim.displayReply ∧ s.remaining < r.remaining ∧
    ∃ p, Packet.inspect lim r = .ok (.ready p s) ∧ p.kind = .error ∧
      x.sequence = p.sequence ∧ p.window.remaining = 32

/-- PRIMARY SPEC
B-1. Exact decoding accepts no trailing packets. Successful replies and
errors consume the full input and fit within the display budget. -/
def x11_response_exact : Prop :=
  ∀ lim bytes,
    (∀ kind x, Reply.decode lim kind bytes = .ok x →
      x.size = bytes.size ∧ 32 ≤ bytes.size ∧ bytes.size ≤ lim.displayReply) ∧
    (∀ x, ServerError.decode lim bytes = .ok x → bytes.size = 32 ∧ bytes.size ≤ lim.displayReply)

end LeanGtk.Spec
