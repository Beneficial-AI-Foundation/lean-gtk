import LeanGtk.Backend.X11.RandR

/-! # X11 monitor and settings readers (Plan.md §4.10 B-1, review/PLAN.md §8a) -/

namespace LeanGtk.Spec
open X11.RandR

/-- PRIMARY SPEC
B-1. A successful RandR stream read consumes exactly one bounded reply with the
requested sequence and kind. The version or monitor header, including padding,
and every monitor and output together fill it. The monitor and output counts
match the decoded arrays and together fit the children limit. A successful
standalone decode also consumes the entire buffer. The caller supplies the
expected kind and sequence from the outstanding request. -/
def randr_reply_consumed : Prop :=
  ∀ lim seq kind,
    (∀ r s reply, read lim seq kind r = .ok (reply,s) →
      Consumed lim seq kind r s reply) ∧
    (∀ b reply, decode lim seq kind b = .ok reply →
      b.size = reply.bytes ∧ ∃ s, Consumed lim seq kind (.ofBytes b "X11") s reply)

end LeanGtk.Spec
