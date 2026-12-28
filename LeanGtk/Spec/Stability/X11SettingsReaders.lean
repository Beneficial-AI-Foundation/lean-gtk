import LeanGtk.Backend.X11.RandR
import LeanGtk.Backend.X11.XSettings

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

/-- PRIMARY SPEC
B-1. Every decoded XSETTINGS property has a valid byte order and a bounded count
equal to the number of distinct settings in the snapshot. Each record supplies the
name, change serial and typed value inserted in that map. Names and string values
have their declared byte lengths within the string budget and exactly the required
padding. The header and these records consume the entire bounded property. -/
def xsettings_property_consumed : Prop :=
  ∀ lim bytes snapshot, X11.XSettings.decode lim bytes = .ok snapshot →
    X11.XSettings.Complete lim bytes snapshot

/-- PRIMARY SPEC
B-1. After the fixed part of a GetMonitors reply body, consecutive records
supply exactly the returned monitor fields. Each has a nonzero name, two
one-byte booleans, signed pixel coordinates, positive pixel dimensions,
unsigned millimeter sizes and the declared number of nonzero output IDs.
Names are distinct and at most one record is primary. Output IDs may repeat. -/
def randr_monitor_fields : Prop :=
  ∀ lim r snap s, replyBody lim .monitors r = .ok (.monitors snap,s) →
    ∃ d, r.Step 24 d ∧ MonitorRows d snap.monitors.toList s ∧ Distinct snap.monitors.toList

end LeanGtk.Spec
