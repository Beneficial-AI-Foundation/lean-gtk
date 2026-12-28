import LeanGtk.Backend.Mac.Loop

/-! # A publication that changes no pixel is not presented (Plan.md §4.10 B-8, §4.3 R-4; docs/macos-frames-plan.md §5.2)

`mac_present_due` is about the loop, which leaves such a frame out, and `mac_present_same` about the backend,
whose front then has the pixels of the front before. That the surfaces, which hear nothing of a frame that is
left out, still get everything that they missed follows from the two and is not a statement of its own:
`mac_present_contents` asks of a frame only that its damage covers what differs from the frame shown last,
and that one has the pixels of the front before. -/

namespace LeanGtk.Spec
open Mac

/-- PRIMARY SPEC
B-8, R-4. Taking over a budget of the backend without a frame leaves no frame to show. With a frame, it is
kept exactly if it is due: if no frame was shown yet, or if its damage is not empty. A frame that is not due
is counted in `unchanged`, any other is not, and `frames` stays the number of frames shown. While no
frame waits to be shown or to be compared, the next action of the loop neither presents one nor reads one
back. So a frame that is left out never reaches the window. -/
def mac_present_due : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits),
    (∀ (s n : Loop.State σ μ ε ρ τ lim) (b : Mac.Backend.State σ μ ε ρ lim) (o : Backend.Output μ ε)
      (out : HostOutput μ ε), o.outputs = #[out] → s.install (b,o) = .ok n →
      n.stats.frames = s.stats.frames ∧
      (out.present = #[] → n.owed = none ∧ n.stats.unchanged = s.stats.unchanged) ∧
      ∀ op, out.present = #[op] → ∃ f : Loop.Frame, f.pixels = op.bytes ∧ f.damage = b.damage ∧
        f.width = op.rect.x1.toNat.toUInt32 ∧ f.height = op.rect.y1.toNat.toUInt32 ∧
        ((s.stats.frames = 0 ∨ ¬ b.damage.IsEmpty) →
          n.owed = some f ∧ n.stats.unchanged = s.stats.unchanged) ∧
        (s.stats.frames ≠ 0 → b.damage.IsEmpty →
          n.owed = none ∧ n.stats.unchanged = s.stats.unchanged + 1)) ∧
    ∀ (s : Loop.State σ μ ε ρ τ lim) (t : Instant) act, s.owed = none → s.unchecked = none →
      s.plan t = .ok act → act.shows = false

/-- The windows that a program can have: after the start, and after every turn. -/
inductive MacLive {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) :
    Mac.Backend.State σ μ ε ρ lim → Prop where
  | start (cfg : Mac.Backend.Config μ lim) (geometry : ByteArray) (mode : Runtime.Mode μ) (now : Instant)
      (services : Service.Config σ μ) (r : Mac.Backend.State σ μ ε ρ lim × Backend.Output μ ε)
      (h : Mac.Backend.start p cfg geometry mode now services = .ok r) : MacLive p r.1
  | turn (s : Mac.Backend.State σ μ ε ρ lim) (r : Mac.Backend.State σ μ ε ρ lim × Backend.Output μ ε)
      (live : MacLive p s) (t : s.Turn r) : MacLive p r.1

/-- PRIMARY SPEC
B-8, R-4. Take any window that a program can have, and any turn that hands over a frame with empty
damage. Then there was a front before, the new front is the same picture, with the same size and the same
bytes, and the frame that was handed over is that whole picture. So a window that shows the front before
already shows this frame. -/
def mac_present_same : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (s : Mac.Backend.State σ μ ε ρ lim)
    (r : Mac.Backend.State σ μ ε ρ lim × Backend.Output μ ε) (out : HostOutput μ ε) (op : PresentOp),
    MacLive p s → s.Turn r → r.2.outputs = #[out] → op ∈ out.present → r.1.damage.IsEmpty →
    ∃ old new, s.runtime.front = some old ∧ r.1.runtime.front = some new ∧ new.surface = old.surface ∧
      op.rect = old.surface.bounds ∧ op.format = .rgba ∧ op.bytes = old.surface.bytes

end LeanGtk.Spec
